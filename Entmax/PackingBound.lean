import Entmax.Sufficient
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}


lemma growth_one (hr : 1 ≤ r) {a s : ℝ} (hs : 0 ≤ s)
    (h : posPow r a ≤ 1) : posPow r a - posPow r (a-s) ≤ r*s := by
  rcases hr.eq_or_lt with e|e
  · subst r
    simp only [posPow,Real.rpow_one,one_mul]
    exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (a-s) (0:ℝ)])
      (by linarith [le_max_right (a-s) (0:ℝ)]))
  have ha : max a 0 ≤ 1 := le_of_not_gt fun he => h.not_gt (Real.one_lt_rpow he (by linarith))
  have hb : posPow (r-1) a ≤ 1 := Real.rpow_le_one (le_max_right _ _) ha (by linarith)
  have hh := pow_tangent (r:=r-1) (by linarith) a (a-s)
  rw [sub_add_cancel] at hh
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ r*s by positivity)]

def rate (k : ℕ) (r : ℝ) := ((k:ℝ)+2)*r

lemma prob_lower (hr : 1 ≤ r) (i : Idx k) (x : Vec k) (hx : x i = 0)
    {δ : ℝ} (hd : 0 < δ) (hv : volumeAt r x 0 = 1-δ) :
    (δ / rate k r)^r ≤ prob r i (1,x) := by
  have hp : 0 < r := by linarith
  let s := cut r (1,x)
  have he : volumeAt r x s = 1 := cut_spec hp (1,x) one_pos
  have hs : 0 < s := lt_of_not_ge fun h => by linarith [volume_mono hp x h]
  have hb : volumeAt r x s - volumeAt r x 0 ≤ ∑ _ : Idx k, r*s := by
    unfold volumeAt
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have hu : posPow r (s-x j) ≤ 1 := le_trans
      (single_le_sum (f:=fun t => posPow r (s-x t))
        (fun _ _ => Real.rpow_nonneg (le_max_right _ _) _) (mem_univ j)) he.le
    have ht := growth_one hr hs.le hu
    rw [show s-x j-s = 0-x j by ring] at ht
    exact ht
  rw [he,hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  push_cast at hb
  have hl : δ / rate k r ≤ s := by
    unfold rate
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  simp only [prob,residual,hx,sub_zero]
  exact Real.rpow_le_rpow (by unfold rate; positivity) (hl.trans (le_max_left _ _)) hp.le

lemma prob_dead (hr : 0 < r) (i : Idx k) (x : Vec k) (hx : x i = 0)
    (hv : 1 ≤ volumeAt r x 0) : prob r i (1,x) = 0 := by
  have he : volumeAt r x (cut r (1,x)) = 1 := cut_spec hr (1,x) one_pos
  have hs : cut r (1,x) ≤ 0 := by
    by_contra! h
    exact h.ne' (cut_unique hr (1,x) one_pos
      (le_antisymm ((volume_mono hr x h.le).trans_eq he) hv))
  simp [prob,residual,hx,max_eq_right hs,Real.zero_rpow hr.ne']

def fees (r : ℝ) (y : Vec k) : Vec k := fun j => -(y j ^ r⁻¹)
lemma fees_zero (hr : 0 < r) {y : Vec k} {i : Idx k} (hi : y i = 0) :
    fees r y i = 0 := by simp [fees,hi,Real.zero_rpow (inv_ne_zero hr.ne')]
lemma fees_vol (hr : 0 < r) (y : Vec k) (hy : ∀ i, 0 ≤ y i) :
    volumeAt r (fees r y) 0 = ∑ j, y j := by
  refine sum_congr rfl fun j _ => ?_
  simp [fees,max_eq_left (Real.rpow_nonneg (hy j) r⁻¹),Real.rpow_inv_rpow (hy j) hr.ne']

lemma fees_event (hr : 0 < r) {y z : Vec k} 
    {i : Idx k} (yi : y i = 0) (zi : z i = 0) :
    wins i (fees r y) ∩ wins i (fees r z) ⊆ wins i (fees r (y ⊔ z)) := by
  intro e h j
  have hy' := h.1 j
  have hz' := h.2 j
  rw [fees_zero hr yi] at hy'
  rw [fees_zero hr zi] at hz'
  rw [fees_zero hr (show (y ⊔ z) i = 0 by simp [yi,zi])]
  rcases le_total (y j) (z j) with a|a
  · simpa only [fees,Pi.sup_apply,sup_eq_right.mpr a] using hz'
  simpa only [fees,Pi.sup_apply,sup_eq_left.mpr a] using hy'

end
end Entmax
