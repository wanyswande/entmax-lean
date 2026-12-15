import Entmax.CDF
open Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}

def bump (x : Vec k) (i : Idx k) (t : ℝ) : Vec k := fun j => x j + if j=i then t else 0
@[simp] lemma bump_zero (x : Vec k) (i : Idx k) : bump x i 0 = x := by ext; simp [bump]
lemma bump_pair (x : Vec k) (i : Idx k) (s t : ℝ) :
    bump (bump x i s) i (t-s) = bump x i t := by
  ext j
  by_cases h : j=i <;> simp [bump,h]
lemma bump_cont (x : Vec k) (i : Idx k) : Continuous (bump x i) := by
  apply continuous_pi
  intro j
  by_cases h : j=i <;> simp [bump,h] <;> fun_prop

lemma pow_tangent (hr : 0 < r) (a b : ℝ) :
    posPow (r+1) a + ((r+1)*posPow r a)*(b-a) ≤ posPow (r+1) b := by
  let f := posPow (r+1)
  let g := fun x => (r+1)*posPow r x
  have hd : ∀ x, HasDerivAt f (g x) x := fun x => by
    simpa [f,g] using posPow_der (r:=r+1) (by linarith) x
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : Monotone g := fun x y h => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) hr.le) (by linarith)
  change f a + g a*(b-a) ≤ f b
  rcases lt_trichotomy a b with hab|hab|hab
  · obtain ⟨c,hc',e⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn fun x _ => hd x
    have h := (le_div_iff₀ (sub_pos.mpr hab)).mp ((hm hc'.1.le).trans_eq e)
    linarith
  · simp [hab]
  obtain ⟨c,hc',e⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn fun x _ => hd x
  have h := (div_le_iff₀ (sub_pos.mpr hab)).mp (e.symm.trans_le (hm hc'.2.le))
  linarith

def potential (r : ℝ) (x : Vec k) : ℝ :=
  cut r (1,x) - (∑ j, posPow (r+1) (cut r (1,x)-x j))/(r+1)
lemma normalized (hr : 0 < r) (x : Vec k) : ∑ j, prob r j (1,x) = 1 := cut_spec hr (1,x) one_pos
lemma pot_bound (hr : 0 < r) (x : Vec k) (i : Idx k) (t : ℝ) :
    potential r (bump x i t) - potential r x ≤ t * prob r i (1,x) := by
  let y := bump x i t
  let a := cut r (1,x)
  let b := cut r (1,y)
  have h : ∑ j, (posPow (r+1) (a-x j) + (r+1)*((b-a)*prob r j (1,x) -
       (if j=i then t * prob r j (1,x) else 0))) ≤ ∑ j, posPow (r+1) (b-y j) := by
    refine sum_le_sum fun j _ => le_trans (le_of_eq ?_) (pow_tangent hr (a-x j) (b-y j))
    have e : prob r j (1,x) = posPow r (a-x j) := rfl
    rw [e]
    by_cases hj : j=i <;> simp only [y,bump,hj,if_true,if_false] <;> ring
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,normalized hr,sum_ite_eq' _ i,
    if_pos (mem_univ i)] at h
  change b - _/(r+1) - (a - _/(r+1)) ≤ _
  field_simp
  linarith

lemma supporting_der {f p : ℝ → ℝ} (h : ∀ s t, f t - f s ≤ (t-s)*p s)
    (hc : Continuous p) (s : ℝ) : HasDerivAt f (p s) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hl := (hc.continuousAt (x:=s)).continuousWithinAt (s:={s}ᶜ)
  have hb : ∀ᶠ t in 𝓝[≠] s, min (p s) (p t) ≤ _root_.slope f s t ∧
      _root_.slope f s t ≤ max (p s) (p t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show t ≠ s from ht) with hst|hst
    · exact ⟨le_trans (min_le_left _ _) ((le_div_iff_of_neg (sub_neg.mpr hst)).mpr (by linarith [h s t])),
        le_trans ((div_le_iff_of_neg (sub_neg.mpr hst)).mpr (by linarith [h t s])) (le_max_right _ _)⟩
    exact ⟨le_trans (min_le_right _ _) ((le_div_iff₀ (sub_pos.mpr hst)).mpr (by linarith [h t s])),
        le_trans ((div_le_iff₀ (sub_pos.mpr hst)).mpr (by linarith [h s t])) (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x:=p s)).min hl)
    (by simpa using (tendsto_const_nhds (x:=p s)).max hl) (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end
end Entmax
