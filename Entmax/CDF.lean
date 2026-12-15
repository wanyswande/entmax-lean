import Entmax.Grid
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {r : ℝ}

lemma cdf_sat (hr : 0 < r) (i : Idx k) (x : Vec k) (hx : x i = 0) :
    prob r i (1,wall i 1 ⊓ x) = prob r i (1,x) := by
  let s := cut r (1,x)
  have he := cut_spec hr (1,x) one_pos
  have hs : s ≤ 1 := by
    by_contra! h
    have ht : 1 < (max (s-x i) 0)^r := Real.one_lt_rpow (by rw [hx];exact lt_max_of_lt_left (by linarith)) hr
    have hl : (max (s-x i) 0)^r ≤ volumeAt r x s := single_le_sum (f:=fun j => (max (s-x j) 0)^r)
      (fun j _ => Real.rpow_nonneg (le_max_right _ _) _) (mem_univ i)
    exact ht.not_ge (hl.trans_eq he)
  have hc : cut r (1,wall i 1 ⊓ x) = s := by
    apply cut_unique hr _ one_pos
    refine Eq.trans ?_ he
    unfold volumeAt
    refine sum_congr rfl fun j _ => ?_
    change (max (s - (wall i 1 ⊓ x) j) 0)^r = (max (s - x j) 0)^r
    by_cases hj : j=i
    · subst j;simp [wall,hx]
    simp only [Pi.inf_apply,wall,if_neg hj]
    rcases le_total (x j) 1 with h|h
    · rw [inf_eq_right.mpr h]
    rw [inf_eq_left.mpr h,max_eq_right (sub_nonpos.mpr hs),
      max_eq_right (sub_nonpos.mpr (hs.trans h))]
  unfold prob residual
  rw [hc]
  simp [wall,hx,s]

lemma cdf_upper (hr : 0 < r) (i : Idx k) : prob r i (1,wall i 1) = 1 := by
  have hc : cut r (1,wall i 1) = 1 := by
    apply cut_unique hr _ one_pos
    unfold volumeAt
    rw [sum_eq_single i]
    · simp [wall]
    · intro j _ hji
      simp [wall,hji,Real.zero_rpow hr.ne']
    simp
  simp [prob,residual,hc,wall]

lemma rect_ok (hk : 1 ≤ k) (hr : (k:ℝ) ≤ r) (i : Idx k) :
    RectOK i (fun y => prob r i (1,y)) (univ.erase i).toList := by
  have hp : 0 < r := lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_succ_le hk) hr
  refine ⟨nodup_toList _,fun j hj => by simp [hj],by simp,?_,fun x hx j hj => lower_zero hp hx hj,cdf_sat hp i,cdf_upper hp i⟩
  intro a b ha hab
  let l := (univ.erase i).toList
  have hl : insert i l.toFinset = univ := by simp [l]
  rw [corners_point _ a b l 0 a (by intro j hj; simp [l] at hj;subst j;exact ha.symm),
     corners_contrast r i a b l (nodup_toList _) a (fun j _ => rfl)]
  exact contrast_nonneg hk hr one_pos i (b-a) (fun j => sub_nonneg.mpr (hab j))
    l (nodup_toList _) (by simp [l]) hl

lemma vol_x (hr : 0 < r) (x : Vec k) (s : ℝ) :
    ContinuousAt (fun y => volumeAt r y s) x := by
  have h : Continuous (fun y : Vec k => volumeAt r y s) := by
    unfold volumeAt
    fun_prop (disch := intros; positivity)
  exact h.continuousAt

lemma cut_x (hr : 0 < r) (x : Vec k) :
    ContinuousAt (fun y => cut r (1,y)) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := cut r (1,x)
  have h0 : volumeAt r x s = 1 := cut_spec hr (1,x) one_pos
  have h1 : volumeAt r x (s-ε) < 1 := by
    apply lt_of_le_of_ne ((volume_mono hr x (sub_le_self _ he.le)).trans h0.le)
    intro h
    have hh : s = s-ε := cut_unique hr (1,x) one_pos h
    linarith
  have h2 : 1 < volumeAt r x (s+ε) := by
    apply lt_of_le_of_ne (h0.ge.trans (volume_mono hr x (le_add_of_nonneg_right he.le)))
    intro h
    have hh : s = s+ε := cut_unique hr (1,x) one_pos h.symm
    linarith
  filter_upwards [(vol_x hr x _).eventually (gt_mem_nhds h1),
      (vol_x hr x _).eventually (lt_mem_nhds h2)] with y ha hb
  rw [Real.dist_eq,abs_lt]
  have ha' : s-ε < cut r (1,y) := lt_of_not_ge fun h =>
    (lt_of_le_of_lt (volume_mono hr y h) ha).ne (cut_spec hr (1,y) one_pos)
  have hb' : cut r (1,y) < s+ε := lt_of_not_ge fun h =>
    (lt_of_lt_of_le hb (volume_mono hr y h)).ne (cut_spec hr (1,y) one_pos).symm
  change -ε < cut r (1,y) - s ∧ cut r (1,y) - s < ε
  constructor <;> linarith

lemma prob_x (hr : 0 < r) (i : Idx k) (x : Vec k) :
    ContinuousAt (fun y => prob r i (1,y)) x :=
  (((cut_x hr x).sub (continuous_apply i).continuousAt).max continuousAt_const).rpow
    continuousAt_const (.inr hr)

lemma cdf_closed {i : Idx k} (hr : 0 < r) (P : ProbabilityMeasure (Cube i))
    (h : ∀ y : Gap i, P ∈ bounds (fun x => prob r i (1,x)) y) (y : Gap i) :
    (P : Measure (Cube i)) (rect y) = ENNReal.ofReal (prob r i (1,y.val)) := by
  refine le_antisymm ?_ (h y).1
  let z (t : ℝ) : Gap i := ⟨y.val + t • wall i 1,by simp [wall,y.property]⟩
  have he : ContinuousAt (fun t => z t |>.val) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have h0 : (z 0).val = y.val := by simp [z]
  have hh : ContinuousAt (fun t => ENNReal.ofReal (prob r i (1,(z t).val))) 0 :=
    (ENNReal.continuous_ofReal.continuousAt.comp
      ((prob_x hr i (z 0).val).comp (f:=fun t => (z t).val) he))
  rw [← h0]
  apply ge_of_tendsto (hh.continuousWithinAt (s:=Set.Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply le_trans _ (h (z t)).2
  apply measure_mono
  intro v hv j hj
  change (v.val j : ℝ) < (y.val + t • wall i 1) j
  simp [wall,hj]
  exact lt_of_le_of_lt (hv j) (lt_add_of_pos_right _ ht)

theorem has_gap_law (hk : 1 ≤ k) (hr : (k:ℝ) ≤ r) (i : Idx k) :
    ∃ P : ProbabilityMeasure (Cube i), ∀ y : Gap i,
      (P : Measure (Cube i)) (rect y) = ENNReal.ofReal (prob r i (1,y.val)) := by
  obtain ⟨P,h⟩ := compact_prob (rect_ok hk hr i)
  exact ⟨P, cdf_closed (lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_succ_le hk) hr) P h⟩

end
end Entmax
