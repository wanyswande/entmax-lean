import Entmax.Monotone
open Filter Topology ContDiff
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {u : Space k} {r : ℝ}

def contrast (d : Vec k) : List (Idx k) → (Space k → ℝ) → Space k → ℝ
| [], f, x => f x
| j::l, f, x => contrast d l f (shift j (d j) x) - contrast d l f x

lemma contrast_der (d : Vec k) (j : Idx k) (l : List (Idx k)) (t : ℝ) {f : Space k → ℝ}
    (hf : ∀ y, 0 < y.1 → DifferentiableAt ℝ f y) (hu : 0 < u.1) :
    HasDerivAt (fun z => contrast d l f (shift j z u))
      (contrast d l (dir (dg j) f) (shift j t u)) t := by
  induction l generalizing u with
  | nil =>
    exact (hf _ (by simpa : 0 < (shift j t u).1)).hasFDerivAt.comp_hasDerivAt t (path_der j u t)
  | cons a l ih =>
    have eq (z : ℝ) : shift j z (shift a (d a) u) = shift a (d a) (shift j z u) := by
      unfold shift;abel
    have h1 := ih (u := shift a (d a) u) (by simpa)
    simp only [eq] at h1
    exact h1.sub (ih hu)

lemma contrast_aux (hk : 1 ≤ k) (hr : (k:ℝ) < r) (hu : 0 < u.1)
    (i : Idx k) (d : Vec k) (hd : ∀ i, 0 ≤ d i) (todo prev : List (Idx k))
    (ht : todo ≠ []) (hn : (todo.reverse ++ prev).Nodup)
    (hi : i ∉ todo.reverse ++ prev) (ha : insert i (todo.reverse ++ prev).toFinset = univ)
    (hsize : todo.length + prev.length = k+1) :
    0 ≤ contrast d todo (mixed prev (prob r i)) u := by
  induction todo generalizing prev u with
  | nil => contradiction
  | cons j l ih =>
    rw [contrast,sub_nonneg]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hn hi ha
    simp only [List.length_cons] at hsize
    by_cases h : l=[]
    · subst l
      simp only [List.length_nil] at hsize
      have hz := last_monotone hk hr hu i j prev (by omega) hn hi ha (hd j)
      simpa only [contrast,shift,zero_smul,add_zero] using hz
    have hne := List.length_pos_of_ne_nil h
    have hf (y : Space k) (hpos : 0 < y.1) :
        DifferentiableAt ℝ (mixed prev (prob r i)) y := by
      exact (mixed_smooth prev 1 ((prob_global hr hk hpos i).of_le
        (by exact_mod_cast show prev.length+1 ≤ k by omega))).differentiableAt (by simp)
    let G := fun t => contrast d l (mixed prev (prob r i)) (shift j t u)
    have H (t : ℝ) := contrast_der d j l t hf hu
    have Hmono : Monotone G := by
      apply monotone_of_deriv_nonneg
      · exact fun t => (H t).differentiableAt
      intro t
      unfold G
      rw [(H t).deriv]
      exact ih (by simpa) (j::prev) h hn hi ha (by simp;omega)
    simpa only [G,shift,zero_smul,add_zero] using Hmono (hd j)

/-- All full-dimensional rectangular differences for the anchor probability. -/
theorem contrast_pos (hk : 1 ≤ k) (hr : (k:ℝ) < r) (hu : 0 < u.1)
    (i : Idx k) (d : Vec k) (hd : ∀ i, 0 ≤ d i) (l : List (Idx k))
    (hn : l.Nodup) (hi : i ∉ l) (ha : insert i l.toFinset = univ) :
    0 ≤ contrast d l (prob r i) u := by
  have hc := congrArg Finset.card ha
  rw [card_insert_of_notMem (by simpa using hi),List.toFinset_card_of_nodup hn,
    card_univ,cardIdx] at hc
  exact contrast_aux hk hr hu i d hd l [] (by intro h; subst l;simp at hc)
    (by simpa) (by simpa) (by simpa) (by simp;omega)

lemma volume_param (hr : 0 < r) (u : Space k) (s : ℝ) :
    ContinuousAt (fun t => volumeAt t u.2 s) r := by
  suffices h : ∀ s' : Finset (Idx k), ContinuousAt (fun t : ℝ =>
      ∑ i ∈ s', (max (s-u.2 i) 0)^t) r from h _
  intro s'
  induction s' using Finset.induction_on with
  | empty => simp only [sum_empty];exact continuousAt_const
  | @insert i s' hi ih =>
    simp only [sum_insert hi]
    exact (Real.continuousAt_const_rpow' hr.ne').add ih

lemma cut_param (hr : 0 < r) (hu : 0 < u.1) :
    ContinuousAt (fun t => cut t u) r := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h0 := cut_spec hr u hu
  have h1 : volumeAt r u.2 (cut r u-ε) < u.1 := by
    apply lt_of_le_of_ne ((volume_mono hr _ (sub_le_self _ he.le)).trans h0.le)
    intro h
    linarith [cut_unique hr u hu h]
  have h2 : u.1 < volumeAt r u.2 (cut r u+ε) := by
    apply lt_of_le_of_ne (h0.ge.trans (volume_mono hr _ (le_add_of_nonneg_right he.le)))
    intro h
    linarith [cut_unique hr u hu h.symm]
  filter_upwards [lt_mem_nhds hr,(volume_param hr u _).eventually (gt_mem_nhds h1),
      (volume_param hr u _).eventually (lt_mem_nhds h2)] with t ht ha hb
  rw [Real.dist_eq,abs_lt]
  have ha' : cut r u-ε < cut t u := lt_of_not_ge fun h =>
    (lt_of_le_of_lt (volume_mono ht _ h) ha).ne (cut_spec ht u hu)
  have hb' : cut t u < cut r u+ε := lt_of_not_ge fun h =>
    (lt_of_lt_of_le hb (volume_mono ht _ h)).ne (cut_spec ht u hu).symm
  constructor <;> linarith

lemma contrast_param (hr : 0 < r) (hu : 0 < u.1) (i : Idx k) (d : Vec k)
    (l : List (Idx k)) :
    ContinuousAt (fun t => contrast d l (prob t i) u) r := by
  induction l generalizing u with
  | nil =>
    have h : ContinuousAt (fun t => max (cut t u-u.2 i) 0) r :=
      ((cut_param hr hu).sub continuousAt_const).max continuousAt_const
    exact h.rpow continuousAt_id (.inr hr)
  | cons j l ih =>
    exact (ih (u:=shift j (d j) u) (by simpa)).sub (ih hu)

theorem contrast_nonneg (hk : 1 ≤ k) (hr : (k:ℝ) ≤ r) (hu : 0 < u.1)
    (i : Idx k) (d : Vec k) (hd : ∀ i, 0 ≤ d i) (l : List (Idx k))
    (hn : l.Nodup) (hi : i ∉ l) (ha : insert i l.toFinset = univ) :
    0 ≤ contrast d l (prob r i) u := by
  have hp : 0 < r := lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_succ_le hk) hr
  apply ge_of_tendsto ((contrast_param hp hu i d l).continuousWithinAt (s:=Set.Ioi r))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact contrast_pos hk (lt_of_le_of_lt hr ht) hu i d hd l hn hi ha

end
end Entmax
