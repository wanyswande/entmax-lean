import Entmax.Global
open Filter Topology ContDiff
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {u : Space k} {r : ℝ}

def shift (j : Idx k) (t : ℝ) (u : Space k) : Space k := u + t • dg j

@[simp] lemma shift_fst (u : Space k) (t : ℝ) (j : Idx k) :
    (shift j t u).1 = u.1 := by simp [shift,dg]
@[simp] lemma shift_other {i j : Idx k} (h : i ≠ j) (t : ℝ) (u : Space k) :
    (shift j t u).2 i = u.2 i := by simp [shift,dg,h]
@[simp] lemma shift_self (j : Idx k) (t : ℝ) (u : Space k) :
    (shift j t u).2 j = u.2 j + t := by simp [shift,dg]

lemma inactive_shift (hr : 0 < r) (hu : 0 < u.1) (i j : Idx k) (t : ℝ)
    (hj : residual r j u < 0) (ht : residual r j u < t) :
    prob r i (shift j t u) = prob r i u := by
  have ht' : cut r u - (shift j t u).2 j < 0 := by rw [shift_self];unfold residual at ht;linarith
  have hm (a : Idx k) : max (cut r u - (shift j t u).2 a) 0 = max (cut r u-u.2 a) 0 := by
    by_cases h : a=j
    · subst a;unfold residual at hj;rw [max_eq_right ht'.le,max_eq_right hj.le]
    rw [shift_other h]
  have hc : cut r (shift j t u) = cut r u := by
    apply cut_unique hr _ (by simpa)
    rw [shift_fst]
    simp only [volumeAt,hm]
    exact cut_spec hr u hu
  rw [prob,prob,residual,residual,hc,hm]

lemma translate_dir (i j : Idx k) (t : ℝ) (f : Space k → ℝ) (x : Space k)
    (hf : DifferentiableAt ℝ f (shift j t x)) :
    dir (dg i) (f ∘ shift j t) x = dir (dg i) f (shift j t x) := by
  have hd : HasFDerivAt (shift j t) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const _
  rw [dir,(hf.hasFDerivAt.comp x hd).fderiv]
  rfl

lemma mixed_shift (hk : 1 ≤ k) (hr : (k:ℝ) < r) (hu : 0 < u.1)
    (l : List (Idx k)) (hl : l.length ≤ k) (i j : Idx k) (t : ℝ)
    (hj : residual r j u < 0) (ht : residual r j u < t) :
    mixed l (prob r i) (shift j t u) = mixed l (prob r i) u := by
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  induction l generalizing u with
  | nil => exact inactive_shift hr0 hu i j t hj ht
  | cons a l ih =>
    have h0 : ContinuousAt (residual r j) u :=
      (cut_global hk hr hu).continuousAt.sub (by fun_prop)
    have he : mixed l (prob r i) ∘ shift j t =ᶠ[𝓝 u] mixed l (prob r i) := by
      filter_upwards [h0.eventually (gt_mem_nhds hj),h0.eventually (gt_mem_nhds ht),
        (continuousAt_fst (p:=u)).eventually (lt_mem_nhds hu)] with x hx ht' hpos
      exact ih hpos (by simp at hl;omega) hx ht'
    have hd : DifferentiableAt ℝ (mixed l (prob r i)) (shift j t u) := by
      have hh := prob_global hr hk (show 0 < (shift j t u).1 by simpa) i
      exact (mixed_smooth l 1 (hh.of_le
        (by exact_mod_cast (show l.length+1 ≤ k from hl)))).differentiableAt (by simp)
    rw [mixed, ← translate_dir a j t _ u hd,(dir_congr _ he).eq_of_nhds]

lemma path_der (j : Idx k) (u : Space k) (t : ℝ) :
    HasDerivAt (fun z => shift j z u) (dg j) t := by
  simpa [shift] using ((hasDerivAt_id' t).smul_const (dg j)).const_add u

lemma mixed_inactive (hk : 1 ≤ k) (hr : (k:ℝ) < r) (hu : 0 < u.1)
    (l : List (Idx k)) (hl : l.length ≤ k) (i j : Idx k) (hj : residual r j u < 0)
    (hm : j=i ∨ j ∈ l) : mixed l (prob r i) u = 0 := by
  induction l generalizing u with
  | nil =>
    simp only [List.not_mem_nil,or_false] at hm
    subst j
    rw [mixed,prob,max_eq_right hj.le,Real.zero_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) k] : r ≠ 0)]
  | cons a l ih =>
    have hl' : l.length+1 ≤ k := hl
    rw [mixed]
    by_cases h : a=j
    · subst a
      let F := mixed l (prob r i)
      have he : (fun t => F (shift j t u)) =ᶠ[𝓝 (0:ℝ)] (fun _ => F u) := by
        filter_upwards [lt_mem_nhds hj] with t ht
        exact mixed_shift hk hr hu l (by omega) i j t hj ht
      have hd : DifferentiableAt ℝ F (shift j 0 u) := by
        rw [show shift j 0 u = u by simp [shift]]
        exact (mixed_smooth l 1 ((prob_global hr hk hu i).of_le
          (by exact_mod_cast hl'))).differentiableAt (by simp)
      have dh := (hd.hasFDerivAt.comp_hasDerivAt 0 (path_der j u 0)).deriv
      rw [show shift j 0 u = u by simp [shift]] at dh
      exact dh.symm.trans (he.deriv_eq.trans (deriv_const _ _))
    have h0 : ContinuousAt (residual r j) u :=
      (cut_global hk hr hu).continuousAt.sub (by fun_prop)
    have he : mixed l (prob r i) =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [h0.eventually (gt_mem_nhds hj),
        (continuousAt_fst (p:=u)).eventually (lt_mem_nhds hu)] with x hx hpos
      exact ih hpos (by omega) hx (by simpa [Ne.symm h] using hm)
    rw [dir,he.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) u).fderiv]
    rfl

def boundary (r : ℝ) (u : Space k) (a j : Idx k) : Set ℝ :=
  {t | residual r a (shift j t u) = 0 ∧ ∀ i, 0 ≤ residual r i (shift j t u)}

lemma nonneg_mass (hr : 0 < r) (hu : 0 < u.1)
    (h : ∀ i, 0 ≤ residual r i u) :
    ∑ i, (residual r i u)^r = u.1 := by
  have hs := cut_spec hr u hu
  change (∑ i, (max (residual r i u) 0)^r) = _ at hs
  simpa only [max_eq_left (h _)] using hs

lemma boundary_single (hr : 0 < r) (hu : 0 < u.1) (a j i : Idx k) (hi : i ≠ j) :
    (boundary r u a j).Subsingleton := by
  suffices h : ∀ {s t}, s ∈ boundary r u a j → t ∈ boundary r u a j → s ≤ t by
    exact fun _ hs _ ht => le_antisymm (h hs ht) (h ht hs)
  intro s t hs ht
  by_contra! hlt
  obtain ⟨es,hs⟩ := hs
  obtain ⟨et,ht⟩ := ht
  have h1 := nonneg_mass hr (by simpa using hu : 0 < (shift j s u).1) hs
  have h2 := nonneg_mass hr (by simpa using hu : 0 < (shift j t u).1) ht
  rw [shift_fst] at h1 h2
  by_cases h : a=j
  · subst a
    apply (lt_irrefl u.1)
    conv_lhs => rw [← h2]
    conv_rhs => rw [← h1]
    have e : cut r (shift j t u) < cut r (shift j s u) := by
      rw [residual,shift_self] at es et
      linarith
    apply sum_lt_sum
    · intro b _
      by_cases hb : b=j
      · subst b;rw [es,et]
      · apply Real.rpow_le_rpow (ht b) _ hr.le
        rw [residual,residual,shift_other hb,shift_other hb]
        linarith
    · refine ⟨i,mem_univ _,Real.rpow_lt_rpow (ht i) ?_ hr⟩
      rw [residual,residual,shift_other hi,shift_other hi]
      linarith
  · apply (lt_irrefl u.1)
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h2]
    have e : cut r (shift j t u) = cut r (shift j s u) := by
      rw [residual,shift_other h] at es et
      linarith
    have hh : residual r j (shift j s u) < residual r j (shift j t u) := by
      rw [residual,residual,e,shift_self,shift_self];linarith
    apply sum_lt_sum
    · intro b _
      apply Real.rpow_le_rpow (hs b) _ hr.le
      by_cases hb : b=j
      · subst b; exact hh.le
      · rw [residual,residual,e,shift_other hb,shift_other hb]
    · exact ⟨j,mem_univ _,Real.rpow_lt_rpow (hs j) hh hr⟩

end
end Entmax
