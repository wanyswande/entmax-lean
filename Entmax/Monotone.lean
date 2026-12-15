import Entmax.Inactive
open Filter Topology ContDiff
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {u : Space k} {r : ℝ}

lemma mono_finite {f : ℝ → ℝ} (hc : Continuous f) (S : Set ℝ) (hs : S.Finite)
    (hd : ∀ t, t ∉ S → ∃ d, 0 ≤ d ∧ HasDerivAt f d t) : Monotone f := by
  suffices h : ∀ (T : Finset ℝ) (a b : ℝ), a ≤ b →
      (∀ t ∈ Set.Ioo a b, t ∉ T → ∃ d, 0 ≤ d ∧ HasDerivAt f d t) → f a ≤ f b by
    exact fun a b hab => h hs.toFinset a b hab (fun t _ h => hd t (by simpa using h))
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro a b hab ht
    have h : MonotoneOn f (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc.continuousOn
      · rw [interior_Icc]
        intro t tt
        obtain ⟨_,_,d⟩ := ht t tt (notMem_empty t)
        exact d.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t tt
        obtain ⟨_,h,d⟩ := ht t tt (notMem_empty t)
        rwa [d.deriv]
    exact h (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  | @insert c T _ ih =>
    intro a b hab ht
    by_cases hm : c ∈ Set.Ioo a b
    · exact (ih a c hm.1.le (by
        intro t h hnot
        exact ht t ⟨h.1,h.2.trans hm.2⟩ (by simp [h.2.ne,hnot]))).trans
        (ih c b hm.2.le (by
          intro t h hnot
          exact ht t ⟨hm.1.trans h.1,h.2⟩ (by simp [h.1.ne',hnot])))
    · apply ih a b hab
      intro t h hnot
      have hh : t ≠ c := by rintro rfl; contradiction
      exact ht t h (by simp [hh,hnot])

lemma last_monotone (hk : 1 ≤ k) (hr : (k:ℝ) < r) (hu : 0 < u.1)
    (i j : Idx k) (l : List (Idx k)) (hl : l.length = k)
    (hn : (j::l).Nodup) (hi : i ∉ (j::l))
    (ha : insert i (j::l).toFinset = univ) :
    Monotone (fun t => mixed l (prob r i) (shift j t u)) := by
  have hr1 : 1 < r := lt_of_le_of_lt (by exact_mod_cast hk) hr
  have hr0 : 0 < r := by linarith
  have hij : i ≠ j := fun h => hi (by simp [h])
  apply mono_finite _ (⋃ a, boundary r u a j)
  · exact Set.finite_iUnion fun a => (boundary_single hr0 hu a j i hij).finite
  · intro t ht
    let v := shift j t u
    have hv : 0 < v.1 := by simpa [v]
    by_cases h : ∃ a, residual r a v < 0
    · obtain ⟨a,h⟩ := h
      have hc : ContinuousAt (fun z => residual r a (shift j z u)) t :=
        ((show ContinuousAt (residual r a) v from
          (cut_global hk hr hv).continuousAt.sub (by fun_prop))).comp (f:=fun z => shift j z u) (path_der j u t).continuousAt
      refine ⟨0,le_rfl,?_⟩
      by_cases he : a=j
      · subst a
        apply (hasDerivAt_const t (mixed l (prob r i) v)).congr_of_eventuallyEq
        have h0 : residual r j v < t-t := by simpa
        have hc' : ContinuousAt (fun z => z-t) t := by fun_prop
        filter_upwards [hc'.eventually (lt_mem_nhds h0)] with z hz
        have H := mixed_shift hk hr hv l hl.le i j (z-t) h hz
        rw [show shift j (z-t) v = shift j z u by unfold v shift;rw [sub_smul];abel] at H
        exact H
      · have hm : a=i ∨ a ∈ l := by
          have hh := mem_univ (α:=Idx k) a
          rw [← ha] at hh
          simpa [he] using hh
        apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
        exact mixed_inactive hk hr (by simpa) l hl.le i a hz hm
    · push Not at h
      have hv' : Active r v := by
        refine ⟨hv,fun a => (h a).lt_of_ne' ?_⟩
        exact fun h0 => ht (Set.mem_iUnion.mpr ⟨a,h0,h⟩)
      have hf := (mixed_omega l (prob_omega hr0 hv' i)).differentiableAt (by simp)
      exact ⟨_,(full_mixed_positive hk hr1 hr.le hv' i (j::l) hn hi ha).le,
        hf.hasFDerivAt.comp_hasDerivAt t (path_der j u t)⟩
  · exact continuous_iff_continuousAt.mpr fun t =>
      (mixed_cont hr hk (by simpa using hu : 0 < (shift j t u).1) i l hl).comp (f:=fun z => shift j z u)
        (path_der j u t).continuousAt

end
end Entmax
