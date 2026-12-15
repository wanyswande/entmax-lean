import Entmax.Welfare
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}

variable {a : Idx k}

lemma welfare_boundary (hr : 0 < r) (P : ProbabilityMeasure (Cube a)) (x : Vec k)
    (hx : ∀ j, j ≠ a → x a + 1 ≤ x j) :
    welfare P x - potential r x = 1/(r+1)-1 := by
  have hw : welfare P x = x a := by
    have he : (fun e : Cube a => best x e) = fun _ => x a := by
      ext e
      have h : e ∈ event a a x := by
        intro j
        by_cases hj : j=a
        · subst j;exact le_rfl
        have hu : e.val j ≤ 1 := by simpa [wall,hj] using e.property.2 j
        rw [cube_zero e.property]
        linarith [hx j hj]
      rw [best_eq x e h,cube_zero e.property,sub_zero]
    unfold welfare
    rw [he]
    simp
  have he (t : ℝ) (ht : 0 < t) : ∑ j, posPow t (x a + 1 - x j) = 1 := by
    rw [sum_eq_single a]
    · simp [posPow]
    · intro j _ hj
      rw [posPow,max_eq_right (sub_nonpos.mpr (hx j hj)),Real.zero_rpow ht.ne']
    simp
  have hcut : cut r (1,x) = x a + 1 := cut_unique hr _ one_pos (he r hr)
  rw [hw,potential,hcut,he _ (by linarith)]
  ring

lemma pc (hr : 0 < r) (i : Idx k) (x : Vec k) :
    Continuous (fun t => prob r i (1,bump x i t)) :=
  continuous_iff_continuousAt.mpr fun _ => (prob_x hr i _).comp (bump_cont x i).continuousAt

lemma welfare_eq (hr : 0 < r) (P : ProbabilityMeasure (Cube a))
    (h : ∀ x, (P : Measure (Cube a)).real (event a a x) = prob r a (1,x)) (x : Vec k) :
    welfare P x - potential r x = 1/(r+1)-1 := by
  let f := fun t => welfare P (bump x a t)
  let g := fun t => potential r (bump x a t)
  let p := fun t => prob r a (1,bump x a t)
  have df : ∀ t, HasDerivAt f (p t) t := by
    apply supporting_der _ (pc hr a x)
    intro s t
    simpa only [f,bump_pair,h] using welfare_bound P (bump x a s) a (t-s)
  have dg : ∀ t, HasDerivAt g (p t) t := by
    apply supporting_der _ (pc hr a x)
    intro s t
    simpa only [g,bump_pair] using pot_bound hr (bump x a s) a (t-s)
  have dz (t : ℝ) : HasDerivAt (fun s => f s - g s) 0 t := by
    have u := (df t).sub (dg t)
    rw [sub_self] at u
    exact u
  let t := univ.inf' univ_nonempty x - x a - 1
  have hz : ∀ j, j ≠ a → bump x a t a + 1 ≤ bump x a t j := by
    intro j hj
    simp only [bump,if_true,if_neg hj,add_zero,t]
    linarith [inf'_le x (mem_univ j)]
  have he := is_const_of_deriv_eq_zero (f:=fun s => f s - g s)
    (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) 0 t
  simpa only [f,g,bump_zero] using he.trans (welfare_boundary hr P _ hz)

lemma simultaneous (hr : 0 < r) (P : ProbabilityMeasure (Cube a))
    (h : ∀ x, (P : Measure (Cube a)).real (event a a x) = prob r a (1,x)) (x : Vec k) (i : Idx k) :
    (P : Measure (Cube a)).real (event a i x) = prob r i (1,x) := by
  have hd (t : ℝ) : t * prob r i (1,bump x i t) ≤ t * (P : Measure (Cube a)).real (event a i x) := by
    have hb := pot_bound hr (bump x i t) i (0-t)
    rw [bump_pair,bump_zero] at hb
    linarith [welfare_bound P x i t,welfare_eq hr P h x,welfare_eq hr P h (bump x i t)]
  have hc := (pc hr i x).continuousAt (x:=0)
  refine le_antisymm ?_ ?_
  · have h0 := ge_of_tendsto (hc.continuousWithinAt (s:=Set.Iio (0:ℝ)))
      (show ∀ᶠ t in 𝓝[<] (0:ℝ), (P : Measure (Cube a)).real (event a i x) ≤
        prob r i (1,bump x i t) from by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact le_of_not_gt fun he => (hd t).not_gt (mul_lt_mul_of_neg_left he ht))
    simpa using h0
  · have h0 := le_of_tendsto (hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)))
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), prob r i (1,bump x i t) ≤
        (P : Measure (Cube a)).real (event a i x) from by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (mul_le_mul_iff_right₀ (show 0 < t from ht)).mp (hd t))
    simpa using h0

end
end Entmax
