import Entmax.Mixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Filter Topology ContDiff
open Set (Iic Ici mem_Iic mem_Ici)
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {u : Space k} {r : ℝ}

def posPow (r t : ℝ) := (max t 0)^r

lemma posPow_der (hr : 1 < r) (x : ℝ) :
    HasDerivAt (posPow r) (r*posPow (r-1) x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have he : posPow r =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact (congrArg (fun t : ℝ => t^r) (max_eq_right hy.le)).trans
        (Real.zero_rpow (by linarith : r ≠ 0))
    rw [show posPow (r-1) x = 0 by simp [posPow,max_eq_right h.le,
      Real.zero_rpow (by linarith : r-1 ≠ 0)],mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he
  · have h0 : posPow r 0 = 0 := by simp [posPow,Real.zero_rpow (by linarith : r ≠ 0)]
    have h1 : posPow (r-1) 0 = 0 := by simp [posPow,Real.zero_rpow (by linarith : r-1 ≠ 0)]
    have hl : HasDerivWithinAt (posPow r) 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr
        (fun y hy => by rw [posPow,max_eq_right (mem_Iic.mp hy),Real.zero_rpow (by linarith : r ≠ 0)]) h0
    have hr' := (Real.hasDerivAt_rpow_const (x:=0) (p:=r) (.inr hr.le))
    rw [Real.zero_rpow (by linarith : r-1 ≠ 0),mul_zero] at hr'
    have hu : HasDerivWithinAt (posPow r) 0 (Ici 0) 0 := hr'.hasDerivWithinAt.congr
      (fun y hy => by rw [posPow,max_eq_left (mem_Ici.mp hy)]) (by simp [posPow])
    rw [h1,mul_zero]
    simpa using hl.union hu
  · have he : posPow r =ᶠ[𝓝 x] (fun y => y^r) := by
      filter_upwards [lt_mem_nhds h] with y hy
      rw [posPow,max_eq_left hy.le]
    rw [show posPow (r-1) x = x^(r-1) from congrArg (fun t : ℝ => t^(r-1)) (max_eq_left h.le)]
    exact (Real.hasDerivAt_rpow_const (.inl h.ne')).congr_of_eventuallyEq he

lemma posPow_smooth (n : ℕ) (hr : (n:ℝ) < r) : ContDiff ℝ n (posPow r) := by
  induction n generalizing r with
  | zero =>
    norm_num at hr
    rw [Nat.cast_zero,contDiff_zero]
    unfold posPow
    fun_prop (disch := intros; positivity)
  | succ n ih =>
    rw [Nat.cast_succ] at hr
    have h := posPow_der (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 < r)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun y => (h y).differentiableAt,by simp,?_⟩
    have he : deriv (posPow r) = fun x => r*posPow (r-1) x := funext fun x => (h x).deriv
    rw [he]
    exact contDiff_const.mul (ih (by linarith))

lemma cut_global {n : ℕ} (hn : 1 ≤ n) (hr : (n:ℝ) < r) (hu : 0 < u.1) :
    ContDiffAt ℝ n (cut r) u := by
  have hr1 : 1 < r := lt_of_le_of_lt (by exact_mod_cast hn) hr
  have hr0 : 0 < r := by linarith
  let z := (u,cut r u)
  let g (i : Idx k) (y : Space k × ℝ) := y.2 - y.1.2 i
  let f := fun y : Space k × ℝ => (∑ i, posPow r (g i y)) - y.1.1
  have hg' (i) : ContDiffAt ℝ n (g i) z := by unfold g; fun_prop
  have h : ContDiffAt ℝ n f z := by
    refine ContDiffAt.sub (ContDiffAt.sum fun i _ => ?_) (by fun_prop)
    exact (posPow_smooth n hr).contDiffAt.comp z (hg' i)
  have hp : (n:ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hz : f z = 0 := sub_eq_zero.mpr (cut_spec hr0 u hu)
  have hinv : (fderiv ℝ f z ∘L ContinuousLinearMap.inr ℝ (Space k) ℝ).IsInvertible := by
    apply lin_inv
    let a := ContinuousLinearMap.inr ℝ (Space k) ℝ 1
    have hg1 (i) : fderiv ℝ (g i) z a = 1 := by
      have dh := ((hasFDerivAt_snd (𝕜:=ℝ)).sub
        ((hasFDerivAt_apply (𝕜:=ℝ) i u.2).comp z
          ((hasFDerivAt_snd (𝕜:=ℝ)).comp z (hasFDerivAt_fst (𝕜:=ℝ)))))
      rw [show fderiv ℝ (g i) z = _ from dh.fderiv]
      simp [a]
    have hd := (HasFDerivAt.fun_sum (u:=univ) fun i _ =>
      (posPow_der hr1 (g i z)).comp_hasFDerivAt z
        ((hg' i).differentiableAt hp).hasFDerivAt).sub
      ((hasFDerivAt_fst (𝕜:=ℝ)).comp z (hasFDerivAt_fst (𝕜:=ℝ)))
    change fderiv ℝ f z a ≠ 0
    rw [show fderiv ℝ f z = _ from hd.fderiv]
    have hh : 0 < ∑ i, r*posPow (r-1) (g i z) := by
      obtain ⟨i,hi⟩ : ∃ i, 0 < g i z := by
        by_contra! hn'
        have hs : (∑ i, posPow r (g i z)) = 0 :=
          sum_eq_zero fun i _ => by rw [posPow,max_eq_right (hn' i),Real.zero_rpow hr0.ne']
        change (∑ i, posPow r (g i z)) - u.1 = 0 at hz
        linarith
      apply sum_pos'
      · exact fun i _ => mul_nonneg hr0.le (Real.rpow_nonneg (le_max_right _ _) _)
      · exact ⟨i,mem_univ _,mul_pos hr0 (Real.rpow_pos_of_pos (lt_max_of_lt_left hi) _)⟩
    simp [a] at hg1
    simpa [a,hg1] using hh.ne'
  have hG : ContDiffAt ℝ n (h.implicitFunction hp hinv) u := h.contDiffAt_implicitFunction hp hinv
  apply hG.congr_of_eventuallyEq
  filter_upwards [h.eventually_apply_implicitFunction hp hinv,
    (continuousAt_fst (p:=u)).eventually (lt_mem_nhds hu)] with v hv' hv0
  exact cut_unique hr0 v hv0 (sub_eq_zero.mp (hv'.trans hz))

lemma prob_global (hr : (k:ℝ) < r) (hk : 1 ≤ k) (hu : 0 < u.1) (i : Idx k) :
    ContDiffAt ℝ k (prob r i) u :=
  (posPow_smooth k hr).contDiffAt.comp u ((cut_global hk hr hu).sub
    (show ContDiffAt ℝ k (fun y : Space k => y.2 i) u by fun_prop))

lemma mixed_smooth {f : Space k → ℝ} (l : List (Idx k)) (m : ℕ)
    (h : ContDiffAt ℝ (l.length+m : ℕ) f u) :
    ContDiffAt ℝ m (mixed l f) u := by
  induction l generalizing m with
  | nil => simpa [mixed] using h
  | cons i l ih =>
    have ht := ih (m+1) (by simpa [add_assoc,add_comm,add_left_comm] using h)
    exact (ht.fderiv_right (m:=(m:ℕ∞ω)) (by simp)).clm_apply contDiffAt_const

lemma mixed_cont (hr : (k:ℝ) < r) (hk : 1 ≤ k) (hu : 0 < u.1)
    (i : Idx k) (l : List (Idx k)) (hl : l.length = k) :
    ContinuousAt (mixed l (prob r i)) u :=
  (mixed_smooth l 0 (by simpa [hl] using prob_global hr hk hu i)).continuousAt

lemma mixed_omega {f : Space k → ℝ} (l : List (Idx k)) (h : Omega f u) :
    Omega (mixed l f) u := by
  induction l with
  | nil => exact h
  | cons i l ih => exact sd _ ih

lemma prob_omega (hr : 0 < r) (hu : Active r u) (i : Idx k) : Omega (prob r i) u := by
  have h : Omega (fun y => residual r i y ^ r) u :=
    (Real.contDiffAt_rpow_const_of_ne (hu.2 i).ne').comp u
      (show Omega (residual r i) u from (cut_smooth hr hu).sub (by fun_prop))
  apply h.congr_of_eventuallyEq
  filter_upwards [near_active hr hu] with y hy
  rw [prob,max_eq_left (hy.2 i).le]

end
end Entmax
