import Entmax.Threshold
open Filter Topology ContDiff
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {u : Space k} {r : ℝ}
abbrev Omega (F : Space k → ℝ) (x : Space k) := ContDiffAt ℝ ω F x

def dm (k : ℕ) : Space k := (1,0)
def dg (i : Idx k) : Space k := (0,Pi.single i 1)
def dir (v : Space k) (F : Space k → ℝ) (x : Space k) := fderiv ℝ F x v

variable {F G : Space k → ℝ}

lemma dir_congr (v : Space k) (h : F =ᶠ[𝓝 u] G) :
    dir v F =ᶠ[𝓝 u] dir v G := by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with x hx
  unfold dir
  rw [hx]

lemma dir_iter_congr (v : Space k) (n : ℕ) (h : F =ᶠ[𝓝 u] G) :
    (dir v)^[n] F =ᶠ[𝓝 u] (dir v)^[n] G := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact dir_congr v ih

lemma sd (v : Space k) (hf : Omega F u) : Omega (dir v F) u :=
  (hf.fderiv_right (m:=ω) (by simp)).clm_apply contDiffAt_const

lemma dmul (v : Space k) (hf : Omega F u) (hg : Omega G u) :
    dir v (F*G) u = F u * dir v G u + G u * dir v F u := by
  have H := ((hf.differentiableAt (by simp)).hasFDerivAt.mul
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
  unfold dir
  rw [H]
  simp [smul_eq_mul]

lemma d2 (v w : Space k) (hf : Omega F u) :
    dir v (dir w F) u = fderiv ℝ (fderiv ℝ F) u v w := by
  have hd := (hf.fderiv_right (m:=ω) (by simp)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) w u)).fderiv
  change fderiv ℝ (fun x => fderiv ℝ F x w) u v = _
  rw [he]
  simp

lemma commute (v w : Space k) (hf : Omega F u) :
    dir v (dir w F) u = dir w (dir v F) u := by
  rw [d2 v w hf,d2 w v hf]
  exact hf.isSymmSndFDerivAt_of_omega v w

lemma commute_iter (v w : Space k) (n : ℕ) (hf : Omega F u) :
    dir v ((dir w)^[n] F) u = (dir w)^[n] (dir v F) u := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih (sd w hf)]
    apply Filter.EventuallyEq.eq_of_nhds
    apply dir_iter_congr
    filter_upwards [hf.eventually (by simp)] with x hx
    exact commute v w hx

def slope (r : ℝ) (i : Idx k) (u : Space k) := r*(residual r i u)^(r-1)
def total (r : ℝ) (u : Space k) := ∑ i, slope r i u

lemma near_active (hr : 0 < r) (hu : Active r u) :
    ∀ᶠ x in 𝓝 u, Active r x := by
  have h : ∀ᶠ x in 𝓝 u, ∀ i, 0 < residual r i x := by
    apply eventually_all.mpr
    intro i
    have H : ContinuousAt (residual r i) u := (cut_smooth hr hu).continuousAt.sub (by fun_prop)
    exact H.eventually (lt_mem_nhds (hu.2 i))
  exact ((continuousAt_fst (p:=u)).eventually (lt_mem_nhds hu.1)).and h

lemma slope_sm (hr : 0 < r) (hu : Active r u) (i : Idx k) : Omega (slope r i) u :=
  contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (hu.2 i).ne').comp u
    (show Omega (residual r i) u from (cut_smooth hr hu).sub (by fun_prop)))

lemma tot_pos (hr : 0 < r) (hu : Active r u) : 0 < total r u :=
  sum_pos (fun i _ => mul_pos hr (Real.rpow_pos_of_pos (hu.2 i) _)) univ_nonempty

lemma hres (hr : 0 < r) (hu : Active r u) (i : Idx k) :
    HasFDerivAt (residual r i)
      (fderiv ℝ (cut r) u - (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec k))) u :=
  ((cut_smooth hr hu).differentiableAt (by simp)).hasFDerivAt.sub
    ((hasFDerivAt_apply (𝕜:=ℝ) i u.2).comp u (hasFDerivAt_snd (𝕜:=ℝ)))

lemma dir_cut (hr : 0 < r) (hu : Active r u) (v : Space k) :
    total r u * dir v (cut r) u = v.1 + ∑ i, slope r i u*v.2 i := by
  have he : (fun y : Space k => ∑ i, (residual r i y)^r) =ᶠ[𝓝 u] Prod.fst := by
    filter_upwards [near_active hr hu] with y hy
    have hs := cut_spec hr y hy.1
    unfold volumeAt at hs
    have h0 (i) : 0 ≤ cut r y-y.2 i := (hy.2 i).le
    simp only [max_eq_left (h0 _)] at hs
    exact hs
  have hh := (HasFDerivAt.fun_sum (u:=univ) fun i _ =>
    (hres hr hu i).rpow_const (p:=r) (.inl (hu.2 i).ne')).fderiv
  rw [he.fderiv_eq,hasFDerivAt_fst.fderiv] at hh
  have hl := DFunLike.congr_fun hh v
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,_root_.sub_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,mul_sub,sum_sub_distrib,← sum_mul] at hl
  change v.1 = total r u * dir v (cut r) u - ∑ i, slope r i u * v.2 i at hl
  linarith only [hl]

lemma cut_m (hr : 0 < r) (hu : Active r u) : dir (dm k) (cut r) u = (total r u)⁻¹ := by
  have h := dir_cut hr hu (dm k)
  simp [dm] at h
  exact (eq_inv_of_mul_eq_one_right h)

lemma cut_g (hr : 0 < r) (hu : Active r u) (i : Idx k) :
    dir (dg i) (cut r) u = slope r i u * dir (dm k) (cut r) u := by
  have h := dir_cut hr hu (dg i)
  apply mul_left_cancel₀ (tot_pos hr hu).ne'
  rw [h,cut_m hr hu, mul_left_comm, mul_inv_cancel₀ (tot_pos hr hu).ne']
  simp [dg,Pi.single_apply]

lemma dprob (hr : 0 < r) (hu : Active r u) {i j : Idx k} (hij : i ≠ j) :
    dir (dg j) (prob r i) u = slope r i u * dir (dg j) (cut r) u := by
  have he : prob r i =ᶠ[𝓝 u] (fun x => (residual r i x)^r) := by
    filter_upwards [near_active hr hu] with y hy
    exact congrArg (fun t : ℝ => t^r) (max_eq_left (hy.2 i).le)
  rw [dir,he.fderiv_eq,((hres hr hu i).rpow_const (p:=r) (.inl (hu.2 i).ne')).fderiv]
  simp [dir,slope,dg,hij]

lemma dslope (hr : 0 < r) (hu : Active r u) {i j : Idx k} (hij : i ≠ j) :
    dir (dg j) (slope r i) u * dir (dm k) (cut r) u =
    dir (dm k) (slope r i) u * dir (dg j) (cut r) u := by
  have he := ((hres hr hu i).rpow_const (p:=r-1) (.inl (hu.2 i).ne')).const_mul r
  unfold dir
  rw [show fderiv ℝ (slope r i) u = _ from he.fderiv]
  simp [dg,dm,hij]
  ring

end
end Entmax
