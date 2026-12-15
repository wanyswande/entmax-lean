import Entmax.RealDerivative
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Filter Topology ContDiff
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

abbrev Space (k : ℕ) := ℝ × Vec k
variable {k : ℕ} {r : ℝ}
def volumeAt (r : ℝ) (x : Vec k) (s : ℝ) := ∑ i, (max (s-x i) 0)^r
open scoped Classical in
def cut (r : ℝ) (u : Space k) : ℝ :=
  if h : ∃ s, volumeAt r u.2 s = u.1 then h.choose else 0

lemma volume_mono (hr : 0 < r) (x : Vec k) : Monotone (volumeAt r x) := by
  intro a b h
  exact sum_le_sum fun i _ => Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_right h (x i)) le_rfl) hr.le

lemma cut_unique (hr : 0 < r) (u : Space k) (hu : 0 < u.1) {s : ℝ}
    (hs : volumeAt r u.2 s = u.1) : cut r u = s := by
  have uniq : ∀ a c : ℝ, volumeAt r u.2 a = u.1 → volumeAt r u.2 c = u.1 → c ≤ a := by
    intro a c ha hc
    by_contra! hlt
    obtain ⟨i,hi⟩ : ∃ i, 0 < c-u.2 i := by
      by_contra! h
      have hz : volumeAt r u.2 c = 0 := by
        exact sum_eq_zero fun i _ => by rw [max_eq_right (h i),Real.zero_rpow hr.ne']
      linarith
    have hsum : volumeAt r u.2 a < volumeAt r u.2 c := by
      apply sum_lt_sum
      · intro j _
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hr.le
      · refine ⟨i,mem_univ _,Real.rpow_lt_rpow (le_max_right _ _) ?_ hr⟩
        rw [max_eq_left hi.le]
        exact max_lt (by linarith) hi
    linarith
  have h : ∃ t, volumeAt r u.2 t = u.1 := ⟨s,hs⟩
  rw [cut,dif_pos h]
  exact le_antisymm (uniq s _ hs h.choose_spec) (uniq _ s h.choose_spec hs)

lemma cut_spec (hr : 0 < r) (u : Space k) (hu : 0 < u.1) :
    volumeAt r u.2 (cut r u) = u.1 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ u.2 univ_nonempty
  let a := u.2 i
  let c := a + u.1^(r⁻¹)
  have h0 : volumeAt r u.2 a = 0 := by
    exact sum_eq_zero fun j hj => by
      rw [max_eq_right (sub_nonpos.mpr (hi j hj)), Real.zero_rpow hr.ne']
  have h1 : u.1 ≤ volumeAt r u.2 c := by
    have h := single_le_sum (s:=univ) (f:=fun j => (max (c-u.2 j) 0)^r)
      (fun j _ => Real.rpow_nonneg (le_max_right _ _) r) (mem_univ i)
    rw [show c-u.2 i = u.1^r⁻¹ by unfold c a;ring, max_eq_left (by positivity),
      Real.rpow_inv_rpow hu.le hr.ne'] at h
    exact h
  have hc : Continuous (volumeAt r u.2) := by
    unfold volumeAt
    fun_prop (disch := intros; positivity)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc
    (show a ≤ c by unfold c; exact le_add_of_nonneg_right (by positivity))
    hc.continuousOn (show u.1 ∈ Set.Icc _ _ from ⟨h0.trans_le hu.le,h1⟩)
  rw [cut_unique hr u hu hs,hs]

def residual (r : ℝ) (i : Idx k) (u : Space k) := cut r u-u.2 i
def prob (r : ℝ) (i : Idx k) (u : Space k) := (max (residual r i u) 0)^r
def Active (r : ℝ) (u : Space k) := 0 < u.1 ∧ ∀ i, 0 < residual r i u

lemma lin_inv {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have e (x : ℝ) : L x = x*(L 1) := by simpa using L.map_smul x (1:ℝ)
  refine ⟨{ toFun := L, invFun := fun x => x/(L 1)
            left_inv := fun x => by change L x / L 1 = x; rw [e x]; field_simp
            right_inv := fun x => by rw [e (x / L 1)]; field_simp
            map_add' := L.map_add, map_smul' := L.map_smul
            continuous_toFun := L.continuous
            continuous_invFun := by fun_prop }, ?_⟩
  exact ContinuousLinearMap.ext fun _ => rfl

def auxEq (r : ℝ) (z : Space k × ℝ) := (∑ i, (z.2 - z.1.2 i)^r) - z.1.1

lemma cut_smooth (hr : 0 < r) {u : Space k} (hu : Active r u) :
    ContDiffAt ℝ ω (cut r) u := by
  let z := (u,cut r u)
  let g (i : Idx k) (y : Space k × ℝ) := y.2 - y.1.2 i
  have hg (i) : 0 < g i z := hu.2 i
  have hg' (i) : ContDiffAt ℝ ω (g i) z := by unfold g; fun_prop
  have h : ContDiffAt ℝ ω (auxEq (k:=k) r) z := by
    refine ContDiffAt.sub (ContDiffAt.sum fun i _ => ?_) (by fun_prop)
    exact (Real.contDiffAt_rpow_const_of_ne (hg i).ne').comp z (hg' i)
  have hp : ω ≠ 0 := by simp
  have hinv : (fderiv ℝ (auxEq r) z ∘L ContinuousLinearMap.inr ℝ (Space k) ℝ).IsInvertible := by
    apply lin_inv
    let a := ContinuousLinearMap.inr ℝ (Space k) ℝ 1
    have hg1 (i) : fderiv ℝ (g i) z a = 1 := by
      have dh := ((hasFDerivAt_snd (𝕜:=ℝ)).sub
        ((hasFDerivAt_apply (𝕜:=ℝ) i u.2).comp z
          ((hasFDerivAt_snd (𝕜:=ℝ)).comp z (hasFDerivAt_fst (𝕜:=ℝ)))))
      rw [show fderiv ℝ (g i) z = _ from dh.fderiv]
      simp [a]
    have hd := (HasFDerivAt.fun_sum (u:=univ) fun i _ =>
      ((hg' i).differentiableAt hp).hasFDerivAt.rpow_const (p:=r) (.inl (hg i).ne')).sub
      ((hasFDerivAt_fst (𝕜:=ℝ)).comp z (hasFDerivAt_fst (𝕜:=ℝ)))
    change fderiv ℝ (auxEq r) z a ≠ 0
    rw [show fderiv ℝ (auxEq r) z = _ from hd.fderiv]
    simp only [_root_.sub_apply,_root_.sum_apply,
      _root_.smul_apply, hg1, smul_eq_mul,mul_one]
    have hh : 0 < ∑ i, r*(g i z)^(r-1) :=
      sum_pos (fun i _ => mul_pos hr (Real.rpow_pos_of_pos (hg i) _)) univ_nonempty
    simpa [a] using hh.ne'
  let G := h.implicitFunction hp hinv
  have hG : ContDiffAt ℝ ω G u := h.contDiffAt_implicitFunction hp hinv
  have hz : auxEq r z = 0 := by
    have he := cut_spec hr u hu.1
    unfold volumeAt at he
    have hx (i) : 0 ≤ cut r u-u.2 i := (hu.2 i).le
    simp only [max_eq_left (hx _)] at he
    exact sub_eq_zero.mpr he
  have h0 : G u = cut r u := h.implicitFunction_apply_self hp hinv
  have he : ∀ᶠ v in 𝓝 u, ∀ i, 0 < G v - v.2 i := by
    refine eventually_all.mpr fun i => ?_
    have hct : ContinuousAt (fun v => G v-v.2 i) u := hG.continuousAt.sub (by fun_prop)
    exact hct.eventually (lt_mem_nhds (by change 0 < G u-u.2 i; rw [h0]; exact hu.2 i))
  apply hG.congr_of_eventuallyEq
  filter_upwards [he,h.eventually_apply_implicitFunction hp hinv,
    (continuousAt_fst (p:=u)).eventually (lt_mem_nhds hu.1)] with v hv hv' hv0
  apply cut_unique hr v hv0
  unfold volumeAt
  simp only [max_eq_left (hv _).le]
  exact sub_eq_zero.mp (hv'.trans hz)

end
end Entmax
