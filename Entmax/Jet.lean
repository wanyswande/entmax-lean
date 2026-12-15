import Entmax.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open PowerSeries ContDiff Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

abbrev Smooth (f : ℝ → ℝ) := ContDiffAt ℝ ∞ f 0
def jet (f : ℝ → ℝ) : PS := mk fun n => iteratedDeriv n f 0 / (n.factorial:ℝ)

variable {f g : ℝ → ℝ}

lemma smooth_der (h : Smooth f) : Smooth (deriv f) := by
  have h1 := h.fderiv_right (m:=∞) (by simp)
  exact h1.clm_apply (contDiffAt_const (c:=(1:ℝ)))

lemma jet_cf (f : ℝ → ℝ) (n : ℕ) :
    coeff n (jet f) = iteratedDeriv n f 0 / (n.factorial:ℝ) := coeff_mk _ _

@[simp] lemma jet_zero (f : ℝ → ℝ) : constantCoeff (jet f) = f 0 := by
  simp [jet,constantCoeff_mk,iteratedDeriv_zero]

lemma jet_congr (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext n
  rw [jet_cf,jet_cf,h.iteratedDeriv_eq n]

lemma jet_const (x : ℝ) : jet (fun _ => x) = C x := by
  ext n
  rw [jet_cf,coeff_C,iteratedDeriv_const]
  split <;> simp_all

lemma jet_mul (hf : Smooth f) (hg : Smooth g) :
    jet (f*g) = jet f * jet g := by
  ext n
  rw [jet_cf,iteratedDeriv_mul (hf.of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))) (hg.of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))),conv,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [jet_cf,jet_cf,Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  field_simp

lemma jet_add (hf : Smooth f) (hg : Smooth g) :
    jet (f+g) = jet f + jet g := by
  ext n
  rw [jet_cf,iteratedDeriv_add (hf.of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))) (hg.of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))),
    map_add,jet_cf,jet_cf,add_div]

lemma jet_inv (hf : Smooth f) (h : f 0 ≠ 0) :
    jet (f⁻¹) = (jet f)⁻¹ := by
  have he : f*f⁻¹ =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := by
    filter_upwards [hf.continuousAt.eventually_ne h] with x hx
    exact mul_inv_cancel₀ hx
  have h1 := jet_congr he
  rw [jet_mul hf (hf.inv h),jet_const,map_one] at h1
  have h2 := PowerSeries.inv_mul_cancel (jet f) (by simpa using h)
  calc
    _ = ((jet f)⁻¹*jet f)*jet f⁻¹ := by rw [h2,one_mul]
    _ = _ := by rw [mul_assoc,h1,mul_one]

lemma jet_der (f : ℝ → ℝ) : jet (deriv f) = derivative ℝ (jet f) := by
  ext n
  rw [jet_cf,coeff_derivative,jet_cf,iteratedDeriv_succ',Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]
  field_simp

def line (a b : ℝ) : ℝ → ℝ := fun t => (1+b*t)^a

lemma smooth_line (a b : ℝ) : Smooth (line a b) := by
  have h : Smooth (fun t => 1+b*t) := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  exact (Real.contDiffAt_rpow_const_of_ne (p:=a) (x:=1+b*0) (by simp)).comp 0 h

lemma jet_line (a b : ℝ) : jet (line a b) = factor a b := by
  ext n
  induction n generalizing a with
  | zero => simp [coeff_zero_eq_constantCoeff,line,factor,bin]
  | succ n ih =>
    have hd : deriv (line a b) =ᶠ[𝓝 0] (fun t => (a*b)*line (a-1) b t) := by
      have hc : ContinuousAt (fun t : ℝ => 1+b*t) 0 := by fun_prop
      filter_upwards [hc.eventually_ne (by simp : (1+b*(0:ℝ)) ≠ 0)] with t ht
      have h : HasDerivAt (fun y => 1+b*y) b t := by
        simpa using ((hasDerivAt_id' t).const_mul b).const_add 1
      rw [show deriv (line a b) t = _ from (h.rpow_const (p:=a) (.inl ht)).deriv]
      unfold line;ring
    apply mul_right_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    rw [← coeff_derivative,← jet_der,jet_congr hd,← coeff_derivative,fact_der,
      coeff_C_mul, ← ih (a-1),jet_cf,jet_cf,iteratedDeriv_const_mul_field]
    ring

end
end Entmax
