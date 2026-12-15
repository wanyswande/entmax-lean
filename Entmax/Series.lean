import Entmax.Base
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
open PowerSeries
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

abbrev PS := PowerSeries ℝ

/-- Coefficients of (1+bz)^a. -/
def bin (a b : ℝ) : ℕ → ℝ
| 0 => 1
| n+1 => (a-n)*b*bin a b n / (n+1:ℝ)

def factor (a b : ℝ) : PS := mk (bin a b)
def primitive (p b : ℝ) : PS := mk fun n => bin p b n / (n+1:ℝ)
def den {k : ℕ} (p : ℝ) (b w : Vec k) : PS :=
  ∑ i, C (w i) * primitive p (b i)
def numer {k : ℕ} (b β : Vec k) : PS := ∏ i, factor (β i) (b i)
def quotF {k : ℕ} (p : ℝ) (b w β : Vec k) : PS :=
  numer b β * ((den p b w)⁻¹)^(k+1)
def cf {k : ℕ} (p : ℝ) (b w β : Vec k) (n : ℕ) : ℝ := coeff n (quotF p b w β)
variable {k : ℕ} {p : ℝ} {b w β : Vec k}

lemma bin_down (a b : ℝ) (n : ℕ) : a*bin (a-1) b n = (a-n)*bin a b n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin,bin,Nat.cast_succ]
    field_simp
    linear_combination (a - 1 - n)*b*ih

lemma bin_add (a b : ℝ) (n : ℕ) :
    bin a b (n+1) = bin (a-1) b (n+1) + b*bin (a-1) b n := by
  rw [bin,bin]
  field_simp
  linear_combination -b*bin_down a b n

lemma x_shift (f : PS) (n : ℕ) : coeff (n+1) (X*f) = coeff n f := by
  simpa only [pow_one, mul_comm] using coeff_mul_X_pow f 1 n

lemma fact_step (a b : ℝ) :
    factor a b = (1 + C b * X)*factor (a-1) b := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,factor,bin]
  | succ n =>
    rw [add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,x_shift]
    simp only [factor,coeff_mk]
    exact bin_add a b n

lemma fact_der (a b : ℝ) :
    derivative ℝ (factor a b) = C (a*b)*factor (a-1) b := by
  ext n
  rw [coeff_derivative,coeff_C_mul]
  simp only [factor,coeff_mk]
  rw [bin]
  field_simp
  linear_combination -b*bin_down a b n

lemma prim_coeff (p b : ℝ) (n : ℕ) :
    coeff n (primitive p b) = bin p b n / (n+1:ℝ) := coeff_mk _ _

lemma prim_id (p b : ℝ) :
    C (p+1)*primitive p b*(C b*X) =
    (primitive p b + X*derivative ℝ (primitive p b))*(1+C b*X)-1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,primitive,bin]
  | succ n =>
    rw [show C (p+1)*primitive p b*(C b*X) = C ((p+1)*b)*(X*primitive p b)
           by rw [map_mul]; ring, coeff_C_mul,x_shift, map_sub,coeff_one, if_neg (by omega),
           sub_zero, mul_add,mul_one,show (primitive p b + X*derivative ℝ (primitive p b))*(C b*X) =
           C b*(X*(primitive p b + X*derivative ℝ (primitive p b))) by ring,
           map_add,coeff_C_mul,x_shift,map_add,x_shift,coeff_derivative,map_add]
    have hx : coeff n (X*derivative ℝ (primitive p b)) =
        n * coeff n (primitive p b) := by
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff]
      | succ m => rw [x_shift,coeff_derivative,Nat.cast_succ]; ring
    rw [hx, prim_coeff,prim_coeff,bin,Nat.cast_succ]
    field_simp
    ring

lemma num_erase (b β : Vec k) (i : Idx k) :
    numer b (dec β i) = factor (β i - 1) (b i) *
      ∏ h ∈ univ.erase i, factor (β h) (b h) := by
  unfold numer
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [dec]
  · exact prod_congr rfl (fun h hh => by simp [dec,(mem_erase.mp hh).1.symm])

lemma q_step (p : ℝ) (b w β : Vec k) (i : Idx k) :
    quotF p b w β = (1+C (b i)*X) * quotF p b w (dec β i) := by
  unfold quotF
  rw [num_erase]
  unfold numer
  rw [← mul_prod_erase _ _ (mem_univ i),fact_step (β i)]
  ring

lemma ps_prod_der {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → PS) :
    derivative ℝ (∏ i ∈ s, f i) =
    ∑ i ∈ s, derivative ℝ (f i) * ∏ h ∈ s.erase i, f h := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, sum_insert ha,erase_insert ha,ih]
    simp only [smul_eq_mul, mul_sum]
    rw [add_comm, mul_comm (∏ h ∈ s, f h)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have h : a ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne h,prod_insert (by simp [ha])]
    ring

lemma q_der (p : ℝ) (b w β : Vec k) (hw : constantCoeff (den p b w) = 1) :
    den p b w * derivative ℝ (quotF p b w β) +
      C ((k:ℝ)+1) * derivative ℝ (den p b w) * quotF p b w β =
    den p b w * ∑ i, C (β i * b i)*quotF p b w (dec β i) := by
  have dn : derivative ℝ (numer b β) =
      ∑ i, C (β i*b i) * numer b (dec β i) := by
    unfold numer
    rw [ps_prod_der]
    refine sum_congr rfl fun i _ => ?_
    rw [fact_der, mul_assoc, ← num_erase]
    rfl
  have h := PowerSeries.mul_inv_cancel (den p b w) (by rw [hw]; norm_num)
  have Ck : (C ((k:ℝ)+1) : PS) = ((k:PS)+1) := by simp
  unfold quotF
  simp only [Derivation.leibniz, dn, derivative_pow, derivative_inv',smul_eq_mul,
    Nat.add_sub_cancel, Nat.cast_succ,Ck, ← mul_assoc (C _), ← sum_mul]
  linear_combination -numer b β * ((k:PS)+1) * ((den p b w)⁻¹)^(k+1) *
    derivative ℝ (den p b w) * h

lemma qzero (p : ℝ) (b w β : Vec k) (hw : ∑ i, w i = 1) :
    cf p b w β 0 = 1 := by
  simp [cf,coeff_zero_eq_constantCoeff,quotF,numer,den,factor,primitive,bin,hw]

lemma den_zero (p : ℝ) (b w : Vec k) (hw : ∑ i, w i = 1) :
    constantCoeff (den p b w) = 1 := by
  simp [den,primitive,bin,hw]

lemma c_step (p : ℝ) (b w β : Vec k) (i : Idx k) (m : ℕ) :
    cf p b w β (m+1) = cf p b w (dec β i) (m+1) + b i*cf p b w (dec β i) m := by
  unfold cf
  rw [q_step p b w β i,add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,x_shift]

end
end Entmax
