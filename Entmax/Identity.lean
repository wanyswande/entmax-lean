import Entmax.Series
open PowerSeries
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {p : ℝ} {b w β : Vec k}

def E (f : PS) := X * derivative ℝ f

lemma e_coeff (n : ℕ) (f : PS) : coeff n (E f) = n * coeff n f := by
  cases n with
  | zero => simp [E,coeff_zero_eq_constantCoeff]
  | succ n => rw [E,x_shift,coeff_derivative,Nat.cast_succ];ring

lemma conv (n : ℕ) (u v : PS) :
    coeff n (u*v) = ∑ l ∈ range (n+1), coeff l u * coeff (n-l) v := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma den_cf (p : ℝ) (b w : Vec k) (l : ℕ) :
    coeff l (den p b w) = ∑ i, w i * coeff l (primitive p (b i)) := by
  simp only [den,map_sum,coeff_C_mul]

lemma expandD (k n : ℕ) (D F : PS) (hD : constantCoeff D = 1) :
    coeff (n+1) (D*E F + C ((k:ℝ)+1)*(E D * F)) =
    (n+1:ℝ)*coeff (n+1) F +
    ∑ m ∈ range (n+1), ((k:ℝ)*(m+1)+(n+1)) * coeff (m+1) D * coeff (n-m) F := by
  rw [map_add, coeff_C_mul, conv, conv, mul_sum, ← sum_add_distrib, sum_range_succ']
  simp only [e_coeff,coeff_zero_eq_constantCoeff,hD,Nat.cast_zero,Nat.sub_zero,
    Nat.cast_succ,Nat.succ_sub_succ_eq_sub]
  rw [add_comm]
  congr 1
  · ring
  · refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring

def firstTerm (p : ℝ) (b w β : Vec k) (n : ℕ) :=
  ∑ l ∈ range (n+1), coeff l (den p b w) *
    ∑ i, β i * (b i * cf p b w (dec β i) (n-l))

lemma rec_eq (p : ℝ) (b w β : Vec k) (hw : ∑ i, w i = 1) (n : ℕ) :
    (n+1:ℝ)*cf p b w β (n+1) +
    ∑ m ∈ range (n+1), ((k:ℝ)*(m+1)+(n+1)) *
      coeff (m+1) (den p b w) * cf p b w β (n-m) = firstTerm p b w β n := by
  have hD := den_zero p b w hw
  unfold cf
  rw [← expandD k n _ _ hD]
  have h := congrArg (fun z : PS => X*z) (q_der p b w β hD)
  unfold E
  rw [show den p b w * (X * derivative ℝ (quotF p b w β)) +
        C ((k:ℝ)+1)*(X*derivative ℝ (den p b w)*quotF p b w β) =
        X*(den p b w * derivative ℝ (quotF p b w β) +
        C ((k:ℝ)+1)*derivative ℝ (den p b w)*quotF p b w β) by ring,h,x_shift,conv]
  simp only [map_sum,coeff_C_mul,firstTerm,cf,mul_assoc]

def lowerTerm (p : ℝ) (b w β : Vec k) (n : ℕ) :=
  ∑ l ∈ range (n+1), ∑ i, w i * coeff l (primitive p (b i)) *
     (b i * cf p b w (dec β i) (n-l))

lemma reassemble (p : ℝ) (b w β : Vec k) (i : Idx k) (n : ℕ) :
    (p+1)* (∑ l ∈ range (n+1), coeff l (primitive p (b i)) *
       (b i * cf p b w (dec β i) (n-l))) =
    b i*cf p b w (dec β i) n +
    ∑ m ∈ range (n+1), ((m:ℝ)+2)*coeff (m+1) (primitive p (b i))*cf p b w β (n-m) := by
  let U := primitive p (b i)
  let G := quotF p b w (dec β i)
  let F := quotF p b w β
  have he : X*(C (p+1)*(U*(C (b i)*G))) = (U+E U)*F - G := by
    have h : F = (1+C (b i)*X)*G := q_step p b w β i
    rw [h,← mul_assoc (U+E U)]
    change _ = (primitive p (b i)+X*derivative ℝ (primitive p (b i))) *
      (1+C (b i)*X)*G - G
    rw [show ∀ a : PS, a*G - G = (a-1)*G by intro a; ring, ← prim_id]
    dsimp [U]
    ring
  have h := congrArg (coeff (n+1)) he
  rw [x_shift,coeff_C_mul,conv,map_sub,conv] at h
  conv at h => rhs; lhs; rw [sum_range_succ']
  simp only [coeff_C_mul,map_add,e_coeff,Nat.cast_zero,Nat.cast_succ,
    Nat.sub_zero,Nat.succ_sub_succ_eq_sub] at h
  have h0 : coeff 0 U = 1 := by simp [U,prim_coeff,bin]
  have hs : coeff (n+1) F = coeff (n+1) G + b i*coeff n G := c_step p b w β i n
  rw [h0,hs] at h
  change (p+1)* (∑ l ∈ range (n+1), coeff l U * (b i * coeff (n-l) G)) =
    b i*coeff n G + ∑ m ∈ range (n+1), ((m:ℝ)+2)*coeff (m+1) U*coeff (n-m) F
  rw [h]
  simp only [zero_mul,add_zero,one_mul]
  rw [show ∀ a b c : ℝ, a+(b+c)-b = c+a by intros; ring]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  ring

lemma rec_lower (p : ℝ) (b w β : Vec k) (n : ℕ) :
    (p+1)*lowerTerm p b w β n = (∑ i, w i *(b i*cf p b w (dec β i) n)) +
    ∑ m ∈ range (n+1), ((m:ℝ)+2)*coeff (m+1) (den p b w)*cf p b w β (n-m) := by
  unfold lowerTerm
  rw [sum_comm,mul_sum]
  simp only [den_cf,mul_sum,sum_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [mul_assoc]
  have ht := congrArg (fun x => w i*x) (reassemble p b w β i n)
  simp only [mul_add,mul_sum, mul_assoc] at ht
  simpa only [mul_assoc,mul_comm,mul_left_comm] using ht

end
end Entmax
