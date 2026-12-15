import Entmax.Start
import Entmax.Identity
open PowerSeries
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k j n : ℕ} {p : ℝ} {b w β : Vec k}

def Below (p : ℝ) (b w : Vec k) (j : ℕ) :=
  ∀ m, m < j → ∀ γ : Vec k, Good p m γ → 0 < cf p b w γ m

lemma bin_pos (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : (n:ℝ) ≤ p) :
    0 < bin p b n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rw [bin]
    exact div_pos (mul_pos (mul_pos (by linarith) hb) (ih (by linarith))) (by positivity)

lemma bin_nn (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : (n:ℝ) ≤ p+1) :
    0 ≤ bin p b n := by
  cases n with
  | zero => simp [bin]
  | succ n =>
    rw [Nat.cast_succ] at hn
    rw [bin]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hb.le)
        (bin_pos b hb n (by linarith : (n:ℝ) ≤ p)).le) (by positivity)

lemma h_nn (hw : Weights b w p) (n : ℕ) (hn : (n:ℝ) ≤ p+1) :
    0 ≤ coeff n (den p b w) := by
  rw [den_cf]
  refine sum_nonneg fun i _ => mul_nonneg (hw.wp i).le ?_
  rw [prim_coeff]
  exact div_nonneg (bin_nn _ (hw.bp i) n hn) (by positivity)

lemma bin_scale (p b : ℝ) (l : ℕ) : bin p b l = bin p 1 l * b^l := by
  induction l with
  | zero => simp [bin]
  | succ l ih =>
    rw [bin,bin,ih,pow_succ]
    ring

lemma ord_cf (hw : Weights b w p) (g : Good p j β) (ih : Below p b w j) (hn : n<j)
    (i h : Idx k) (hle : b i ≤ b h) :
    b i * cf p b w (dec β i) n ≤ b h * cf p b w (dec β h) n ∧
    b i * (b h * cf p b w (dec β h) n) ≤ b h * (b i * cf p b w (dec β i) n) := by
  by_cases he : i=h
  · subst i; exact ⟨le_rfl,le_rfl⟩
  have hc : dec (dec β i) h = dec (dec β h) i := by
    funext a; unfold dec; ring
  have hp := (hw.bp i).le
  have hp' := (hw.bp h).le
  cases n with
  | zero =>
    simp only [qzero p b w _ hw.norm,mul_one]
    exact ⟨hle,le_of_eq (mul_comm _ _)⟩
  | succ n =>
    have hn0 := ih (n+1) hn _ (g.sub2 hn he)
    have hn1 := ih n (by omega) _ (g.sub2 (by omega) he)
    rw [c_step p b w (dec β i) h,c_step p b w (dec β h) i,← hc]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hle hn0.le]
    · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hn1.le)
        (mul_nonneg hp hp')]

lemma compare_cf (hw : Weights b w p) (g : Good p j β) (ih : Below p b w j)
    (hjk : j ≤ k) (hj : 2 ≤ j) (hp : (k:ℝ)-1 ≤ p) (hn : n < j) (l : ℕ) (hl : l < j) :
    Rval β * (∑ i, w i*coeff l (primitive p (b i))*(b i*cf p b w (dec β i) n)) ≤
    coeff l (den p b w) * ∑ i, β i*(b i*cf p b w (dec β i) n) := by
  let u := fun i => b i*cf p b w (dec β i) n
  have hc := compare g hw hjk hj hp hl u
    (fun i => mul_pos (hw.bp i) (ih n hn _ (g.sub1 hn i)))
    (fun i h hle => (ord_cf hw g ih hn i h hle).1)
    (fun i h hle => (ord_cf hw g ih hn i h hle).2)
  let a := bin p 1 l / (l+1:ℝ)
  have hlp : (l:ℝ) ≤ p := by
    have : (l:ℝ)+1 ≤ k := by exact_mod_cast show l+1 ≤ k by omega
    linarith
  have ha : 0 ≤ a := div_nonneg (bin_pos 1 one_pos l hlp).le (by positivity)
  have he (i : Idx k) : w i*coeff l (primitive p (b i)) = a*(w i*b i^l) := by
    rw [prim_coeff,bin_scale p (b i)]
    unfold a; ring
  rw [den_cf]
  simp only [he,mul_assoc,← mul_sum]
  simp only [mul_assoc] at hc
  unfold u at hc
  linarith only [mul_le_mul_of_nonneg_left hc ha]

lemma first_eq (hw : Weights b w p) (β : Vec k) :
    cf p b w β 1 = (∑ i, β i*b i) - ((k:ℝ)+1)*p/2 * mu b w := by
  have h := rec_eq p b w β hw.norm 0
  have h0 : coeff 0 (den p b w) = 1 := by
    rw [coeff_zero_eq_constantCoeff,den_zero _ _ _ hw.norm]
  have h1 : coeff 1 (den p b w) = p/2 * mu b w := by
    rw [den_cf,mu,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [prim_coeff,bin];ring
  simp only [firstTerm,zero_add,range_one,sum_singleton,h0,h1,Nat.cast_zero,
    Nat.sub_zero,qzero p b w _ hw.norm,mul_one,one_mul] at h
  linarith only [h]

lemma den_one (p : ℝ) (b w : Vec k) : coeff 1 (den p b w) = p/2*mu b w := by
  rw [den_cf,mu,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [prim_coeff,bin]; ring

lemma den_two (p : ℝ) (b w : Vec k) : coeff 2 (den p b w) = p*(p-1)/6*nu b w := by
  rw [den_cf,nu,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [prim_coeff,bin]; ring

end
end Entmax
