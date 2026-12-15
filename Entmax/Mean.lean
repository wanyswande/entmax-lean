import Entmax.Scalar
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {p : ℝ} {b w β : Vec k}

structure Weights (b w : Vec k) (p : ℝ) : Prop where
  bp : ∀ i, 0 < b i
  wp : ∀ i, 0 < w i
  norm : ∑ i, w i = 1
  tilt : ∀ i h, b i ≤ b h → w h * (b h)^p ≤ w i * (b i)^p

lemma Weights.order (g : Weights b w p) (l : ℕ) (hl : (l:ℝ) ≤ p) {i h : Idx k}
    (he : b i ≤ b h) : w h*b h^l ≤ w i*b i^l := by
  have hm := g.tilt i h he
  have hn := Real.rpow_le_rpow_of_nonpos (g.bp i) he (sub_nonpos.mpr hl)
  have hp := g.bp i
  have hw := g.wp i
  have ht := mul_le_mul hm hn (Real.rpow_nonneg (g.bp h).le _) (by positivity)
  simpa only [mul_assoc,← Real.rpow_add (g.bp _), add_sub_cancel,Real.rpow_natCast] using ht

lemma cs_compare (β u v : Vec k) (hβ : ∀ i, 0 ≤ β i) (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 ≤ v i) (hc : Monovary (fun i => v i*u i) (fun i => (u i)⁻¹)) :
    Rval β * (∑ i, v i*u i) ≤ (∑ i, v i)*(∑ i, β i*u i) := by
  have h := hc.sum_mul_sum_le_card_mul_sum
  simp only [mul_assoc,mul_inv_cancel₀ (hu _).ne',mul_one,cardIdx,Nat.cast_add,
    Nat.cast_ofNat] at h
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (β i*u i))
    (fun i => Real.sqrt (u i)⁻¹)
  have hh : ∀ i, 0 ≤ β i*u i := fun i => mul_nonneg (hβ i) (hu i).le
  simp only [Real.sq_sqrt (hh _), Real.sq_sqrt (inv_nonneg.mpr (hu _).le),
    ← Real.sqrt_mul (hh _),mul_assoc,mul_inv_cancel₀ (hu _).ne',mul_one] at hs
  have H := mul_le_mul_of_nonneg_right hs (sum_nonneg (s:=univ)
    (fun i _ => mul_nonneg (hv i) (hu i).le))
  have G := mul_le_mul_of_nonneg_right h (sum_nonneg (s:=univ) (fun i _ => hh i))
  unfold Rval
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [H,G]

lemma compare {j l : ℕ} (g : Good p j β) (hw : Weights b w p)
    (hk : j ≤ k) (hj : 2 ≤ j) (hp : (k:ℝ)-1 ≤ p)
    (hl : l < j) (u : Vec k) (hu : ∀ i, 0 < u i)
    (h1 : ∀ i h, b i ≤ b h → u i ≤ u h)
    (h2 : ∀ i h, b i ≤ b h → b i*u h ≤ b h*u i) :
    Rval β * (∑ i, w i*b i^l*u i) ≤ (∑ i, w i*b i^l)*(∑ i, β i*u i) := by
  have hlk : (l:ℝ) + 1 ≤ k := by exact_mod_cast show l+1 ≤ k by omega
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ho : ∀ i h, u i < u h → b i ≤ b h := by
    intro i h ih
    exact le_of_not_gt fun hh => ih.not_ge (h1 h i hh.le)
  by_cases he : j=k
  · subst j
    rw [g.top,Rval_const (by linarith)]
    have hh : Antivary (fun i => w i*b i^l) u :=
      fun {i h} ih => hw.order l (by linarith) (ho i h ih)
    have hc := hh.card_mul_sum_le_sum_mul_sum
    simp only [cardIdx,Nat.cast_add,Nat.cast_ofNat] at hc
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ p by linarith)]
  have hlt : (l:ℝ) + 2 ≤ k := by exact_mod_cast show l+2 ≤ k by omega
  apply cs_compare β u (fun i => w i*b i^l) (fun i => by linarith [g.lower i]) hu
    (fun i => mul_nonneg (hw.wp i).le (pow_nonneg (hw.bp i).le _))
  intro i h hih
  have hi : u h < u i := (inv_lt_inv₀ (hu i) (hu h)).mp hih
  have hb := ho h i hi
  have hh := hw.order (l+1) (by push_cast; linarith) hb
  rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at hh
  apply le_of_mul_le_mul_left _ (hw.bp h)
  have hs := mul_le_mul_of_nonneg_left (h2 h i hb)
    (mul_nonneg (hw.wp i).le (pow_nonneg (hw.bp i).le l))
  linarith only [hs,mul_le_mul_of_nonneg_right hh (hu h).le]

end
end Entmax
