import Entmax.Induction
open PowerSeries
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {p : ℝ} {b w : Vec k}

lemma mean_bound (hw : Weights b w p) (hp : 0 ≤ p) :
    ((k:ℝ)+2) * mu b w ≤ ∑ i, b i := by
  have h : Antivary w b := by
    intro i j hi
    simpa using hw.order 0 (by simpa) hi.le
  have he := h.card_mul_sum_le_sum_mul_sum
  simpa only [cardIdx,Nat.cast_add,Nat.cast_ofNat,hw.norm,one_mul,mu] using he

lemma variance_bound (hw : Weights b w p) (hp : 1 ≤ p) :
    ((k:ℝ)+2) * nu b w ≤ mu b w * ∑ i, b i := by
  have h : Antivary (fun i => w i*b i) b := by
    intro i j hi
    simpa using hw.order 1 (by simpa) hi.le
  have he := h.card_mul_sum_le_sum_mul_sum
  simpa only [cardIdx,Nat.cast_add,Nat.cast_ofNat,mu,nu,mul_assoc,← sq] using he

lemma pair_bound (hw : Weights b w p) (hp : 1 ≤ p) :
    ((k:ℝ)+1) * mu b w * (∑ i, b i) ≤ (∑ i, b i)^2 - ∑ i, (b i)^2 := by
  let B := ∑ i, b i
  have h : Antivary w (fun i => b i * (B - b i)) := by
    intro i j hi
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hi
    have ht : b i + b j ≤ B := by
      have hs := sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ) (f:=b)
        (subset_univ _) (fun h _ _ => (hw.bp h).le)
      simpa [hne,B] using hs
    have hb : b i ≤ b j := by
      by_contra! ht'
      exact hi.not_ge (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ht)])
    simpa using hw.order 0 (by norm_num;linarith) hb
  have hc := h.card_mul_sum_le_sum_mul_sum
  simp only [cardIdx,Nat.cast_add,Nat.cast_ofNat,hw.norm,one_mul, mul_sub, ← mul_assoc,
    sum_sub_distrib,← sum_mul] at hc
  have hv := variance_bound hw hp
  unfold mu nu at *
  unfold B at hc
  simp only [sq,← mul_assoc] at *
  linarith only [hc,hv]

lemma two_coeff (hw : Weights b w p) (hk : k=2) :
    let B := ∑ i, b i
    2 * cf p b w (fun _ => p) 2 =
    p*(p*(B^2-(∑ i, (b i)^2)-3*B*mu b w +3*(mu b w)^2) +
       (p-1)*((∑ i,(b i)^2) - nu b w)) := by
  subst k
  let β : Vec 2 := fun _ => p
  have he (i : Idx 2) : cf p b w (dec β i) 1 = cf p b w β 1 - b i := by
    have h := c_step p b w β i 0
    rw [qzero _ _ _ _ hw.norm] at h
    linarith
  have H := rec_eq p b w β hw.norm 1
  have h0 : coeff 0 (den p b w) = 1 := by
    rw [coeff_zero_eq_constantCoeff,den_zero _ _ _ hw.norm]
  have ht : firstTerm p b w β 1 =
      p*((∑ i, b i)*cf p b w β 1 - (∑ i, (b i)^2)) + p/2*mu b w*(p*∑ i, b i) := by
    norm_num only [firstTerm,sum_range_succ, sum_range_zero, zero_add,h0,
      Nat.sub_zero,Nat.sub_self,he,qzero p b w _ hw.norm,den_one,one_mul,mul_one]
    change (∑ i, p * (b i * (cf p b w β 1 - b i))) + _ = _
    simp only [mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,sq,β]
  rw [ht] at H
  have hh := first_eq hw β
  change cf p b w β 1 = (∑ i, p*b i) - _ at hh
  rw [← mul_sum] at hh
  norm_num [sum_range_succ, qzero p b w _ hw.norm,den_one,den_two,hh] at H
  dsimp only
  unfold β at H
  linarith only [H]

theorem coefficient_positive {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp : (k:ℝ)-1 ≤ p) (b : Vec k) (hb : ∀ i, 0 < b i) :
    0 < coeff k ((∏ i, factor p (b i)) * ((den p b (weights p b))⁻¹)^(k+1)) := by
  have hw := weights_ok p hb
  have hm := mu_pos hw
  by_cases hk3 : 3 ≤ k
  · exact coefficient_positive_large hk3 hp hb
  change 0 < cf p b (weights p b) (fun _ => p) k
  by_cases hk1 : k=1
  · subst k
    have hu := mean_bound hw hp0.le
    rw [first_eq hw,← mul_sum]
    norm_num at *
    nlinarith [mul_pos hp0 hm]
  have hk2 : k=2 := by omega
  subst k
  have hp1 : 1 ≤ p := by norm_num at hp; linarith
  have H := two_coeff hw rfl
  have H1 := pair_bound hw hp1
  have H2 : nu b (weights p b) ≤ ∑ i, (b i)^2 := by
    apply sum_le_sum
    intro i hi
    have H3 : weights p b i ≤ 1 := by
      rw [← hw.norm]
      exact single_le_sum (fun i _ => (hw.wp i).le) hi
    exact mul_le_of_le_one_left (sq_nonneg _) H3
  norm_num at H1
  have H3 : 0 < (∑ i, b i)^2 - (∑ i,(b i)^2) -
      3*(∑ i, b i)*mu b (weights p b)+3*(mu b (weights p b))^2 := by nlinarith
  have H4 := mul_pos hp0 (add_pos_of_pos_of_nonneg (mul_pos hp0 H3)
    (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr H2)))
  dsimp only at H
  linarith only [H,H4]


end
end Entmax
