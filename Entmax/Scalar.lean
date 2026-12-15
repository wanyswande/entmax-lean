import Entmax.Base
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {p : ℝ} {β : Vec k}

lemma Rbound (j : ℕ) (g : Good p j β) (hj : 2 ≤ j) (hk : j ≤ k)
    (hp : (k:ℝ)-1 ≤ p) :
    let d := (k:ℝ) - j
    ((k:ℝ)+2)*p - 2*d - (2*k / ((k:ℝ)+2))*(Real.sqrt p-Real.sqrt (p-d))^2 ≤ Rval β := by
  let d := (k:ℝ)-j
  let a := Real.sqrt p
  let b := Real.sqrt (p-d)
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (j:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < b := Real.sqrt_pos.2 (by unfold d; linarith)
  have ha2 : a^2 = p := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = p-d := Real.sq_sqrt (by unfold d; linarith)
  have h : ∀ i, (a-Real.sqrt (β i))*(a+b) ≤ p-β i := by
    intro i
    have hi : p-d ≤ β i := by unfold d; linarith [g.lower i]
    have hi' : 0 ≤ β i := by unfold d at hi; linarith
    have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (g.upper i)) : 0 ≤ a - Real.sqrt (β i))
    change (a - Real.sqrt (β i))*b ≤ _ at hmul
    nlinarith only [hmul,ha2,Real.sq_sqrt hi']
  have hsum := (sum_le_sum (s:=univ) (fun i _ => h i)).trans g.total
  rw [← sum_mul,sum_sub_distrib] at hsum
  simp only [sum_const,card_univ,cardIdx,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at hsum
  have hlow : (k:ℝ)*a + 2*b ≤ ∑ i, Real.sqrt (β i) := by
    apply le_of_mul_le_mul_right _ (add_pos ha hb)
    change _ ≤ 2*d at hsum
    nlinarith only [hsum,ha2,hb2]
  have hs := pow_le_pow_left₀ (by positivity) hlow 2
  dsimp only
  change ((k:ℝ)+2)*p - 2*d - (2*k / ((k:ℝ)+2))*(a-b)^2 ≤ _
  rw [Rval,le_div_iff₀ (by positivity)]
  apply le_trans _ hs
  have hn : (k:ℝ)+2 ≠ 0 := by positivity
  field_simp
  linear_combination -((k:ℝ)+2)*k * ha2 - 2*((k:ℝ)+2)*hb2

lemma spread_eq (K J P : ℝ) (hP : K-1 ≤ P) (hJ : 2 ≤ J) (hK : J ≤ K) :
    let d := K-J
    let A := Real.sqrt P
    let B := Real.sqrt (P-d)
    (A-B)^2*(A+B)^2 = d^2 ∧ 4*(J-1)+d ≤ (A+B)^2 := by
  dsimp only
  have h1 := Real.sq_sqrt (show 0 ≤ P by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ P-(K-J) by linarith)
  constructor
  · rw [← mul_pow,show (Real.sqrt P-Real.sqrt (P-(K-J)))*
        (Real.sqrt P+Real.sqrt (P-(K-J))) = K-J by nlinarith only [h1,h2]]
  · have h3 := Real.sqrt_le_sqrt (show P-(K-J) ≤ P by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (P-(K-J)))]

lemma budget3 {J d X : ℝ} (hj : 3 ≤ J) (hd : 0 ≤ d) (hx : 0 ≤ X)
    (he : X*(4*(J-1)+d) ≤ d^2) :
    2*X*(J+1) ≤ (J-2)*(J+1) + d*(d-1) := by
  have ht : 2*(J+1)+d > 0 := by linarith
  have hb : X*(2*(J+1)+d) ≤ d^2 := by nlinarith
  apply le_of_mul_le_mul_right _ ht
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(J+1) by linarith)
  by_cases h : d ≤ J+1
  · have hh : 0 ≤ ((J-2)*(J+1) - d)*(2*(J+1)+d) :=
      mul_nonneg (by nlinarith) ht.le
    linarith only [hh,hm,show 0 ≤ d^3 by positivity]
  · have hh : d*(2*(J+1)+d) ≤ d*d^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd
    have hl : 0 ≤ (J-2)*(J+1)*(2*(J+1)+d) := by
      have : 0 ≤ J - 2 := by linarith
      positivity
    linarith only [hh,hm,hl]

lemma budget2 (k : ℕ) (hk : 3 ≤ k) {X : ℝ} (hx : 0 ≤ X)
    (he : X*(4*(2-1)+((k:ℝ)-2)) ≤ ((k:ℝ)-2)^2) :
    (2*k/((k:ℝ)+2))*X*3 ≤ ((k:ℝ)-2)*(k-2-1)+k/4 := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (k:ℝ)+2 := by positivity
  by_cases h : k ≤ 4
  · interval_cases k <;> norm_num at * <;> linarith
  have h5 : (5:ℝ) ≤ k := by exact_mod_cast show 5 ≤ k by omega
  have ht : 2*k/((k:ℝ)+2)*X ≤ (2/9)*((k:ℝ)-2)^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    have hm := mul_le_mul_of_nonneg_right (show 9*(k:ℝ) ≤ ((k:ℝ)+2)^2 by nlinarith) hx
    have hu := mul_le_mul_of_nonneg_right he ha.le
    linarith only [hm,hu]
  nlinarith only [ht,h5]

lemma rho_lower (j : ℕ) (g : Good p j β) (hj : 2 ≤ j) (hk : j ≤ k)
    (hk3 : 3 ≤ k) (hp : (k:ℝ)-1 ≤ p) :
    (j:ℝ)*(k+1) - (if j=2 then (1:ℝ)/4 else 0) ≤ rho p β * (j+1) := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (j:ℝ) ≤ k := by exact_mod_cast hk
  have hh := Rbound j g hj hk hp
  dsimp only at hh
  let X := (Real.sqrt p - Real.sqrt (p - ((k:ℝ)-j)))^2
  have hx : 0 ≤ X := sq_nonneg _
  have he : X*(4*((j:ℝ)-1)+((k:ℝ)-j)) ≤ ((k:ℝ)-j)^2 := by
    obtain ⟨e,b⟩ := spread_eq k j p hp hj' hk'
    exact (mul_le_mul_of_nonneg_left b hx).trans_eq e
  unfold rho
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < p+1)]
  have H := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ j+1 by positivity)
  have T : 0 ≤ (p-((k:ℝ)-1))*(k+j+2) := by
    exact mul_nonneg (by linarith) (by positivity)
  by_cases h : j=2
  · subst j
    have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk3
    simp only [if_true,Nat.cast_ofNat] at *
    have hb := budget2 k hk3 hx he
    unfold X at hb
    linarith only [H,T,hb,hp]
  rw [if_neg h]
  have hj3 : (3:ℝ) ≤ j := by exact_mod_cast show 3 ≤ j by omega
  have hb := budget3 hj3 (sub_nonneg.mpr hk') hx he
  have haux := mul_le_mul_of_nonneg_right
    (show 2*k/((k:ℝ)+2) ≤ 2 by rw [div_le_iff₀ (by positivity)]; linarith)
    (show 0 ≤ X*((j:ℝ)+1) by positivity)
  unfold X at hb haux
  linarith only [H,T,hb,haux]

end
end Entmax
