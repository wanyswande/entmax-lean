import Entmax.Order
open PowerSeries
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k n : ℕ} {p : ℝ} {b w β : Vec k}

def rest (p : ℝ) (b w β : Vec k) (n : ℕ) :=
  ∑ m ∈ range (n+1), (rho p β * (m+2) - ((k:ℝ)*(m+1)+(n+1))) *
    coeff (m+1) (den p b w)*cf p b w β (n-m)

lemma recurrence (hw : Weights b w p) (g : Good p (n+1) β) (ih : Below p b w (n+1))
    (hjk : n+1 ≤ k) (hj : 2 ≤ n+1) (hp : (k:ℝ)-1 ≤ p) (hr : 0 < rho p β) :
    rest p b w β n < (n+1:ℝ)*cf p b w β (n+1) := by
  have hc : Rval β * lowerTerm p b w β n ≤ firstTerm p b w β n := by
    rw [lowerTerm, firstTerm,mul_sum]
    exact sum_le_sum fun i hi =>
      compare_cf hw g ih hjk hj hp (Nat.lt_succ_of_le (Nat.sub_le n i)) _ (mem_range.mp hi)
  have hz : 0 < ∑ i, w i*(b i*cf p b w (dec β i) n) :=
    sum_pos (fun i _ => mul_pos (hw.wp i) (mul_pos (hw.bp i)
      (ih n (by omega) _ (g.sub1 (by omega) i)))) univ_nonempty
  have hpos : 0 < p+1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hj.trans hjk
    linarith
  rw [show Rval β = rho p β * (p+1) from (div_mul_cancel₀ _ hpos.ne').symm,
    mul_assoc, rec_lower,mul_add,← rec_eq p b w β hw.norm] at hc
  unfold rest
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  simp only [mul_assoc] at hc
  linarith only [hc, mul_pos hr hz]

lemma rest_large (hw : Weights b w p) (g : Good p (n+1) β) (ih : Below p b w (n+1))
    (hjk : n+1 ≤ k) (hj : 3 ≤ n+1) (hp : (k:ℝ)-1 ≤ p) :
    0 ≤ rest p b w β n := by
  have ht := rho_lower (n+1) g (by omega) hjk (by omega) hp
  rw [if_neg (by omega),sub_zero,Nat.cast_succ] at ht
  refine sum_nonneg fun i hi => ?_
  have hm := mem_range.mp hi
  have hr : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hm
  have hk : (n:ℝ)+1 ≤ k := by exact_mod_cast hjk
  have hz := h_nn hw (i+1) (by push_cast; linarith)
  refine mul_nonneg (mul_nonneg ?_ hz) (ih _ (by omega) _ (g.mono (by omega))).le
  rcases le_total (rho p β) (k:ℝ) with h|h
  · nlinarith only [ht,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]
  · nlinarith only [hk,mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ i+2)]

lemma rest_two (hk : 3 ≤ k) (hp : (k:ℝ)-1 ≤ p) (hb : ∀ i, 0 < b i)
    (g : Good p 2 β) (ih : Below p b (weights p b) 2) :
    0 ≤ rest p b (weights p b) β 1 := by
  have ht := rho_lower 2 g (le_refl _) (by omega) hk hp
  norm_num at ht
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hw := weights_ok p hb
  have c1 := ih 1 (by omega) _ (g.mono (by omega))
  have ha := mul_le_mul_of_nonneg_right
    (show (1:ℝ)/6 ≤ rho p β*2 - ((k:ℝ)*1 + 2) by linarith)
    (mul_nonneg (h_nn hw 1 (by push_cast;linarith)) c1.le)
  have hd := mul_le_mul_of_nonneg_right
    (show -(1:ℝ)/4 ≤ rho p β*3 - ((k:ℝ)*2 + 2) by linarith)
    (h_nn hw 2 (by push_cast;linarith))
  have he := second_bound hk hp hb g
  rw [← first_eq hw β] at he
  have hf := mul_le_mul_of_nonneg_left he (show 0 ≤ p by linarith)
  rw [den_one] at ha
  rw [den_two] at hd
  unfold rest
  norm_num [sum_range_succ,qzero p b (weights p b) _ hw.norm,den_one,den_two]
  linarith only [ha,hd,hf]

theorem layers_positive (hk : 3 ≤ k) (hp : (k:ℝ)-1 ≤ p) (hb : ∀ i, 0 < b i)
    (j : ℕ) (hjk : j ≤ k) (β : Vec k) (g : Good p j β) :
    0 < cf p b (weights p b) β j := by
  have hw := weights_ok p hb
  induction j using Nat.strong_induction_on generalizing β with
  | h j ih =>
    have hlow : Below p b (weights p b) j :=
      fun m hm γ g' => ih m hm ((Nat.le_of_lt hm).trans hjk) γ g'
    cases j with
    | zero =>
      rw [qzero p b _ β hw.norm]
      exact one_pos
    | succ n =>
      by_cases hn : n=0
      · subst n
        rw [first_eq hw]
        exact sub_pos.mpr (first_pos hk hp hb g)
      have h2 : 2 ≤ n+1 := by omega
      have hr : 0 < rho p β := by
        have hh := rho_lower (n+1) g h2 hjk hk hp
        have ha : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast h2
        apply pos_of_mul_pos_left _ (show 0 ≤ ((n+1:ℕ):ℝ)+1 by positivity)
        apply lt_of_lt_of_le _ hh
        split <;> nlinarith [Nat.cast_nonneg (α:=ℝ) k]
      have hh := recurrence hw g hlow hjk h2 hp hr
      have hz : 0 ≤ rest p b (weights p b) β n := by
        by_cases ht : n=1
        · subst n; exact rest_two hk hp hb g hlow
        exact rest_large hw g hlow hjk (by omega) hp
      exact pos_of_mul_pos_right (lt_of_le_of_lt hz hh) (by positivity)

theorem coefficient_positive_large (hk : 3 ≤ k) (hp : (k:ℝ)-1 ≤ p)
    (hb : ∀ i, 0 < b i) :
    0 < coeff k ((∏ i, factor p (b i)) * ((den p b (weights p b))⁻¹)^(k+1)) := by
  exact layers_positive hk hp hb k le_rfl (fun _ => p)
    ⟨fun _ => le_rfl, fun _ => by simp, by simp⟩

end
end Entmax
