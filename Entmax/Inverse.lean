import Entmax.Small
open PowerSeries
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

def axis (H : PS) : PS := H+E H

lemma inv_step (P H : PS) (h : constantCoeff H = 1) (n : ℕ) :
    (n+1:ℝ)*coeff (n+1) (P*(H⁻¹)^(n+2)) =
    coeff n (derivative ℝ (P*(axis H)⁻¹) * (H⁻¹)^(n+1)) := by
  let A := axis H
  let G := P*A⁻¹
  have hu : H⁻¹*H = 1 := PowerSeries.inv_mul_cancel H (by rw [h];norm_num)
  have ha : G*A = P := by
    have hc : constantCoeff A = 1 := by simp [A,axis,E,h]
    unfold G
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hc];norm_num),mul_one]
  have hG : G*(H⁻¹)^(n+1) = G*H*(H⁻¹)^(n+2) := by
    rw [show n+2=n+1+1 by rfl,pow_succ (H⁻¹) (n+1)]
    linear_combination -G*(H⁻¹)^(n+1)*hu
  have he : P*(H⁻¹)^(n+2) = G*(H⁻¹)^(n+1) +
      X*(G*(H⁻¹)^(n+2)*derivative ℝ H) := by
    calc
      _ = (G*A)*(H⁻¹)^(n+2) := by rw [ha]
      _ = _ := by rw [hG]; unfold A axis E;ring
  have hd : derivative ℝ (G*(H⁻¹)^(n+1)) =
      derivative ℝ G * (H⁻¹)^(n+1) - C ((n:ℝ)+1)*(G*(H⁻¹)^(n+2)*derivative ℝ H) := by
    rw [Derivation.leibniz,derivative_pow,derivative_inv']
    simp only [smul_eq_mul,Nat.cast_succ,map_add,map_natCast,map_one,Nat.add_sub_cancel]
    ring
  have heq := congrArg (coeff n) hd
  rw [coeff_derivative,map_sub,coeff_C_mul] at heq
  rw [he,map_add,x_shift]
  change _ = coeff n (derivative ℝ G * (H⁻¹)^(n+1))
  linarith only [heq]

def massD (A F : PS) := derivative ℝ F * A⁻¹

theorem inversion (H : PS) (h : constantCoeff H=1) (n : ℕ) (P : PS) :
    constantCoeff ((massD (axis H))^[n] (P*(axis H)⁻¹)) =
    (n.factorial:ℝ)*coeff n (P*(H⁻¹)^(n+1)) := by
  induction n generalizing P with
  | zero =>
    have ha : constantCoeff (axis H) = 1 := by simp [axis,E,h]
    simp [coeff_zero_eq_constantCoeff,ha,h]
  | succ n ih =>
    rw [Function.iterate_succ_apply,massD,ih, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
       mul_comm ((n:ℝ)+1),mul_assoc,inv_step P H h n]

theorem formal_positive {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp : (k:ℝ)-1 ≤ p) (b : Vec k) (hb : ∀ i, 0 < b i) :
    let A := axis (den p b (weights p b))
    0 < constantCoeff ((massD A)^[k] ((∏ i, factor p (b i)) * A⁻¹)) := by
  dsimp only
  rw [inversion _ (den_zero p b _ (weights_ok p hb).norm)]
  exact mul_pos (by positivity) (coefficient_positive hk p hp0 hp b hb)

end
end Entmax
