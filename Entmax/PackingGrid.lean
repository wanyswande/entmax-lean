import Entmax.Sufficient
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}

variable {n : ℕ}
abbrev Code (k n : ℕ) := Fin k → Fin n
def stepSize (k n : ℕ) : ℝ := 1/(((k:ℝ)+1)*n)
def cells (u : Code k n) (j : Fin k) : ℝ := stepSize k n * (u j).val
def gridMass (u : Code k n) : Vec k :=
  Fin.cons (α:=fun _ => ℝ) 0 (Fin.cons (α:=fun _ => ℝ)
    (1-stepSize k n-∑ j, cells u j) (cells u))
lemma step_pos (hn : 0 < n) (k : ℕ) : 0 < stepSize k n := by unfold stepSize; positivity
@[simp] lemma wt_zero (u : Code k n) : gridMass u 0 = 0 := rfl
lemma wt_sum (u : Code k n) : ∑ j, gridMass u j = 1-stepSize k n := by
  simp [gridMass,Fin.sum_univ_succ]

lemma wt_nn (hn : 0 < n) (u : Code k n) (j : Idx k) : 0 ≤ gridMass u j := by
  have hd := step_pos hn k
  refine Fin.cases (by simp) (fun j => ?_) j
  refine Fin.cases ?_ (fun j => ?_) j
  · change 0 ≤ 1-stepSize k n-∑ j, cells u j
    have h : ∑ j, cells u j ≤ ∑ _ : Fin k, stepSize k n * n := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (u i).isLt.le) hd.le
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he : stepSize k n * (((k:ℝ)+1)*n) = 1 := by
      unfold stepSize
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
  · change 0 ≤ stepSize k n * (u j).val
    positivity

lemma wt_dist_aux (hn : 0 < n) (u v : Code k n) (j : Fin k) (h : u j < v j) :
    1 ≤ ∑ a, (gridMass u ⊔ gridMass v) a := by
  have hle : stepSize k n ≤
      (gridMass u ⊔ gridMass v) j.succ.succ - gridMass u j.succ.succ := by
    have he : ((u j).val:ℝ)+1 ≤ (v j).val := by exact_mod_cast h
    refine le_trans ?_ (sub_le_sub_right (le_sup_right : gridMass v j.succ.succ ≤ gridMass u j.succ.succ ⊔ gridMass v j.succ.succ) _)
    change stepSize k n ≤ stepSize k n*(v j).val - stepSize k n*(u j).val
    linarith [mul_le_mul_of_nonneg_left he (step_pos hn k).le]
  have hs := single_le_sum (f:=fun a => (gridMass u ⊔ gridMass v) a - gridMass u a)
    (fun a _ => sub_nonneg.mpr (le_sup_left : gridMass u a ≤ gridMass u a ⊔ gridMass v a))
    (mem_univ j.succ.succ)
  rw [sum_sub_distrib,wt_sum] at hs
  linarith

lemma wt_dist (hn : 0 < n) {u v : Code k n} (h : u ≠ v) :
    1 ≤ ∑ a, (gridMass u ⊔ gridMass v) a := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rcases lt_or_gt_of_ne hj with h'|h'
  · exact wt_dist_aux hn u v j h'
  rw [sup_comm]
  exact wt_dist_aux hn v u j h'

end
end Entmax
