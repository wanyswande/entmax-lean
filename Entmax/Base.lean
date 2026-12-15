import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Rify
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

abbrev Idx (k : ℕ) := Fin (k+2)
abbrev Vec (k : ℕ) := Idx k → ℝ

@[simp] lemma cardIdx (k : ℕ) : Fintype.card (Idx k) = k+2 := Fintype.card_fin _

structure Good {k : ℕ} (p : ℝ) (j : ℕ) (β : Vec k) : Prop where
  upper : ∀ i, β i ≤ p
  lower : ∀ i, p - β i ≤ (k:ℝ) - j
  total : ∑ i, (p - β i) ≤ 2 * ((k:ℝ) - j)

variable {k j m : ℕ} {p : ℝ} {β : Vec k}

def dec (β : Vec k) (i : Idx k) : Vec k :=
  fun h => β h - if i = h then 1 else 0

lemma Good.mono (g : Good p j β) (hm : m ≤ j) : Good p m β := by
  have hh : (m:ℝ) ≤ j := by exact_mod_cast hm
  exact ⟨g.upper,fun i => by linarith [g.lower i],by linarith [g.total]⟩

lemma Good.sub1 (g : Good p j β) (hm : m < j) (i : Idx k) : Good p m (dec β i) := by
  have hh : (m:ℝ) + 1 ≤ j := by exact_mod_cast hm
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold dec
    split <;> linarith [g.upper a]
  · intro a
    unfold dec
    split <;> linarith [g.lower a]
  · unfold dec
    have h := g.total
    simp only [sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at *
    linarith

lemma Good.sub2 (g : Good p j β) (hm : m < j) {i h : Idx k} (hne : i ≠ h) :
    Good p m (dec (dec β i) h) := by
  have hh : (m:ℝ) + 1 ≤ j := by exact_mod_cast hm
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold dec
    split_ifs <;> linarith [g.upper a]
  · intro a
    unfold dec
    by_cases he : h = a
    · subst a
      simp [hne]
      linarith [g.lower h]
    · simp only [if_neg he]
      split <;> linarith [g.lower a]
  · have H := g.total
    simp only [dec,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at *
    linarith

def Rval (β : Vec k) := (∑ i, Real.sqrt (β i))^2 / ((k:ℝ)+2)
def rho (p : ℝ) (β : Vec k) := Rval β / (p+1)

lemma Good.top (g : Good p k β) : β = fun _ => p := by
  funext i
  linarith [g.lower i,g.upper i]

lemma Rval_const (hp : 0 ≤ p) : Rval (k:=k) (fun _ => p) = ((k:ℝ)+2)*p := by
  have ha : (k:ℝ)+2 ≠ 0 := by positivity
  simp only [Rval,sum_const,card_univ,cardIdx,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [mul_pow,Real.sq_sqrt hp]
  field_simp

end
end Entmax
