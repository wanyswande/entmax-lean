import Entmax.Necessary
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}

variable {n : ℕ}

def onlyWin (i : Fin n) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {e | ∀ j, j ≠ i → x i - e i < x j - e j}
lemma only_subset (i : Fin n) (x : Fin n → ℝ) : onlyWin i x ⊆ wins i x := by
  intro e h j
  by_cases hj : j=i
  · subst j;exact le_rfl
  exact (h j hj).le

lemma break_tie (x : Vec k) (i : Idx k) {t : ℝ} (ht : 0 < t) :
    wins i (bump x i t) ⊆ onlyWin i x := by
  intro e h j hj
  have hi := h j
  simp only [bump,if_true,if_neg hj,add_zero] at hi
  linarith

lemma ties_equal (hr : 0 < r) (μ : Measure (Vec k)) [IsProbabilityMeasure μ]
    (h : ∀ x : Vec k, ∀ i, μ.real (onlyWin i x) ≤ prob r i (1,x) ∧
      prob r i (1,x) ≤ μ.real (wins i x)) (x : Vec k) (i : Idx k) :
    μ.real (onlyWin i x) = prob r i (1,x) ∧ μ.real (wins i x) = prob r i (1,x) := by
  have hc := (pc hr i x).continuousAt (x:=0)
  refine ⟨le_antisymm (h x i).1 ?_,le_antisymm ?_ (h x i).2⟩
  · have hz : prob r i (1,bump x i 0) ≤ μ.real (onlyWin i x) := by
      apply le_of_tendsto (hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h _ i).2.trans (measureReal_mono (break_tie x i ht))
    simpa using hz
  have hz : μ.real (wins i x) ≤ prob r i (1,bump x i 0) := by
    apply ge_of_tendsto (hc.continuousWithinAt (s:=Set.Iio (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hb := break_tie (bump x i t) i (sub_pos.mpr (show t < 0 from ht))
    rw [bump_pair,bump_zero] at hb
    exact (measureReal_mono hb).trans (h _ i).1
  simpa using hz

def strictMax (u : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {e | ∀ j, j ≠ i → u j + e j < u i + e i}
def weakMax (u : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {e | ∀ j, u j + e j ≤ u i + e i}

lemma strict_cost (u : Fin n → ℝ) (i : Fin n) : strictMax u i = onlyWin i (-u) := by
  ext e
  simp only [strictMax,onlyWin,Set.mem_ofPred_eq,Pi.neg_apply]
  exact forall_congr' fun j => forall_congr' fun _ => by constructor <;> intro h <;> linarith
lemma weak_cost (u : Fin n → ℝ) (i : Fin n) : weakMax u i = wins i (-u) := by
  ext e
  simp only [weakMax,wins,Set.mem_ofPred_eq,Pi.neg_apply]
  exact forall_congr' fun j => by constructor <;> intro h <;> linarith

/-- The same law matches both unique and weak maxima, for every input. -/
def ExactNoise (n : ℕ) (r : ℝ) : Prop :=
  ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧
    ∀ u : Fin n → ℝ, ∃ τ : ℝ, (∑ i, (max (u i - τ) 0)^r) = 1 ∧
      ∀ i, μ.real (strictMax u i) = (max (u i - τ) 0)^r ∧
           μ.real (weakMax u i) = (max (u i - τ) 0)^r

/-- Necessary bounds under any tie-breaking rule, including randomized ties. -/
def TieBounds (n : ℕ) (r : ℝ) : Prop :=
  ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧
    ∀ u : Fin n → ℝ, ∃ τ : ℝ, (∑ i, (max (u i - τ) 0)^r) = 1 ∧
      ∀ i, μ.real (strictMax u i) ≤ (max (u i - τ) 0)^r ∧
           (max (u i - τ) 0)^r ≤ μ.real (weakMax u i)

lemma ExactNoise.bounds (h : ExactNoise n r) : TieBounds n r := by
  obtain ⟨μ,hm,h⟩ := h
  refine ⟨μ,hm,fun u => ?_⟩
  obtain ⟨t,ht,he⟩ := h u
  exact ⟨t,ht,fun i => ⟨(he i).1.le,(he i).2.ge⟩⟩

end
end Entmax
