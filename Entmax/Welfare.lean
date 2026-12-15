import Entmax.Potential
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}


def wins {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {e | ∀ j, x i - e i ≤ x j - e j}

lemma wins_closed {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : IsClosed (wins i x) := by
  simp only [wins,Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)

variable {a : Idx k}
def event (a i : Idx k) (x : Vec k) : Set (Cube a) := Subtype.val ⁻¹' wins i x
lemma event_ms (a i : Idx k) (x : Vec k) : MeasurableSet (event a i x) :=
  measurable_subtype_coe (wins_closed i x).measurableSet

def best (x : Vec k) (e : Cube a) : ℝ := univ.inf' univ_nonempty (fun j => x j - e.val j)
lemma best_le (x : Vec k) (e : Cube a) (i : Idx k) : best x e ≤ x i - e.val i :=
  inf'_le _ (mem_univ i)
lemma best_eq (x : Vec k) (e : Cube a) {i : Idx k} (h : e ∈ event a i x) :
    best x e = x i - e.val i := le_antisymm (best_le x e i) (le_inf' _ _ (fun j _ => h j))
lemma best_int (P : ProbabilityMeasure (Cube a)) (x : Vec k) :
    Integrable (fun e : Cube a => best x e) (P : Measure (Cube a)) := by
  have hc : Continuous (fun e : Cube a => best x e) :=
    Continuous.finset_inf'_apply (f:=fun j (e : Cube a) => x j - e.val j)
      univ_nonempty (fun j _ => continuous_const.sub ((continuous_apply j).comp continuous_subtype_val))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def welfare (P : ProbabilityMeasure (Cube a)) (x : Vec k) : ℝ :=
  ∫ e : Cube a, best x e ∂(P : Measure (Cube a))

lemma welfare_bound (P : ProbabilityMeasure (Cube a)) (x : Vec k) (i : Idx k) (t : ℝ) :
    welfare P (bump x i t) - welfare P x ≤
      t * (P : Measure (Cube a)).real (event a i x) := by
  unfold welfare
  rw [← integral_sub (best_int P _) (best_int P _),mul_comm,← smul_eq_mul,
    ← integral_indicator_const t (event_ms a i x)]
  refine integral_mono ((best_int P _).sub (best_int P _))
    ((integrable_const t).indicator (event_ms a i x)) ?_
  intro e
  dsimp only
  by_cases h : e ∈ event a i x
  · rw [Set.indicator_of_mem h,best_eq x e h]
    have ht := best_le (bump x i t) e i
    simp only [bump,if_true] at ht
    linarith
  rw [Set.indicator_of_notMem h]
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' (univ_nonempty (α:=Idx k)) (fun j => x j - e.val j)
  change best x e = x j - e.val j at hj
  have hji : j ≠ i := by
    rintro rfl
    exact h fun u => hj.symm.trans_le (best_le x e u)
  have ht := best_le (bump x i t) e j
  simp only [bump,if_neg hji,add_zero] at ht
  linarith

lemma anchor_eq (hr : 0 < r) (P : ProbabilityMeasure (Cube a))
    (h : ∀ y : Gap a, (P : Measure (Cube a)) (rect y) =
      ENNReal.ofReal (prob r a (1,y.val))) (x : Vec k) :
    (P : Measure (Cube a)).real (event a a x) = prob r a (1,x) := by
  let y : Gap a := ⟨fun j => x j - x a,sub_self _⟩
  have he : event a a x = rect y := by
    ext e
    change (∀ j, x a - e.val a ≤ x j - e.val j) ↔ (∀ j, e.val j ≤ x j - x a)
    rw [cube_zero e.property]
    exact forall_congr' fun j => by constructor <;> intro h' <;> linarith
  have hs : cut r (1,y.val) = cut r (1,x) - x a := by
    apply cut_unique hr _ one_pos
    refine Eq.trans ?_ (cut_spec hr (1,x) one_pos)
    unfold volumeAt
    refine sum_congr rfl fun j _ => ?_
    simp only [y,show cut r (1,x) - x a - (x j - x a) = cut r (1,x) - x j by ring]
  rw [he,measureReal_def,h,ENNReal.toReal_ofReal (by unfold prob; positivity)]
  simp [prob,residual,hs,y.property]

end
end Entmax
