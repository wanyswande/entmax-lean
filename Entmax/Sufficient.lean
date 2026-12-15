import Entmax.Simultaneous
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}


lemma binary_rect (hr : 0 < r) :
    RectOK (0 : Idx 0) (fun y => prob r 0 (1,y)) [1] := by
  refine ⟨by simp,?_,by simp,?_,fun _ hx _ hj => lower_zero hr hx hj,cdf_sat hr 0,cdf_upper hr 0⟩
  · intro j hj
    fin_cases j <;> simp_all
  intro a b _ hab
  let x : Vec 0 := Function.update 0 1 (a 1)
  let y : Vec 0 := Function.update 0 1 (b 1)
  have hxy : x ≤ y := by
    intro j
    by_cases h : j=1
    · simpa [x,y,h] using hab 1
    simp [x,y,h]
  have hc : cut r (1,x) ≤ cut r (1,y) := by
    by_contra! he
    have hle : volumeAt r y (cut r (1,y)) ≤ volumeAt r x (cut r (1,y)) :=
      sum_le_sum fun j _ => Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max (sub_le_sub_left (hxy j) _) le_rfl) hr.le
    have eq := le_antisymm ((volume_mono hr x he.le).trans_eq (cut_spec hr (1,x) one_pos))
      ((cut_spec hr (1,y) one_pos).symm.trans_le hle)
    exact he.ne' (cut_unique hr (1,x) one_pos eq)
  change 0 ≤ prob r 0 (1,y) - prob r 0 (1,x)
  have h0 : x 0 = y 0 := by simp [x,y]
  unfold prob residual
  simp only [h0]
  exact sub_nonneg.mpr (Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_right hc _) le_rfl) hr.le)

def HasLaw (k : ℕ) (r : ℝ) : Prop :=
  ∃ μ : Measure (Vec k), IsProbabilityMeasure μ ∧
    ∀ x : Vec k, ∀ i, μ.real (wins i x) = prob r i (1,x)

theorem sufficient (hr : 1 ≤ r) (hk : (k:ℝ) ≤ r) : HasLaw k r := by
  have hp : 0 < r := by linarith
  have hg : ∃ P : ProbabilityMeasure (Cube (0 : Idx k)), ∀ y : Gap 0,
      (P : Measure (Cube (0 : Idx k))) (rect y) = ENNReal.ofReal (prob r 0 (1,y.val)) := by
    cases k with
    | zero =>
      obtain ⟨P,h⟩ := compact_prob (binary_rect hp)
      exact ⟨P, cdf_closed hp P h⟩
    | succ k => exact has_gap_law (by omega) hk 0
  obtain ⟨P,h⟩ := hg
  let μ := (P : Measure (Cube (0 : Idx k)))
  refine ⟨μ.map Subtype.val,Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable,?_⟩
  intro x i
  rw [measureReal_def,Measure.map_apply measurable_subtype_coe (wins_closed i x).measurableSet]
  exact simultaneous hp P (anchor_eq hp P h) x i

end
end Entmax
