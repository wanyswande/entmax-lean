import Entmax.Ties
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}

variable {n : ℕ}

lemma exact_of_law (hr : 0 < r) (h : HasLaw k r) : ExactNoise (k+2) r := by
  obtain ⟨μ,hm,h⟩ := h
  have hb (x : Vec k) (i : Idx k) :
      μ.real (onlyWin i x) ≤ prob r i (1,x) ∧ prob r i (1,x) ≤ μ.real (wins i x) :=
    ⟨(measureReal_mono (only_subset i x)).trans_eq (h x i),(h x i).ge⟩
  refine ⟨μ,hm,fun u => ⟨-cut r (1,-u),?_,?_⟩⟩
  · simpa only [prob,residual,Pi.neg_apply,sub_neg_eq_add,add_comm] using normalized hr (-u)
  intro i
  rw [weak_cost,strict_cost]
  simpa only [prob,residual,Pi.neg_apply,sub_neg_eq_add,add_comm] using ties_equal hr μ hb (-u) i

lemma law_of_bounds (hr : 0 < r) (h : TieBounds (k+2) r) : HasLaw k r := by
  obtain ⟨μ,hm,h⟩ := h
  have hb (x : Vec k) (i : Idx k) :
      μ.real (onlyWin i x) ≤ prob r i (1,x) ∧ prob r i (1,x) ≤ μ.real (wins i x) := by
    obtain ⟨t,ht,he⟩ := h (-x)
    have hs : cut r (1,x) = -t := by
      apply cut_unique hr _ one_pos
      simpa only [volumeAt,Pi.neg_apply,sub_eq_add_neg,add_comm] using ht
    simpa only [strict_cost,weak_cost,neg_neg,prob,residual,hs,Pi.neg_apply,sub_eq_add_neg,add_comm]
      using he i
  exact ⟨μ,hm,fun x i => (ties_equal hr μ hb x i).2⟩

lemma singleton_noise (r : ℝ) : ExactNoise 1 r := by
  refine ⟨Measure.dirac 0,inferInstance,fun u => ⟨u 0 - 1,?_,?_⟩⟩
  · simp
  intro i
  have he : strictMax u i = Set.univ := Set.eq_univ_of_forall fun e j hj =>
    (hj (Subsingleton.elim j i)).elim
  have hw : weakMax u i = Set.univ := Set.eq_univ_of_forall fun e j => by
    rw [Subsingleton.elim j i]
  rw [he,hw,Subsingleton.elim i 0]
  simp

theorem existence (hn : 1 ≤ n) (hr : 1 ≤ r) (hd : n ≤ ⌊r⌋₊ + 2) : ExactNoise n r := by
  match n with
  | 0 => omega
  | 1 => exact singleton_noise r
  | k+2 =>
    have hk : k ≤ ⌊r⌋₊ := by omega
    exact exact_of_law (by linarith) (sufficient hr ((Nat.le_floor_iff (by linarith : 0 ≤ r)).mp hk))

theorem obstruction (hr : 1 ≤ r) (h : TieBounds n r) : n ≤ ⌊r⌋₊ + 2 := by
  match n with
  | 0 | 1 => omega
  | k+2 =>
    have hk : k ≤ ⌊r⌋₊ := Nat.le_floor (necessary hr (law_of_bounds (by linarith) h))
    omega

/-- Classification of normalized entmax with arbitrary joint additive noise. -/
theorem entmax_iff (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ExactNoise n r ↔ n ≤ ⌊r⌋₊ + 2 :=
  ⟨fun h => obstruction hr h.bounds, existence hn hr⟩

/-- Allowing arbitrary tie-breaking cannot enlarge the admissible range. -/
theorem entmax_ties_iff (hn : 1 ≤ n) (hr : 1 ≤ r) :
    TieBounds n r ↔ n ≤ ⌊r⌋₊ + 2 :=
  ⟨obstruction hr,fun hd => (existence hn hr hd).bounds⟩

end
end Entmax
