import Entmax.PackingGrid
import Entmax.PackingBound
open MeasureTheory Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000
variable {k : ℕ} {r : ℝ}


lemma packing (hr : 1 ≤ r) (h : HasLaw k r) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^k * (stepSize k n / rate k r)^r ≤ 1 := by
  obtain ⟨μ,hμ,hh⟩ := h
  have hp : 0 < r := by linarith
  let E := fun u : Code k n => wins 0 (fees r (gridMass u))
  have hm : ∀ u, NullMeasurableSet (E u) μ :=
    fun _ => (wins_closed _ _).measurableSet.nullMeasurableSet
  have hd : ∀ u v, u ≠ v → AEDisjoint μ (E u) (E v) := by
    intro u v huv
    apply measure_mono_null (fees_event hp (wt_zero u) (wt_zero v))
    rw [← measureReal_eq_zero_iff,hh]
    apply prob_dead hp _ _ (fees_zero hp (by simp))
    rw [fees_vol hp (gridMass u ⊔ gridMass v) (fun j => (wt_nn hn u j).trans le_sup_left)]
    exact wt_dist hn huv
  have hh' (u : Code k n) : (stepSize k n / rate k r)^r ≤ μ.real (E u) := by
    unfold E
    rw [hh]
    apply prob_lower hr _ _ (fees_zero hp (wt_zero u)) (step_pos hn k)
    rw [fees_vol hp _ (wt_nn hn u),wt_sum]
  have hsum := sum_le_sum (s:=univ) (fun u _ => hh' u)
  rw [← measureReal_biUnion_finset₀ (μ:=μ) (f:=E) (s:=univ)
    (fun u _ v _ huv => hd u v huv) (fun u _ => hm u),sum_const,card_univ,nsmul_eq_mul] at hsum
  have hu := hsum.trans (measureReal_mono (Set.subset_univ _))
  simpa [Code,Fintype.card_fun] using hu

theorem necessary (hr : 1 ≤ r) (h : HasLaw k r) : (k:ℝ) ≤ r := by
  by_contra! hk
  let c := ((k:ℝ)+1)*rate k r
  have hc : 0 < c := by unfold c rate; positivity
  have hkr := sub_pos.mpr hk
  obtain ⟨n,hn⟩ := exists_nat_gt ((c^r) ^ ((k:ℝ)-r)⁻¹)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hbig : c^r < (n:ℝ)^((k:ℝ)-r) := by
    have hb := Real.rpow_lt_rpow (by positivity) hn hkr
    rwa [Real.rpow_inv_rpow (by positivity) hkr.ne'] at hb
  have hb := packing hr h (show 0 < n by exact_mod_cast hn')
  have he : stepSize k n / rate k r = (c*n)⁻¹ := by
    unfold c stepSize
    have hm : 0 < rate k r := by unfold rate; positivity
    field_simp
  rw [he,Real.inv_rpow (by positivity),Real.mul_rpow hc.le hn'.le,← div_eq_mul_inv,
    div_le_one (by positivity)] at hb
  rw [Real.rpow_sub hn',Real.rpow_natCast,lt_div_iff₀ (by positivity)] at hbig
  exact hbig.not_ge hb

theorem law_iff (hr : 1 ≤ r) : HasLaw k r ↔ (k:ℝ) ≤ r :=
  ⟨necessary hr,sufficient hr⟩

end
end Entmax
