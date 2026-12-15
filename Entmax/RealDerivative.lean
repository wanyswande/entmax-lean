import Entmax.Jet
open PowerSeries ContDiff Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ}

lemma jet_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Smooth (f i)) :
    Smooth (∑ i ∈ s, f i) ∧ jet (∑ i ∈ s, f i) = ∑ i ∈ s, jet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨contDiffAt_const,(jet_const 0).trans (map_zero _)⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,jet_add (hf i) ih.1,ih.2]
    exact ⟨(hf i).add ih.1,rfl⟩

lemma jet_prod {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Smooth (f i)) :
    Smooth (∏ i ∈ s, f i) ∧ jet (∏ i ∈ s, f i) = ∏ i ∈ s, jet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨contDiffAt_const,(jet_const 1).trans (map_one _)⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,jet_mul (hf i) ih.1,ih.2]
    exact ⟨(hf i).mul ih.1,rfl⟩

def normSlope (p : ℝ) (b : Vec k) : ℝ → ℝ :=
  ∑ i, (fun _ => weights p b i) * line p (b i)

def normProduct (p : ℝ) (b : Vec k) : ℝ → ℝ := ∏ i, line p (b i)

lemma slope_jet (p : ℝ) (b : Vec k) :
    Smooth (normSlope p b) ∧ jet (normSlope p b) = axis (den p b (weights p b)) := by
  have h := jet_sum univ (fun i => (fun _ => weights p b i) * line p (b i))
    (fun i => contDiffAt_const.mul (smooth_line _ _))
  refine ⟨h.1, h.2.trans ?_⟩
  ext n
  rw [axis,map_add,e_coeff,den_cf,mul_sum,← sum_add_distrib,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [jet_mul contDiffAt_const (smooth_line _ _),jet_line,jet_const,coeff_C_mul,
      factor,coeff_mk,prim_coeff]
  field_simp
  ring

lemma product_jet (p : ℝ) (b : Vec k) :
    Smooth (normProduct p b) ∧ jet (normProduct p b) = ∏ i, factor p (b i) := by
  have h := jet_prod univ (fun i => line p (b i)) (fun i => smooth_line _ _)
  simpa only [normProduct,jet_line] using h

def diffMass (A f : ℝ → ℝ) := deriv f * A⁻¹

lemma jet_mass {A f : ℝ → ℝ} (hA : Smooth A) (ha : A 0 ≠ 0) (hf : Smooth f)
    (n : ℕ) : Smooth ((diffMass A)^[n] f) ∧
    jet ((diffMass A)^[n] f) = (massD (jet A))^[n] (jet f) := by
  induction n with
  | zero => exact ⟨hf,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',diffMass,massD]
    refine ⟨(smooth_der ih.1).mul (hA.inv ha),?_⟩
    rw [jet_mul (smooth_der ih.1) (hA.inv ha),jet_der,jet_inv hA ha,ih.2]

theorem normalized_positive (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp : (k:ℝ)-1 ≤ p) (b : Vec k) (hb : ∀ i, 0 < b i) :
    0 < (diffMass (normSlope p b))^[k] (normProduct p b * (normSlope p b)⁻¹) 0 := by
  obtain ⟨hs,hs'⟩ := slope_jet p b
  obtain ⟨ht,ht'⟩ := product_jet p b
  have h0 : normSlope p b 0 ≠ 0 := by
    rw [← jet_zero (normSlope p b),hs',axis,E]
    simp [den_zero p b _ (weights_ok p hb).norm]
  have h := jet_mass hs h0 (show Smooth (normProduct p b * (normSlope p b)⁻¹) from ht.mul (hs.inv h0)) k
  rw [← jet_zero ((diffMass (normSlope p b))^[k] (normProduct p b * (normSlope p b)⁻¹)),h.2,jet_mul ht (hs.inv h0),jet_inv hs h0,hs',ht']
  exact formal_positive hk p hp0 hp b hb

lemma diffMass_scale {A V B Q : ℝ → ℝ} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hA : A =ᶠ[𝓝 0] (fun t => a*B t))
    (hV : V =ᶠ[𝓝 0] (fun t => c*Q t))
    (n : ℕ) : ∃ z : ℝ, 0 < z ∧
      (diffMass A)^[n] V =ᶠ[𝓝 0] (fun t => z*((diffMass B)^[n] Q) t) := by
  induction n with
  | zero => exact ⟨c,hc,hV⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨z*a⁻¹,by positivity,?_⟩
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    filter_upwards [h.deriv,hA] with x hx hx'
    simp only [diffMass,Pi.mul_apply,Pi.inv_apply,hx,hx',deriv_const_mul_field,
      mul_inv_rev]
    ring

def slopes (r : ℝ) (v : Vec k) (i : Idx k) (z : ℝ) := r*(v i+z)^(r-1)
def slopeSum (r : ℝ) (v : Vec k) := ∑ i, slopes r v i
def slopeProd (r : ℝ) (v : Vec k) := ∏ i, slopes r v i

theorem real_mass_positive (hk : 1 ≤ k) (r : ℝ) (hr : 1 < r) (hrk : (k:ℝ) ≤ r)
    (v : Vec k) (hv : ∀ i, 0 < v i) :
    0 < (diffMass (slopeSum r v))^[k] (slopeProd r v * (slopeSum r v)⁻¹) 0 := by
  let b := fun i => (v i)⁻¹
  let p := r-1
  have hb : ∀ i, 0 < b i := fun i => inv_pos.mpr (hv i)
  have hr0 : 0 < r := by linarith
  let a := fun i => r*(v i)^p
  have ha : ∀ i, 0 < a i := fun i => mul_pos hr0 (Real.rpow_pos_of_pos (hv i) p)
  have hA : 0 < ∑ i, a i := sum_pos (fun i _ => ha i) univ_nonempty
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have hw (i : Idx k) : (∑ i, a i) * weights p b i = a i := by
    have he (i : Idx k) : b i ^ (-p) = (v i)^p := by
      rw [Real.rpow_neg (hb i).le]
      unfold b
      rw [Real.inv_rpow (hv i).le,inv_inv]
    simp only [weights,he,a,← mul_sum]
    have hne : 0 < ∑ i, (v i)^p :=
      sum_pos (fun i _ => Real.rpow_pos_of_pos (hv i) p) univ_nonempty
    field_simp
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, slopes r v i t = a i * line p (b i) t := by
    apply eventually_all.mpr
    intro i
    have ht : ContinuousAt (fun t : ℝ => 1+b i*t) 0 := by fun_prop
    filter_upwards [ht.eventually (lt_mem_nhds (show (0:ℝ) < 1+b i*0 by simp))] with t ht'
    have he : v i + t = v i*(1+b i*t) := by
      unfold b
      field_simp [(hv i).ne']
    change r*(v i + t)^p = r*(v i)^p*(1+b i*t)^p
    rw [he,Real.mul_rpow (hv i).le (le_of_lt ht'),mul_assoc]
  have he : slopeSum r v =ᶠ[𝓝 0] (fun t => (∑ i, a i)*normSlope p b t) := by
    filter_upwards [hl] with t ht
    simp only [slopeSum,normSlope,Finset.sum_apply,Pi.mul_apply,mul_sum,ht,← mul_assoc,hw]
  have hf : (slopeProd r v * (slopeSum r v)⁻¹) =ᶠ[𝓝 0]
        (fun t => ((∏ i, a i)*(∑ i, a i)⁻¹)*(normProduct p b * (normSlope p b)⁻¹) t) := by
    filter_upwards [hl,he] with t ht ht'
    simp only [slopeProd,normProduct,Pi.mul_apply,Pi.inv_apply,Finset.prod_apply,
      ht,ht',prod_mul_distrib,mul_inv_rev]
    ring
  obtain ⟨z,hz,h⟩ := diffMass_scale hA (mul_pos hP (inv_pos.mpr hA)) he hf k
  rw [h.eq_of_nhds]
  exact mul_pos hz (normalized_positive hk p (by unfold p;linarith) (by unfold p;linarith) b hb)

end
end Entmax
