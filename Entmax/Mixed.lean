import Entmax.Directions
open Filter Topology ContDiff
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {u : Space k} {r : ℝ}

def block (r : ℝ) (s : Finset (Idx k)) : Space k → ℝ :=
  (∏ i ∈ s, slope r i) * dir (dm k) (cut r)

lemma prod_sm (hr : 0 < r) (hu : Active r u) (s : Finset (Idx k)) :
    Omega (∏ i ∈ s, slope r i) u := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact contDiffAt_const
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (slope_sm hr hu i).mul ih

lemma dprod_agree (hr : 0 < r) (hu : Active r u)
    {s : Finset (Idx k)} {j : Idx k} (hj : j ∉ s) :
    dir (dg j) (∏ i ∈ s, slope r i) u * dir (dm k) (cut r) u =
    dir (dm k) (∏ i ∈ s, slope r i) u * dir (dg j) (cut r) u := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    have hz (v : Space k) : dir v (1 : Space k → ℝ) u = 0 := by
      unfold dir
      rw [show fderiv ℝ (1 : Space k → ℝ) u = _ from
        (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) u).fderiv]
      rfl
    rw [hz,hz,zero_mul,zero_mul]
  | @insert i s hi ih =>
    simp only [mem_insert,not_or] at hj
    rw [prod_insert hi,dmul _ (slope_sm hr hu i) (prod_sm hr hu s),
        dmul (dm k) (slope_sm hr hu i) (prod_sm hr hu s)]
    linear_combination slope r i u * ih hj.2 +
      (∏ l ∈ s, slope r l) u * dslope hr hu (Ne.symm hj.1)

lemma dblock (hr : 0 < r) (hu : Active r u)
    {s : Finset (Idx k)} {j : Idx k} (hj : j ∉ s) :
    dir (dg j) (block r s) u = dir (dm k) (block r (insert j s)) u := by
  have ht : block r (insert j s) =ᶠ[𝓝 u] (∏ i ∈ s, slope r i)*dir (dg j) (cut r) := by
    filter_upwards [near_active hr hu] with y hy
    rw [block,prod_insert hj,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,cut_g hr hy]
    ring
  rw [(dir_congr (dm k) ht).eq_of_nhds,block,dmul _ (prod_sm hr hu s)
        (sd (dm k) (cut_smooth hr hu)),dmul _ (prod_sm hr hu s) (sd (dg j) (cut_smooth hr hu)),
      commute _ _ (cut_smooth hr hu)]
  linarith only [dprod_agree hr hu hj]

def mixed : List (Idx k) → (Space k → ℝ) → (Space k → ℝ)
| [], f => f
| j::l, f => dir (dg j) (mixed l f)

theorem mixed_formula (hr : 0 < r) (hu : Active r u)
    (i : Idx k) (l : List (Idx k)) (hn : l.Nodup) (hi : i ∉ l) (hl : l ≠ []) :
    mixed l (prob r i) u =
    (dir (dm k))^[l.length-1] (block r (insert i l.toFinset)) u := by
  induction l generalizing u with
  | nil => contradiction
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    simp only [List.mem_cons,not_or] at hi
    by_cases h : l = []
    · subst l
      rw [mixed,mixed,dprob hr hu hi.1,cut_g hr hu]
      simp [block,prod_insert,hi.1]
      ring
    have ht : mixed l (prob r i) =ᶠ[𝓝 u]
        (dir (dm k))^[l.length-1] (block r (insert i l.toFinset)) := by
      filter_upwards [near_active hr hu] with y hy
      exact ih hy hn.2 hi.2 h
    have hs : Omega (block r (insert i l.toFinset)) u :=
      (prod_sm hr hu _).mul (sd _ (cut_smooth hr hu))
    have hc : dir (dg j) (block r (insert i l.toFinset)) =ᶠ[𝓝 u]
        dir (dm k) (block r (insert j (insert i l.toFinset))) := by
      filter_upwards [near_active hr hu] with y hy
      exact dblock hr hy (by simp [hn.1,Ne.symm hi.1])
    rw [mixed,(dir_congr (dg j) ht).eq_of_nhds, commute_iter _ _ _ hs,
        (dir_iter_congr (dm k) (l.length-1) hc).eq_of_nhds,List.toFinset_cons,
        show (j::l).length-1 = (l.length-1)+1 by simp; have := List.length_pos_of_ne_nil h;omega,
        Function.iterate_succ_apply,insert_comm j i]

def res (r : ℝ) (u : Space k) : Vec k := fun i => residual r i u
def chart (r : ℝ) (u : Space k) (z : ℝ) : Space k :=
  (∑ i, (res r u i + z)^r, u.2)

lemma chart_zero (hr : 0 < r) (hu : Active r u) : chart r u 0 = u := by
  have h := cut_spec hr u hu.1
  have ht (i) : 0 ≤ cut r u-u.2 i := (hu.2 i).le
  simp only [volumeAt,max_eq_left (ht _)] at h
  simp [chart,res,residual,h]

lemma chart_pos (hu : Active r u) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 < res r u i + z := by
  refine eventually_all.mpr fun i => ?_
  exact (show ContinuousAt (fun z => res r u i+z) 0 by fun_prop).eventually
    (lt_mem_nhds (by simp [res,hu.2 i]))

lemma chart_der {z : ℝ} (hz : ∀ i, 0 < res r u i+z) :
    HasDerivAt (chart r u) (slopeSum r (res r u) z • dm k) z := by
  have h (i : Idx k) : HasDerivAt (fun t => (res r u i+t)^r) (slopes r (res r u) i z) z := by
    simpa [slopes] using (((hasDerivAt_id' z).const_add (res r u i)).rpow_const
      (p:=r) (.inl (hz i).ne'))
  have he := (HasDerivAt.fun_sum (u:=univ) fun i _ => h i).prodMk (hasDerivAt_const z u.2)
  rw [show slopeSum r (res r u) z • dm k =
        (∑ i, slopes r (res r u) i z, (0:Vec k)) by
        simp [slopeSum,Finset.sum_apply,dm,Prod.smul_mk]]
  exact he

lemma chart_block (hr : 0 < r) (hu : Active r u) :
    block r univ ∘ chart r u =ᶠ[𝓝 0] slopeProd r (res r u)*(slopeSum r (res r u))⁻¹ := by
  filter_upwards [chart_pos hu] with z hz
  let y := chart r u z
  have hy : 0 < y.1 :=
    sum_pos (fun i _ => Real.rpow_pos_of_pos (hz i) _) univ_nonempty
  have hcut : cut r y = cut r u + z := by
    apply cut_unique hr y hy
    unfold volumeAt
    refine sum_congr rfl fun i _ => ?_
    rw [show cut r u + z - y.2 i = res r u i + z by change _-u.2 i = _;unfold res residual;ring,
      max_eq_left (hz i).le]
  have he (i) : residual r i y = res r u i + z := by
    unfold residual
    rw [hcut]
    change cut r u+z-u.2 i = _
    unfold res residual; ring
  have hA : Active r y := ⟨hy,fun i => by rw [he];exact hz i⟩
  change block r univ y = _
  simp only [block,Pi.mul_apply,Pi.inv_apply,Finset.prod_apply,cut_m hr hA,total,slope,
    he,slopeProd,slopeSum,Finset.sum_apply,slopes]

lemma pull_mass (hr : 0 < r) (hu : Active r u) {F : Space k → ℝ}
    (hf : Omega F u) :
    dir (dm k) F ∘ chart r u =ᶠ[𝓝 0] diffMass (slopeSum r (res r u)) (F ∘ chart r u) := by
  have ht := (chart_der (z:=0) (u:=u) (r:=r) (by simpa [res] using hu.2)).continuousAt
  have hh : ∀ᶠ z in 𝓝 (0:ℝ), Omega F (chart r u z) :=
    ht.eventually ((chart_zero hr hu).symm ▸ hf.eventually (by simp) :
      ∀ᶠ y in 𝓝 (chart r u 0), Omega F y)
  filter_upwards [chart_pos hu,hh] with z hz hfz
  have hd := (hfz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z (chart_der hz)
  have hn : 0 < slopeSum r (res r u) z := by
    rw [slopeSum,Finset.sum_apply]
    exact sum_pos (fun i _ => mul_pos hr (Real.rpow_pos_of_pos (hz i) _)) univ_nonempty
  rw [diffMass,Pi.mul_apply,Pi.inv_apply,hd.deriv,map_smul,smul_eq_mul]
  simp only [Function.comp_apply,dir]
  field_simp

lemma pull_iter (hr : 0 < r) (hu : Active r u) {F : Space k → ℝ}
    (hf : Omega F u) (n : ℕ) :
    ((dir (dm k))^[n] F) ∘ chart r u =ᶠ[𝓝 0]
      (diffMass (slopeSum r (res r u)))^[n] (F ∘ chart r u) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    have hh : Omega ((dir (dm k))^[n] F) u := by
      clear ih
      induction n with
      | zero => exact hf
      | succ n ih => rw [Function.iterate_succ_apply']; exact sd _ ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply (pull_mass hr hu hh).trans
    exact ih.deriv.mul .rfl

theorem full_mixed_positive (hk : 1 ≤ k) (hr : 1 < r) (hrk : (k:ℝ) ≤ r) (hu : Active r u)
    (i : Idx k) (l : List (Idx k)) (hn : l.Nodup) (hi : i ∉ l)
    (ha : insert i l.toFinset = univ) :
    0 < mixed l (prob r i) u := by
  have h0 : 0 < r := by linarith
  have hc := congrArg Finset.card ha
  rw [card_insert_of_notMem (by simpa using hi),List.toFinset_card_of_nodup hn,
    card_univ,cardIdx] at hc
  have hne : l ≠ [] := by intro he;subst l;simp at hc
  rw [mixed_formula h0 hu i l hn hi hne,ha,show l.length-1=k by omega]
  have hb : Omega (block r (univ : Finset (Idx k))) u :=
    (prod_sm h0 hu _).mul (sd _ (cut_smooth h0 hu))
  have hh := (pull_iter h0 hu hb k).eq_of_nhds
  rw [Function.comp_apply,chart_zero h0 hu] at hh
  rw [hh]
  have he (m : ℕ) : (diffMass (slopeSum r (res r u)))^[m] (block r univ ∘ chart r u) =ᶠ[𝓝 0]
      (diffMass (slopeSum r (res r u)))^[m] (slopeProd r (res r u)*(slopeSum r (res r u))⁻¹) := by
    induction m with
    | zero => exact chart_block h0 hu
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ih.deriv.mul .rfl
  rw [(he k).eq_of_nhds]
  exact real_mass_positive hk r hr hrk (res r u) hu.2

end
end Entmax
