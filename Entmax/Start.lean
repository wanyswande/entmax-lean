import Entmax.Mean
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ} {p : ℝ} {b w β : Vec k}

lemma sum_div {ι : Type} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i)/a = ∑ i ∈ s, f i/a := by simp only [div_eq_mul_inv,sum_mul]

def weights (p : ℝ) (b : Vec k) : Vec k := fun i => b i ^ (-p) / ∑ h, b h ^ (-p)
def mu (b w : Vec k) := ∑ i, w i*b i
def nu (b w : Vec k) := ∑ i, w i*(b i)^2

lemma weights_ok (p : ℝ) (hb : ∀ i, 0 < b i) : Weights b (weights p b) p := by
  have ht : ∀ i, 0 < b i ^ (-p) := fun i => Real.rpow_pos_of_pos (hb i) _
  have hs : 0 < ∑ h, b h ^ (-p) := sum_pos (fun h _ => ht h) univ_nonempty
  refine ⟨hb, fun i => div_pos (ht i) hs,?_,?_⟩
  · unfold weights
    rw [← sum_div,div_self hs.ne']
  · intro i h _
    unfold weights
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div, ← Real.rpow_add (hb h),
      ← Real.rpow_add (hb i),neg_add_cancel,Real.rpow_zero,Real.rpow_zero]

lemma mu_pos (hw : Weights b w p) : 0 < mu b w :=
  sum_pos (fun i _ => mul_pos (hw.wp i) (hw.bp i)) univ_nonempty

lemma tangent {m x a c : ℝ} (hm : 0 < m) (hx : 0 < x) (hp : 2 ≤ p)
    (ha : 0 ≤ a) (hc : a ≤ c) :
    a*m + c*((m/x)^p*(x-m)) - (c-a)*m/4 ≤ a*x := by
  have ht : (m/x)^p*(x-m) ≤ x-m ∧ (m/x)^p*(x-m) ≤ m/4 := by
    rcases le_total x m with h|h
    · have h1 := Real.one_le_rpow ((one_le_div hx).mpr h) (show 0 ≤ p by linarith)
      have h2 := mul_le_mul_of_nonpos_right h1 (sub_nonpos.mpr h)
      constructor <;> linarith
    · have h1 := Real.rpow_le_rpow_of_exponent_ge (div_pos hm hx)
        ((div_le_one hx).mpr h) hp
      rw [Real.rpow_two] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)
      have h3 : (m/x)^2*(x-m) ≤ m/4 := by
        field_simp
        nlinarith [mul_nonneg hm.le (sq_nonneg (x-2*m))]
      have h4 : (m/x)^2 ≤ 1 := by nlinarith [(div_le_one hx).mpr h,div_pos hm hx]
      exact ⟨h2.trans (by nlinarith),h2.trans h3⟩
  linarith only [mul_le_mul_of_nonneg_left ht.1 ha,
    mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hc)]

lemma tangent_sum (hb : ∀ i, 0 < b i) (hp : 2 ≤ p)
    (g : Vec k) (c : ℝ) (h : ∀ i, 0 ≤ g i) (h' : ∀ i, g i ≤ c) :
    ((∑ i, g i) - (∑ i, (c-g i))/4) * mu b (weights p b) ≤ ∑ i, g i*b i := by
  let m := mu b (weights p b)
  have hm : 0 < m := mu_pos (weights_ok p hb)
  have hz : ∑ i, (m/b i)^p * (b i - m) = 0 := by
    have hsum : ∑ i, weights p b i*(b i-m) = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,(weights_ok p hb).norm,one_mul]
      exact sub_self m
    have hd : ∑ i, b i^(-p) ≠ 0 :=
      (sum_pos (fun i _ => Real.rpow_pos_of_pos (hb i) (-p)) univ_nonempty).ne'
    unfold weights at hsum
    simp only [div_mul_eq_mul_div, ← sum_div, div_eq_zero_iff,hd,or_false] at hsum
    simp_rw [Real.div_rpow hm.le (hb _).le,div_eq_mul_inv,← Real.rpow_neg (hb _).le,
      mul_assoc]
    rw [← mul_sum,hsum,mul_zero]
  have H := sum_le_sum (s:=univ) (fun i _ => tangent hm (hb i) hp (h i) (h' i))
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,hz,mul_zero,add_zero,
    ← sum_div,← sum_mul] at H
  change ((∑ i, g i) - (∑ i, (c-g i))/4)*m ≤ _
  linarith only [H]

lemma first_pos (hk : 3 ≤ k) (hp : (k:ℝ)-1 ≤ p) (hb : ∀ i, 0 < b i)
    (g : Good p 1 β) :
    ((k:ℝ)+1)*p/2 * mu b (weights p b) < ∑ i, β i*b i := by
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h := tangent_sum hb (by linarith : 2 ≤ p) β p
    (fun i => by have h := g.lower i; norm_num at h; linarith) g.upper
  refine lt_of_lt_of_le ?_ h
  apply mul_lt_mul_of_pos_right _ (mu_pos (weights_ok p hb))
  have H := g.total
  simp only [sum_sub_distrib,sum_const,card_univ,cardIdx,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at H ⊢
  nlinarith only [H,mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hp),
    mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (k:ℝ)+3 by positivity),sq_nonneg ((k:ℝ)-3),h3]

lemma second_bound (hk : 3 ≤ k) (hp : (k:ℝ)-1 ≤ p) (hb : ∀ i, 0 < b i)
    (g : Good p 2 β) :
    (p-1)*nu b (weights p b) ≤ 2*mu b (weights p b) *
    ((∑ i, β i*b i)-((k:ℝ)+1)*p/2*mu b (weights p b)) := by
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have H := weights_ok p hb
  have hm := mu_pos H
  let t := (p-1)/(2*((k:ℝ)+2))
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have te : t*((k:ℝ)+2) = (p-1)/2 := by unfold t; field_simp
  have ht' : t ≤ p-((k:ℝ)-2) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)+2)
    rw [te]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show (0:ℝ) ≤ k by positivity)]
  have htgt := tangent_sum hb (by linarith : 2 ≤ p) (fun i => β i-t) (p-t)
    (fun i => by have h := g.lower i; norm_num at h; linarith)
    (fun i => by linarith [g.upper i])
  have hlow : ((k:ℝ)+1)*p/2 * mu b (weights p b) ≤ ∑ i, (β i-t)*b i := by
    refine le_trans ?_ htgt
    apply mul_le_mul_of_nonneg_right _ hm.le
    have h := g.total
    simp only [sum_sub_distrib,sum_const,card_univ,cardIdx,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_ofNat] at h ⊢
    nlinarith only [h,te,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (k:ℝ)+2 by positivity),
      sq_nonneg ((k:ℝ)-3),h3]
  have hc : Antivary (fun i => weights p b i * b i) b := by
    intro i j h
    simpa using H.order 1 (by norm_num;linarith) h.le
  have hcc := hc.card_mul_sum_le_sum_mul_sum
  simp only [cardIdx,Nat.cast_add,Nat.cast_ofNat,mul_assoc,← sq] at hcc
  change ((k:ℝ)+2)*nu b (weights p b) ≤ mu b (weights p b)*(∑ i, b i) at hcc
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hlow
  linarith only [congrArg (fun z => z * nu b (weights p b)) te,
    mul_le_mul_of_nonneg_left hcc ht,mul_le_mul_of_nonneg_left hlow hm.le]

end
end Entmax
