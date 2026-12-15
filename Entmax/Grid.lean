import Entmax.Geometry
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory Filter Topology

open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

open scoped Classical
variable {k : ℕ}

def wall (i : Idx k) (c : ℝ) : Vec k := fun h => if h=i then 0 else c
abbrev Cube (i : Idx k) := Set.Icc (wall i (-1)) (wall i 1)
abbrev Gap (i : Idx k) := {y : Vec k // y i = 0}
def rect {i : Idx k} (y : Gap i) : Set (Cube i) := {x | x.val ≤ y.val}
def strictRect {i : Idx k} (y : Gap i) : Set (Cube i) :=
  {x | ∀ j, j ≠ i → x.val j < y.val j}

lemma cube_zero {i : Idx k} {v : Vec k} (hv : v ∈ (Set.Icc (wall i (-1)) (wall i 1))) :
    v i = 0 := le_antisymm (by simpa [wall] using hv.2 i) (by simpa [wall] using hv.1 i)

lemma rect_closed {i : Idx k} (y : Gap i) : IsClosed (rect y) :=
  isClosed_le continuous_subtype_val continuous_const

lemma rect_open {i : Idx k} (y : Gap i) : IsOpen (strictRect y) := by
  simp only [strictRect,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply j).comp continuous_subtype_val) continuous_const

lemma rect_sub {i : Idx k} (y : Gap i) : strictRect y ⊆ rect y := by
  intro x hx j
  by_cases he : j=i
  · subst j;rw [cube_zero x.property,y.property]
  exact (hx j he).le

def bounds {i : Idx k} (f : VFun k) (y : Gap i) : Set (ProbabilityMeasure (Cube i)) :=
  {P | ENNReal.ofReal (f y.val) ≤ (P : Measure (Cube i)) (rect y) ∧
    (P : Measure (Cube i)) (strictRect y) ≤ ENNReal.ofReal (f y.val)}

lemma bounds_closed {i : Idx k} (f : VFun k) (y : Gap i) : IsClosed (bounds f y) := by
  rw [isClosed_iff_frequently]
  intro P h
  have ht : Tendsto (fun Q : ProbabilityMeasure (Cube i) => Q) (𝓝 P) (𝓝 P) := tendsto_id
  exact ⟨(le_limsup_of_frequently_le (h.mono fun _ hq => hq.1)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (rect_closed y)),
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (rect_open y)).trans
      (liminf_le_of_frequently_le (h.mono fun _ hq => hq.2))⟩

structure RectOK (i : Idx k) (f : VFun k) (l : List (Idx k)) : Prop where
  nd : l.Nodup
  all : ∀ j, j ≠ i → j ∈ l
  notin : i ∉ l
  nn : ∀ a b : Vec k, a i = 0 → a ≤ b → 0 ≤ corners f a b l 0
  ground : ∀ x : Vec k, x i = 0 → ∀ j, x j ≤ -1 → f x = 0
  sat : ∀ x : Vec k, x i = 0 → f (wall i 1 ⊓ x) = f x
  upper : f (wall i 1) = 1

variable {i : Idx k} {f : VFun k} {l : List (Idx k)}

lemma clip_nn (h : RectOK i f l) (a b : Vec k) (y : Gap i) (ha : a i=0) (hab : a ≤ b) :
    0 ≤ clipInc f l a b y.val := by
  unfold clipInc
  split
  · exact h.nn a _ ha (le_inf hab (by assumption))
  exact le_rfl

lemma finite_grid (h : RectOK i f l) (T : Finset (Gap i)) (S : Finset (Gap i × Idx k))
    (a b : Vec k) (ha : wall i (-1) ≤ a) (hab : a ≤ b) (hb : b ≤ wall i 1)
    (hs : ∀ y ∈ T, ∀ j, a j < y.val j → y.val j < b j → (y,j) ∈ S) :
    ∃ M : Measure (Cube i), M Set.univ = ENNReal.ofReal (corners f a b l 0) ∧
      ∀ y ∈ T, M (rect y) = ENNReal.ofReal (clipInc f l a b y.val) := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    have hai := cube_zero (i:=i) (v:=a) ⟨ha,hab.trans hb⟩
    have hbi := cube_zero (i:=i) (v:=b) ⟨ha.trans hab,hb⟩
    by_cases he : ∃ y ∈ T, ∃ j, a j < y.val j ∧ y.val j < b j
    · obtain ⟨y,hy,j,h1,h2⟩ := he
      have hj : j ∈ l := h.all j (by rintro rfl;rw [hai,y.property] at h1; exact lt_irrefl _ h1)
      have hm := erase_ssubset (hs y hy j h1 h2)
      let c := Function.update b j (y.val j)
      let d := Function.update a j (y.val j)
      have hac : a ≤ c := by
        intro z;by_cases hz : z=j
        · subst z;simpa [c] using h1.le
        simpa [c,hz] using hab z
      have hcb : c ≤ b := by
        intro z;by_cases hz : z=j
        · subst z;simpa [c] using h2.le
        simp [c,hz]
      have had : a ≤ d := by
        intro z;by_cases hz : z=j
        · subst z;simpa [d] using h1.le
        simp [d,hz]
      have hdb : d ≤ b := by
        intro z;by_cases hz : z=j
        · subst z;simpa [d] using h2.le
        simpa [d,hz] using hab z
      obtain ⟨M,hM,qM⟩ := ih _ hm a c ha hac (hcb.trans hb) (by
        intro v hv z hz hz'
        apply mem_erase.mpr
        exact ⟨by rintro e;cases e;simp [c] at hz',hs v hv z hz (hz'.trans_le (hcb z))⟩)
      obtain ⟨N,hN,qN⟩ := ih _ hm d b (ha.trans had) hdb hb (by
        intro v hv z hz hz'
        apply mem_erase.mpr
        exact ⟨by rintro e;cases e;simp [d] at hz,hs v hv z ((had z).trans_lt hz) hz'⟩)
      have hdi := cube_zero (i:=i) (v:=d) ⟨ha.trans had,hdb.trans hb⟩
      refine ⟨M+N,?_,?_⟩
      · rw [Measure.add_apply,hM,hN,corners_split f a b h.nd hj (y.val j) 0,
          ENNReal.ofReal_add (h.nn a c hai hac) (h.nn d b hdi hdb)]
      · intro v hv
        rw [Measure.add_apply,qM v hv,qN v hv,clip_split f h.nd a b hj v.val h1.le h2.le,
          ENNReal.ofReal_add (clip_nn h a c v hai hac) (clip_nn h d b v hdi hdb)]
    · let x : Cube i := ⟨b,ha.trans hab,hb⟩
      refine ⟨ENNReal.ofReal (corners f a b l 0) • Measure.dirac x,by simp,?_⟩
      intro y hy
      rw [Measure.smul_apply,smul_eq_mul]
      by_cases hx : b ≤ y.val
      · rw [Measure.dirac_apply_of_mem (show x ∈ rect y from hx),mul_one,
            clipInc,if_pos (hab.trans hx),inf_eq_left.mpr hx]
      have hz : x ∉ rect y := hx
      rw [Measure.dirac_apply,Set.indicator_of_notMem hz,mul_zero,clipInc]
      split
      · rename_i ht
        obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, b j ≤ y.val j from hx)
        have hji : j ≠ i := by rintro rfl; rw [hbi,y.property] at hj;exact hj le_rfl
        have ht' : y.val j ≤ a j := le_of_not_gt fun e => he ⟨y,hy,j,e,not_le.mp hj⟩
        rw [corners_zero f (h.all j hji)
          (by rw [Pi.inf_apply, inf_eq_right.mpr (not_le.mp hj).le];exact le_antisymm (ht j) ht'),
          ENNReal.ofReal_zero]
      simp

lemma corners_low (h : RectOK i f l) (v : Vec k) (hv : v i=0) :
    corners f (wall i (-1)) v l 0 = f v := by
  have aux (s : List (Idx k)) (x : Vec k) (hx : x i = 0)
      (hn : s.Nodup) (hi : i ∉ s) :
      corners f (wall i (-1)) v s x =
      f (fun j => if j ∈ s then v j else x j) := by
    induction s generalizing x with
    | nil => simp [corners]
    | cons a s ih =>
      simp only [List.mem_cons,not_or] at hi
      rw [List.nodup_cons] at hn
      rw [corners,ih _ (by simp [hi.1,hx]) hn.2 hi.2, ih _ (by simp [hi.1,hx]) hn.2 hi.2]
      rw [h.ground (fun j => if j ∈ s then v j else Function.update x a (wall i (-1) a) j) (by simp [hi.1,hi.2,hx]) a (by simp [hn.1,wall,Ne.symm hi.1]),sub_zero]
      congr 1
      funext j
      by_cases ha : j=a
      · simp [ha,hn.1]
      simp [ha]
  rw [aux l 0 rfl h.nd h.notin]
  congr 1
  funext j
  by_cases he : j=i
  · subst j; simp [hv]
  simp [h.all j he]

lemma finite_prob (h : RectOK i f l) (T : Finset (Gap i)) :
    ∃ P : ProbabilityMeasure (Cube i), ∀ y ∈ T, P ∈ bounds f y := by
  have hab : wall i (-1) ≤ wall i 1 := fun j => by simp [wall]; split <;> norm_num
  obtain ⟨M,hM,hT⟩ := finite_grid h T (T ×ˢ univ) (wall i (-1)) (wall i 1)
    le_rfl hab le_rfl (by intro y hy j _ _;simp [hy])
  rw [corners_low h _ (by simp [wall]),h.upper,ENNReal.ofReal_one] at hM
  refine ⟨⟨M,⟨hM⟩⟩,?_⟩
  intro y hy
  have hv : M (rect y) = ENNReal.ofReal (f y.val) := by
    rw [hT y hy,clipInc]
    split
    · rw [corners_low h _ (by simp [wall,y.property]),h.sat y.val y.property]
    · rename_i hn
      obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, wall i (-1) j ≤ y.val j from hn)
      have he : j ≠ i := by rintro rfl; simp [wall,y.property] at hj
      rw [h.ground y.val y.property j (by simpa [wall,he] using (not_le.mp hj).le)]
  exact ⟨hv.ge,(measure_mono (rect_sub y)).trans hv.le⟩

theorem compact_prob (h : RectOK i f l) :
    ∃ P : ProbabilityMeasure (Cube i), ∀ y : Gap i, P ∈ bounds f y := by
  have hm : (Set.univ ∩ ⋂ y : Gap i, bounds f y).Nonempty := by
    refine isCompact_univ.inter_iInter_nonempty (bounds f) (bounds_closed f) ?_
    intro T
    obtain ⟨P,hP⟩ := finite_prob h T
    exact ⟨P,Set.mem_univ _,Set.mem_iInter₂.mpr hP⟩
  obtain ⟨P,_,hp⟩ := hm
  exact ⟨P,Set.mem_iInter.mp hp⟩

end
end Entmax
