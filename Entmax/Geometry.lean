import Entmax.Rectangle
open Filter Topology
open Finset
namespace Entmax
noncomputable section
set_option maxHeartbeats 900000

variable {k : ℕ}
abbrev VFun (k : ℕ) := Vec k → ℝ
def corners (f : VFun k) (a b : Vec k) : List (Idx k) → Vec k → ℝ
| [], x => f x
| i::l, x => corners f a b l (Function.update x i (b i)) -
             corners f a b l (Function.update x i (a i))

lemma corners_congr (f : VFun k) {a b a' b' : Vec k} {l : List (Idx k)}
    (ha : ∀ i ∈ l, a i = a' i) (hb : ∀ i ∈ l, b i = b' i) :
    corners f a b l = corners f a' b' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [List.forall_mem_cons] at ha hb
    rw [corners,corners,ha.1,hb.1,ih ha.2 hb.2]

lemma corners_split (f : VFun k) (a b : Vec k) {l : List (Idx k)} (hn : l.Nodup)
    {j : Idx k} (hj : j ∈ l) (c : ℝ) (x : Vec k) :
    corners f a b l x = corners f a (Function.update b j c) l x +
      corners f (Function.update a j c) b l x := by
  induction l generalizing x with
  | nil => contradiction
  | cons i l ih =>
    rw [List.nodup_cons] at hn
    rw [corners,corners,corners]
    by_cases e : j=i
    · subst j
      have h (d : Vec k) : ∀ h ∈ l, Function.update d i c h = d h :=
        fun h hh => Function.update_of_ne (by rintro rfl;exact hn.1 hh) _ _
      rw [Function.update_self,Function.update_self,
        corners_congr f (a:=a) (a':=a) (fun _ _ => rfl) (h b),
        corners_congr f (b:=b) (b':=b) (h a) (fun _ _ => rfl)]
      ring
    · have ht := List.mem_of_ne_of_mem e hj
      rw [Function.update_of_ne (Ne.symm e),Function.update_of_ne (Ne.symm e),
        ih hn.2 ht,ih hn.2 ht (Function.update x i (a i))]
      ring

lemma corners_zero {a b : Vec k} (f : VFun k) {l : List (Idx k)}
    {j : Idx k} (hj : j ∈ l) (e : a j=b j) (x : Vec k) : corners f a b l x = 0 := by
  induction l generalizing x with
  | nil => contradiction
  | cons i l ih =>
    rw [corners]
    rcases List.mem_cons.mp hj with h|h
    · subst i;rw [e,sub_self]
    rw [ih h,ih h,sub_self]

lemma corners_contrast (r : ℝ) (i : Idx k) (a b : Vec k)
    (l : List (Idx k)) (hn : l.Nodup) (x : Vec k) (hx : ∀ j ∈ l, x j = a j) :
    corners (fun y => prob r i (1,y)) a b l x = contrast (b-a) l (prob r i) (1,x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [List.forall_mem_cons] at hx
    have he : shift j ((b-a) j) (1,x) = (1,Function.update x j (b j)) := by
      apply Prod.ext
      · simp
      funext h
      change _ = Function.update x j (b j) h
      by_cases e : h=j
      · subst h;rw [shift_self,Function.update_self,Pi.sub_apply]
        simp [hx.1]
      rw [shift_other e,Function.update_of_ne e]
    rw [corners,contrast,he,← hx.1,Function.update_eq_self,
       ih hn.2 _ (fun h hh => (Function.update_of_ne (by rintro rfl;exact hn.1 hh)
          _ _).trans (hx.2 h hh)),ih hn.2 _ hx.2]

lemma corners_point (f : VFun k) (a b : Vec k) (l : List (Idx k)) (x y : Vec k)
    (he : ∀ i ∉ l, x i = y i) :
    corners f a b l x = corners f a b l y := by
  induction l generalizing x y with
  | nil => rw [show x=y by funext i;exact he i (by simp)]
  | cons i l ih =>
    have h (v : ℝ) (j) (hj : j ∉ l) :
        Function.update x i v j = Function.update y i v j := by
      by_cases e : j=i
      · simp [e]
      simp [e,he j (by simp [e,hj])]
    rw [corners,corners,ih _ _ (h (b i)),ih _ _ (h (a i))]

lemma lower_zero {i : Idx k} (hr : 0 < r) {x : Vec k} (hx : x i = 0) {j : Idx k}
    (hj : x j ≤ -1) : prob r i (1,x) = 0 := by
  have h : 1 ≤ volumeAt r x 0 := by
    apply le_trans _ (single_le_sum (s:=univ) (f:=fun j => (max (0-x j) 0)^r)
        (fun j _ => Real.rpow_nonneg (le_max_right _ _) r) (mem_univ j))
    exact Real.one_le_rpow (le_max_of_le_left (by linarith)) hr.le
  have hc : cut r (1,x) ≤ 0 := by
    rcases h.eq_or_lt with ht|ht
    · exact le_of_eq (cut_unique hr (1,x) one_pos ht.symm)
    · exact le_of_not_gt (fun he =>
        ht.not_ge ((volume_mono hr x he.le).trans_eq (cut_spec hr (1,x) one_pos)))
  unfold prob residual
  simp only [hx,sub_zero,max_eq_right hc,Real.zero_rpow hr.ne']

open scoped Classical in
def clipInc (f : VFun k) (l : List (Idx k)) (a b y : Vec k) : ℝ :=
  if a ≤ y then corners f a (b ⊓ y) l 0 else 0

lemma clip_split (f : VFun k) {l : List (Idx k)} (hn : l.Nodup) (a b : Vec k) {j : Idx k}
    (hj : j ∈ l) (y : Vec k) {c : ℝ} (hc : a j ≤ c) (hc' : c ≤ b j) :
    clipInc f l a b y = clipInc f l a (Function.update b j c) y +
        clipInc f l (Function.update a j c) b y := by
  have e : Function.update a j c ≤ y ↔ a ≤ y ∧ c ≤ y j := by
    constructor
    · intro h
      have h' : c ≤ y j := by simpa using h j
      refine ⟨fun i => ?_,h'⟩
      by_cases hi : i=j
      · subst i; exact hc.trans h'
      simpa [hi] using h i
    · rintro ⟨h,h'⟩ i
      by_cases hi : i=j
      · subst i;simpa
      simpa [hi] using h i
  unfold clipInc
  rw [e]
  by_cases h : a ≤ y
  · simp only [h, true_and,if_true]
    by_cases ht : c ≤ y j
    · rw [if_pos ht,show Function.update b j c ⊓ y =
          Function.update (b ⊓ y) j c by
            funext i;by_cases hi : i=j
            · subst i;simp [ht]
            · simp [hi], corners_split f _ _ hn hj c]
    · have h' : y j ≤ c := le_of_not_ge ht
      rw [if_neg ht,add_zero]
      have he : Function.update b j c ⊓ y = b ⊓ y := by
        funext i
        by_cases hi : i=j
        · subst i;simp [h',h'.trans hc']
        · simp [hi]
      rw [he]
  simp [h]

end
end Entmax
