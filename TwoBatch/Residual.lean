import TwoBatch.Robust

/-! # The value of a residual bin -/

open Finset
noncomputable section
namespace TwoBatch

variable {I P G R : Type*} {a : I → ℝ} {c w : G → ℝ} {D : R → List G}
variable [Fintype R]

/-- A pattern that does not fit is replaced by the empty pattern. -/
def fit (c : G → ℝ) (x : ℝ) (C : List G) : List G :=
  if load c C ≤ 1 - x then C else []

def values (c w : G → ℝ) (D : R → List G) (x : ℝ) : Finset ℝ :=
  insert 0 (univ.image fun k => load w (fit c x (D k)))

def val (c w : G → ℝ) (D : R → List G) (x : ℝ) : ℝ :=
  (values c w D x).max' ⟨0, by simp [values]⟩

lemma val_nn (c w : G → ℝ) (D : R → List G) (x : ℝ) : 0 ≤ val c w D x :=
  le_max' _ _ (by simp [values])

lemma val_le {x u : ℝ} (hu : 0 ≤ u) (h : ∀ k, load w (fit c x (D k)) ≤ u) :
    val c w D x ≤ u := by
  apply Finset.max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl|ht'
  · exact hu
  · obtain ⟨k,_,rfl⟩ := mem_image.mp ht'
    exact h k

lemma val_ge (hc : Catalogue c D) (w : G → ℝ) (x : ℝ) (C : List G)
    (hx : load c C ≤ 1) (hfit : load c C ≤ 1-x) :
    load w C ≤ val c w D x := by
  rcases hc.all C hx with rfl | ⟨k,rfl⟩
  · exact val_nn _ _ _ _
  · apply Finset.le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨k,mem_univ _,by simp [fit,hfit]⟩)

lemma val_realized (hc : Catalogue c D) (w : G → ℝ) (x : ℝ) (hx : x ≤ 1) :
    ∃ C, load c C ≤ 1 ∧ load c C ≤ 1-x ∧ val c w D x = load w C := by
  have H : val c w D x ∈ values c w D x := Finset.max'_mem _ _
  rcases mem_insert.mp H with h|h
  · exact ⟨[],by simp,by simp;linarith,by simpa using h⟩
  · obtain ⟨k,_,hk⟩ := mem_image.mp h
    unfold fit at hk
    split at hk
    · exact ⟨D k,hc.sound k,by assumption,hk.symm⟩
    · exact ⟨[],by simp,by simp;linarith,hk.symm⟩

lemma val_antitone (hc : Catalogue c D) (w : G → ℝ) : Antitone (val c w D) := by
  intro x y hxy
  apply val_le (val_nn _ _ _ _)
  intro k
  unfold fit
  split
  · exact val_ge hc w x (D k) (hc.sound k) (by linarith)
  · exact val_nn _ _ _ _

lemma val_twice (hc : Catalogue c D) (w : G → ℝ) {x z : ℝ} (hx : x ≤ 1)
    (hz : 0 ≤ z) (hzx : z ≤ 2*x-1) : 2*val c w D x ≤ val c w D z := by
  obtain ⟨C,_,hf,he⟩ := val_realized hc w x hx
  have H := val_ge hc w z (C++C) (by rw [load_add];linarith) (by rw [load_add];linarith)
  rw [load_add] at H
  linarith

lemma val_one (hc : Catalogue c D) (w : G → ℝ) : val c w D 1 = 0 := by
  obtain ⟨C,_,hf,he⟩ := val_realized hc w 1 le_rfl
  cases C with
  | nil => exact he
  | cons i C =>
    rw [load_cons] at hf
    linarith [(hc.size i).1,load_nn (fun j => (hc.size j).1.le) C]

def residual (c w : G → ℝ) (D : R → List G) (m x : ℝ) : ℝ :=
    1-val c w D x/m

lemma residual_ok (hc : Catalogue c D) (w : G → ℝ) {m : ℝ} (hm : 0 < m)
    (h : ∀ k, load w (D k) ≤ m) : Price (residual c w D m) := by
  constructor
  · intro x
    unfold residual
    rw [sub_nonneg, div_le_iff₀ hm, one_mul]
    apply val_le hm.le
    intro k; unfold fit; split
    · exact h k
    · exact hm.le
  · intro x; exact sub_le_self _ (div_nonneg (val_nn _ _ _ _) hm.le)
  · intro x y hxy
    exact sub_le_sub_left (div_le_div_of_nonneg_right (val_antitone hc w hxy) hm.le) 1
  · simp [residual,val_one hc]

lemma residual_twice (hc : Catalogue c D) (w : G → ℝ) {m x z : ℝ} (hm : 0 < m)
    (hx : x ≤ 1) (hz : 0 ≤ z) (hzx : z ≤ 2*x-1) :
    residual c w D m z ≤ 2*residual c w D m x-1 := by
  have H := div_le_div_of_nonneg_right (val_twice hc w hx hz hzx) hm.le
  rw [mul_div_assoc] at H
  unfold residual; linarith

/-- An arbitrary offline joint packing in which each bin consists of a
    first and a second sublist. -/
structure Offline (a : I → ℝ) (c : G → ℝ) (L : List I) (N : List G) where
  bins : List (List I × List G)
  fits : ∀ t ∈ bins, load a t.1 + load c t.2 ≤ 1
  first : ((bins.map Prod.fst).flatten).Perm L
  second : ((bins.map Prod.snd).flatten).Perm N

variable {L : List I} {N : List G} {b : ℝ}
def Offline.test (o : Offline a c L N) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hc : Catalogue c D) (w : G → ℝ) {m : ℝ}
    (hm : 0 < m) (h : ∀ k, load w (D k) ≤ m) : Test a L where
  h := residual c w D m
  price := residual_ok hc w hm h
  twice := fun _ C hC hD =>
    residual_twice hc w hm hC (load_nn (fun i => (ha i).1.le) C) hD
  Q := o.bins.map Prod.fst
  exactQ := o.first
  valid := by
    intro B hB
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hB
    linarith [o.fits t ht,load_nn (fun j => (hc.size j).1.le) t.2]

lemma Offline.cost_le (o : Offline a c L N) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hc : Catalogue c D) (w : G → ℝ) {m : ℝ} (hm : 0 < m)
    (h : ∀ k, load w (D k) ≤ m) (b : ℝ) :
    m * (o.test ha hc w hm h).cost b + load w N ≤ m * ((1+b)*o.bins.length) := by
  let f (B : List I) := b + residual c w D m (load a B)
  have aux (E : List (List I × List G)) (he : ∀ t ∈ E, load a t.1 + load c t.2 ≤ 1) :
      m * load f (E.map Prod.fst) + load w (E.map Prod.snd).flatten ≤ m*((1+b)*E.length) := by
    induction E with
    | nil => simp
    | cons t E ih =>
      have ht := he t (by simp)
      have ih' := ih (fun s hs => he s (by simp [hs]))
      have H := val_ge hc w (load a t.1) t.2
        (by linarith [load_nn (fun i => (ha i).1.le) t.1]) (by linarith)
      have hf : m * f t.1 = m*(1+b) - val c w D (load a t.1) := by
        unfold f residual
        rw [mul_add,mul_sub,mul_div_cancel₀ _ hm.ne']
        ring
      simp only [List.map_cons,load_cons,List.flatten_cons,load_add,List.length_cons,Nat.cast_add,
        Nat.cast_one]
      linarith
  rw [← load_perm o.second]
  exact aux o.bins o.fits

end TwoBatch

