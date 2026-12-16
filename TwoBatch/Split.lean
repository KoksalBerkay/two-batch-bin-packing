import TwoBatch.Rank

/-! # The single-pattern lemma
A pattern is a list of types. Repetition is allowed, as in the
configuration LP, even if a type occurs only once in the instance. -/

open Finset
noncomputable section
namespace TwoBatch

variable {I J : Type*} [Fintype J] {b : ℝ}

def load (f : I → ℝ) (B : List I) : ℝ := (B.map f).sum
@[simp] lemma load_nil (f : I → ℝ) : load f [] = 0 := rfl
@[simp] lemma load_cons (f : I → ℝ) (i : I) (B : List I) :
    load f (i::B) = f i + load f B := by simp [load]
@[simp] lemma load_add (f : I → ℝ) (A B : List I) :
    load f (A++B) = load f A + load f B := by simp [load]

lemma load_nn {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (B : List I) : 0 ≤ load f B := by
  induction B with
  | nil => simp
  | cons i B ih => rw [load_cons]; exact add_nonneg (hf i) ih

lemma load_const_mul (r : ℝ) (f : I → ℝ) (B : List I) :
    load (fun i => r*f i) B = r * load f B := by
  induction B with
  | nil => simp
  | cons i B ih => simp only [load_cons, ih, mul_add]

lemma load_congr {f g : I → ℝ} {B : List I} (h : ∀ i ∈ B, f i = g i) :
    load f B = load g B := by
  unfold load
  rw [List.map_congr_left h]

lemma cross (a : I → ℝ) (B : List I) (y : ℝ) (hy : 0 < y) (hx : y ≤ load a B) :
    ∃ (L : List I) (i : I) (R : List I),
      B = L ++ i::R ∧ load a L < y ∧ y ≤ load a L + a i := by
  induction B generalizing y with
  | nil => simp at hx; linarith
  | cons i B ih =>
    rw [load_cons] at hx
    by_cases h : a i < y
    · obtain ⟨L, k, R, he, hl, hr⟩ :=
        ih (y-a i) (by linarith) (by linarith)
      exact ⟨i::L, k, R, by simp [he], by rw [load_cons]; linarith, by rw [load_cons]; linarith⟩
    · exact ⟨[],i,B,rfl,by simpa using hy,by simp; linarith⟩

/-- Standalone dual weights. -/
structure Priced (a w : I → ℝ) (M : Market J) : Prop where
  size : ∀ i, 0 < a i ∧ a i ≤ 1
  nn : ∀ i, 0 ≤ w i
  bound : ∀ B, load a B ≤ 1 → load w B ≤ M.cap (load a B)

variable {a w : I → ℝ} {M : Market J} (hw : Priced a w M)
include hw

lemma Priced.one (B : List I) (hx : load a B ≤ 1) : load w B ≤ 1 :=
  (hw.bound B hx).trans (M.cap_le _)

lemma Priced.repeat_bound (B C : List I) (hx : load a C + load a B ≤ 1) :
    load w C ≤ 1 - load w B := by
  rw [le_sub_iff_add_le, ← load_add]
  exact hw.one _ (by rw [load_add]; exact hx)

/-- If no single item is exceptional and the bin is expensive,
    both halves can leave twice the original residual capacity. -/
lemma Priced.split (hb : Critical b) (B : List I) (hx : load a B ≤ 1)
    (hsmall : ∀ i ∈ B, w i ≤ 1-b) (hwgt : 1-b/2 < load w B)
    (hlarge : 1/2 < load a B) :
    ∃ C : List I, load w B / 2 ≤ load w C ∧ load a C ≤ 2*load a B - 1 := by
  have hn := load_nn hw.nn B
  by_cases he : load a B = 1
  · exact ⟨B, by linarith, by linarith⟩
  let y := 1-load a B
  have ht : 0 < y := sub_pos.mpr (lt_of_le_of_ne hx he)
  obtain ⟨L,i,R,hB,hL,hI⟩ := cross a B y ht (by unfold y; linarith)
  have pick : ∀ C D : List I, load a C + load a D = load a B →
      load w C + load w D = load w B → y ≤ load a C → load a C ≤ 1-2*y →
      ∃ U : List I, load w B / 2 ≤ load w U ∧ load a U ≤ 2*load a B - 1 := by
    intro C D hc hd h1 h2
    unfold y at h1 h2
    by_cases h : load w B / 2 ≤ load w C
    · exact ⟨C,h,by linarith⟩
    · exact ⟨D,by linarith,by linarith⟩
  have hA : load a B = load a L + (a i + load a R) := by
    rw [hB, load_add, load_cons]
  have hW : load w B = load w L + (w i + load w R) := by
    rw [hB, load_add, load_cons]
  by_cases h : load a L + a i ≤ 1-2*y
  · refine pick (i::L) R ?_ ?_ ?_ ?_ <;> rw [load_cons] <;> linarith
  by_cases hi : y ≤ a i
  · by_cases hi' : a i ≤ 1-2*y
    · refine pick [i] (L++R) ?_ ?_ ?_ ?_ <;> simp only [load_add,load_cons,load_nil] <;> linarith
    have H := hw.repeat_bound B (L++R) (by rw [load_add]; unfold y at hi'; linarith)
    rw [load_add] at H
    have hwi := hsmall i (by simp [hB])
    linarith
  · unfold y at h hL hi
    have HL := hw.repeat_bound B L (by linarith)
    have HR := hw.repeat_bound B R (by linarith)
    have HI := hw.repeat_bound B [i] (by simp; linarith)
    simp only [load_cons, load_nil] at HI
    linarith [hb.hi]

omit hw in
lemma middle (hb : Critical b) (q : ℝ) (h : 1/2 ≤ q) :
    ((1+b)*q + 2*b*(1-q)) * (1-b/2) ≤ b+q := by
  have hx : 0 ≤ b * ((3*b-1)/4 + (3-b)/2*(q-1/2)) :=
    mul_nonneg hb.pos.le (add_nonneg (by linarith [hb.lo])
      (mul_nonneg (by linarith [hb.hi]) (by linarith)))
  linarith

omit hw in
lemma rate_upper {W q d : ℝ} (hb : Critical b) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hW : 0 < W) (hW' : W ≤ 1) (hd : W / 2 ≤ d) :
    rate b q d * W ≤ (1+b)*q + 2*b*(1-q) := by
  unfold rate
  rw [add_mul]
  have hp := hb.pos
  refine add_le_add (mul_le_of_le_one_right (by positivity) hW') ?_
  have he : W / 2 ≤ min (1/2) d := le_min (by linarith) hd
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by linarith : 0 < W/2) he)]
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ b*(1-q) from mul_nonneg hp.le (by linarith))]

omit hw in
lemma rate_lower {W q d : ℝ} (hb : Critical b) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hW : 0 < W) (hW' : W ≤ 1/2) (hd : W ≤ d) :
    rate b q d * W ≤ b+q := by
  unfold rate
  rw [add_mul]
  have hp := hb.pos
  calc
    _ ≤ (1+b)*q + b*(1-q) := by
      refine add_le_add (mul_le_of_le_one_right (by positivity) (by linarith)) ?_
      have he := le_min hW' hd
      rw [div_mul_eq_mul_div, div_le_iff₀ (hW.trans_le he)]
      exact mul_le_mul_of_nonneg_left he (mul_nonneg hp.le (by linarith))
    _ = _ := by ring

/-- For every admissible valuation, every nonexceptional pattern gets
    a charge within its budget. The doubling assumption is needed only
    for loads actually occurring in feasible patterns. -/
lemma Priced.ordinary (hb : Critical b) (j : J) (r : ℝ)
    (hr : ∀ C, load a C ≤ 1 → 0 < M.cap (load a C) →
      r ≤ rate b (M.h j (load a C)) (M.cap (load a C)))
    (hd : ∀ C D, load a C ≤ 1 → load a D ≤ 2*load a C - 1 →
        M.h j (load a D) ≤ 2*M.h j (load a C)-1)
    (B : List I) (hx : load a B ≤ 1) (hsmall : ∀ i ∈ B, w i ≤ 1-b) :
    r * load w B ≤ b + M.h j (load a B) := by
  have hn := load_nn hw.nn B
  have hu := hw.one B hx
  have hq := (M.ok j).nn (load a B)
  have hq' := (M.ok j).le (load a B)
  by_cases he : load w B = 0
  · rw [he, mul_zero]; exact add_nonneg hb.pos.le hq
  have hW : 0 < load w B := lt_of_le_of_ne hn (Ne.symm he)
  have hcap := hw.bound B hx
  have H := hr B hx (hW.trans_le hcap)
  by_cases h : load w B ≤ 1/2
  · exact (mul_le_mul_of_nonneg_right H hn).trans (rate_lower hb hq hq' hW h hcap)
  have hlarge : 1/2 < load a B := by
    by_contra! hle
    linarith [hw.repeat_bound B B (by linarith)]
  have hmid : 1/2 ≤ M.h j (load a B) := by
    have ht := hd B [] hx (by simp; linarith)
    linarith [(M.ok j).nn (load a [])]
  by_cases hmidW : load w B ≤ 1-b/2
  · unfold rate at H
    rw [min_eq_left (by linarith : 1/2 ≤ M.cap (load a B))] at H
    have HR : r ≤ (1+b)*M.h j (load a B)+2*b*(1-M.h j (load a B)) := by linarith
    have HP : 0 ≤ (1+b)*M.h j (load a B)+2*b*(1-M.h j (load a B)) :=
      add_nonneg (mul_nonneg (by linarith [hb.pos]) hq)
        (mul_nonneg (by linarith [hb.pos]) (by linarith))
    exact (mul_le_mul HR hmidW hn HP).trans (middle hb _ hmid)
  obtain ⟨C, hC, hD⟩ := hw.split hb B hx hsmall (lt_of_not_ge hmidW) hlarge
  have hc : load a C ≤ 1 := by linarith
  have he' := hC.trans (hw.bound C hc)
  have HC := hr C hc (by linarith)
  have HU := rate_upper hb ((M.ok j).nn (load a C)) ((M.ok j).le (load a C)) hW hu he'
  have H1 := (mul_le_mul_of_nonneg_right HC hn).trans HU
  have H2 := mul_le_mul_of_nonneg_left (hd B C hx hD) (show 0 ≤ 1-b by linarith [hb.hi])
  have H3 := mul_nonneg (show 0 ≤ 1-2*b by linarith [hb.hi])
    (show 0 ≤ 1-M.h j (load a B) by linarith)
  linarith

end TwoBatch

