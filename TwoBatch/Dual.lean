import TwoBatch.Split

/-! # Dual certificate for any finite system of packing tests
No assumption that different tests use the same offline packing. -/

open Finset
noncomputable section
namespace TwoBatch

variable {I J : Type*} [Fintype J] {b : ℝ} {a w : I → ℝ} {M : Market J}

def charge (a w : I → ℝ) (M : Market J) (b : ℝ) (r : J → ℝ) (j : J) (i : I) : ℝ :=
  if w i ≤ 1-b then r j * w i else M.h j (a i) + b - r j * (1-w i)

lemma load_mem_le (hw : ∀ i, 0 ≤ w i) {B : List I} {i : I} (hi : i ∈ B) :
    w i ≤ load w B := by
  induction B with
  | nil => simp at hi
  | cons k B ih =>
    rw [load_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_add_of_nonneg_right (load_nn hw _)
    · exact le_add_of_nonneg_of_le (hw _) (ih h)

lemma Priced.averaged (hw : Priced a w M) (b : ℝ) (r : J → ℝ)
    (ht : ∑ j, M.p j * r j = 1) (i : I) :
    w i ≤ ∑ j, M.p j * charge a w M b r j i := by
  by_cases h : w i ≤ 1-b
  · simp only [charge, ite_eq_left h, ← mul_assoc, ← Finset.sum_mul, ht, one_mul, le_refl]
  · have hs : w i ≤ M.cap (a i) := by
      simpa using hw.bound [i] (by simpa using (hw.size i).2)
    simp only [charge, ite_eq_right h, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_one]
    have hmul : ∑ j, M.p j * (r j * w i) = w i := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, ht, one_mul]
    unfold Market.cap at hs
    rw [← Finset.sum_mul, M.total, ht, hmul]
    linarith

lemma Priced.bin (hw : Priced a w M) (hb : Critical b) (j : J)
    (r : J → ℝ) (hp : 0 ≤ r j)
    (hr : ∀ C, load a C ≤ 1 → 0 < M.cap (load a C) →
      r j ≤ rate b (M.h j (load a C)) (M.cap (load a C)))
    (hd : ∀ C D, load a C ≤ 1 → load a D ≤ 2*load a C - 1 →
        M.h j (load a D) ≤ 2*M.h j (load a C)-1)
    (B : List I) (hx : load a B ≤ 1) :
    load (charge a w M b r j) B ≤ b + M.h j (load a B) := by
  by_cases h : ∀ i ∈ B, w i ≤ 1-b
  · rw [load_congr (f := charge a w M b r j) (g := fun i => r j * w i) (fun i hi => ite_eq_left (h i hi)),
        load_const_mul]
    exact hw.ordinary hb j (r j) hr hd B hx h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨L,R,hB⟩ := List.append_of_mem hi
  have H := hw.one B hx
  rw [hB, load_add, load_cons] at H
  have hrem : ∀ k ∈ L++R, w k ≤ 1-b := by
    intro k hk
    have Hk := load_mem_le hw.nn hk
    rw [load_add] at Hk
    linarith [hb.hi]
  have hc : load (charge a w M b r j) (L++R) = r j * (load w L + load w R) := by
    rw [load_congr (f := charge a w M b r j) (g := fun i => r j * w i) (fun k hk => ite_eq_left (hrem k hk)),
        load_const_mul, load_add]
  rw [load_add] at hc
  have hm := (M.ok j).mono (load_mem_le (fun k => (hw.size k).1.le) hi)
  have heq : charge a w M b r j i = M.h j (a i) + b - r j * (1-w i) :=
    ite_eq_right (not_le_of_gt he)
  rw [hB] at hm
  rw [hB, load_add, load_cons, heq]
  linarith [mul_le_mul_of_nonneg_left H hp]

lemma load_perm {A B : List I} (h : A.Perm B) (f : I → ℝ) :
    load f A = load f B := (h.map f).sum_eq

lemma charge_sum (f : I → ℝ) (g : List I → ℝ) (Q : List (List I))
    (h : ∀ B ∈ Q, load f B ≤ g B) : load f Q.flatten ≤ load g Q := by
  induction Q with
  | nil => simp
  | cons B Q ih =>
    rw [List.flatten_cons, load_add, load_cons]
    exact add_le_add (h B (by simp)) (ih fun C hc => h C (by simp [hc]))

lemma averaged_sum (w : I → ℝ) (p : J → ℝ) (c : J → I → ℝ)
    (he : ∀ i, w i ≤ ∑ j, p j * c j i) (L : List I) :
    load w L ≤ ∑ j, p j * load (c j) L := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp_rw [load_cons,mul_add,Finset.sum_add_distrib]
    exact add_le_add (he i) ih

/-- All feasible loads are contained in the finite palette Z. The doubling
condition is required only on feasible patterns. Tests can use arbitrary,
different exact packings of one input list. -/
theorem dual_certificate (hb : Critical b) (hw : Priced a w M)
    (Z : Finset ℝ) (hZ : ∀ C, load a C ≤ 1 → load a C ∈ Z)
    (hd : ∀ j C D, load a C ≤ 1 → load a D ≤ 2*load a C - 1 →
        M.h j (load a D) ≤ 2*M.h j (load a C)-1)
    (L : List I) (Q : J → List (List I))
    (hex : ∀ j, (Q j).flatten.Perm L)
    (hQ : ∀ j B, B ∈ Q j → load a B ≤ 1) :
    load w L ≤ ∑ j, M.p j * load (fun B => b + M.h j (load a B)) (Q j) := by
  obtain ⟨r,hp,ht,hr⟩ := balanced_rates M hb Z
  refine (averaged_sum _ _ _ (hw.averaged b r ht) L).trans ?_
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (M.nn j)
  rw [← load_perm (hex j)]
  apply charge_sum
  intro B hB
  exact hw.bin hb j r (hp j) (fun C hc => hr j _ (hZ C hc)) (hd j) B (hQ j B hB)

end TwoBatch

