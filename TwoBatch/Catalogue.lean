import TwoBatch.Integral
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! # Removing the catalogue hypothesis -/

open Finset
noncomputable section
namespace TwoBatch

variable {I G : Type} {a : I → ℝ} {c : G → ℝ}
  {L : List I} {N : List G} {b : ℝ} {n m : ℕ}

abbrev Pad (I : Type) (n : ℕ) := List.Vector (Option I) n

def catalogue (a : I → ℝ) (n : ℕ) (v : Pad I n) : List I :=
  fit a 0 (v.1.filterMap id)

lemma decode_pad (C : List I) (d : ℕ) :
    (C.map some ++ List.replicate d (none : Option I)).filterMap id = C := by
  induction C with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ]
      exact ih
  | cons i C ih => simp

/-- At most n entries can fit, regardless of type frequencies. -/
lemma feasible_length (hn : ∀ i, 1 ≤ n*a i) (C : List I) (hC : load a C ≤ 1) :
    C.length ≤ n := by
  have H (U : List I) : (U.length : ℝ) ≤ n * load a U := by
    induction U with
    | nil => simp
    | cons i U ih =>
      rw [load_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [hn i]
  have h : (C.length : ℝ) ≤ (n:ℝ) := by
    linarith [H C,mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast h

lemma catalogue_ok (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (hn : ∀ i, 1 ≤ n*a i) :
    Catalogue a (catalogue a n) := by
  refine ⟨ha,?_,?_⟩
  · intro v
    unfold catalogue fit
    split <;> simp_all
  · intro C hC
    have hc := feasible_length hn C hC
    refine Or.inr ⟨⟨C.map some ++ List.replicate (n-C.length) none, ?_⟩,?_⟩
    · simp [Nat.add_sub_of_le hc]
    · change fit a 0 ((C.map some ++ List.replicate (n-C.length) none).filterMap id) = C
      rw [decode_pad];simp [fit,hC]

lemma pad_card [Fintype I] (n : ℕ) :
    Fintype.card (Pad I n) = (Fintype.card I + 1)^n := by
  unfold Pad
  rw [card_vector,Fintype.card_option]

def patterns (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  ((Fintype.card I:ℝ)+1)^n

lemma pad_card_real [Fintype I] (n : ℕ) :
    (Fintype.card (Pad I n) : ℝ) = patterns I n := by
  rw [pad_card]; simp [patterns]

/-- Uniform two-batch integral guarantee. No supplied catalogue or
    size-frequency condition is needed; n and m merely bound the reciprocal
    of the smallest presentable item size in each respective type space. -/
theorem finite_type_two_batch [Fintype I] (hb : Critical b) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hn : ∀ i, 1 ≤ n*a i) (L : List I) :
    ∃ x : Pad I n → ℕ, Covers (catalogue a n) L x ∧
      ∀ (G : Type) [Fintype G] (c : G → ℝ) (m : ℕ), (∀ i, 0 < c i ∧ c i ≤ 1) →
        (∀ i, 1 ≤ m*c i) →
        ∀ (N : List G) (o : Offline a c L N),
          ∃ y : Option (Pad I n) × Pad G m → ℕ,
            Covers (column a c (catalogue a n) (catalogue c m)) N y ∧
            integralCost x y ≤ (1+b)*o.bins.length +
              patterns I n + patterns G m + patterns I n*patterns G m := by
  obtain ⟨x,hx,hs⟩ := integral_two_batch hb (catalogue_ok ha hn) L
  refine ⟨x,hx,?_⟩
  intro G fg c m hc hm N o
  obtain ⟨y,hy,hcost⟩ := hs G (Pad G m) c (catalogue c m) (catalogue_ok hc hm) N o
  rw [pad_card_real,pad_card_real] at hcost
  exact ⟨y,hy,hcost⟩

end TwoBatch

