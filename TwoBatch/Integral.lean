import TwoBatch.Complete

/-! # Integral pattern counts and their cost
Unused positions are free. Overflow in an old row opens that many
fresh bins for the second batch without moving any first item. -/

open Finset
noncomputable section
namespace TwoBatch

variable {I P G R : Type} {a : I → ℝ} {c : G → ℝ} {B : P → List I}
  {D : R → List G} {L : List I} {N : List G} {b : ℝ}

def Covers [Fintype P] (B : P → List I) (L : List I) (x : P → ℕ) : Prop :=
  ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → load w L ≤ ∑ k, load w (B k)*(x k:ℝ)

def roundUp (x : P → ℝ) (k : P) := ⌈x k⌉₊

lemma covers_round [Fintype P] (x : P → ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → load w L ≤ ∑ k, load w (B k)*x k) :
    Covers B L (roundUp x) := by
  intro w hw
  exact (h w hw).trans (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) (load_nn hw _))

lemma round_sum [Fintype P] (x : P → ℝ) (hx : ∀ k, 0 ≤ x k) :
    (∑ k, (roundUp x k : ℝ)) ≤ (∑ k, x k) + Fintype.card P := by
  calc
    _ ≤ ∑ k, (x k + 1) :=
      sum_le_sum fun k _ => (Nat.ceil_lt_add_one (hx k)).le
    _ = _ := by simp [sum_add_distrib]

variable [Fintype P] [Fintype R]

def slots (y : Option P × R → ℕ) (j : Option P) : ℝ :=
  ∑ r, (y (j,r) : ℝ)

def integralCost (x : P → ℕ) (y : Option P × R → ℕ) : ℝ :=
  (∑ k, (x k : ℝ)) + slots y none + ∑ k, max 0 (slots y (some k) - (x k : ℝ))

lemma row_bound {x : P → ℝ} {K : ℝ} {y : Option P × R → ℝ}
    (hy : Completion a c B D x N K y) (j : Option P) :
    slots (roundUp y) j ≤ budget x K j + Fintype.card R := by
  have H := hy.2.2 j
  rw [Fintype.sum_prod_type, Finset.sum_comm] at H
  have hsum : (∑ r, y (j,r)) ≤ budget x K j := by
    refine le_trans (le_of_eq ?_) H
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single j]
    · simp [indicator]
    · intro k _ hne; simp [indicator,hne]
    · simp
  exact (round_sum (fun r => y (j,r)) (fun r => hy.1 _)).trans (add_le_add_left hsum _)

lemma total_bound {x : P → ℝ} {K : ℝ} {y : Option P × R → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : Completion a c B D x N K y) :
    integralCost (roundUp x) (roundUp y) ≤
      K + (Fintype.card P : ℝ) + Fintype.card R + (Fintype.card P : ℝ)*Fintype.card R := by
  have hfirst := round_sum x hx
  have hn := row_bound hy none
  rw [budget] at hn
  have hover : (∑ k, max 0 (slots (roundUp y) (some k) - (roundUp x k : ℝ))) ≤
      (Fintype.card P : ℝ)*Fintype.card R := by
    calc
      _ ≤ ∑ _k : P, (Fintype.card R : ℝ) := by
        apply sum_le_sum
        intro k _
        refine max_le (by positivity) ?_
        have H := row_bound hy (some k)
        rw [budget] at H
        unfold roundUp at *
        linarith [Nat.le_ceil (x k)]
      _ = _ := by simp
  unfold integralCost
  linarith

/-- After rounding, one integer first-stage plan covers the items.
For every possible second batch there are integer second pattern counts;
fresh bins and all overflow are explicitly included in integralCost.
The error depends on catalogue cardinalities, not item counts. -/
theorem integral_two_batch (hb : Critical b) (bc : Catalogue a B) (L : List I) :
    ∃ x : P → ℕ, Covers B L x ∧
      ∀ (G R : Type) [Fintype R] (c : G → ℝ) (D : R → List G), Catalogue c D →
        ∀ (N : List G) (o : Offline a c L N),
          ∃ y : Option P × R → ℕ, Covers (column a c B D) N y ∧
            integralCost x y ≤ (1+b)*o.bins.length + (Fintype.card P : ℝ) +
              Fintype.card R + (Fintype.card P : ℝ)*Fintype.card R := by
  obtain ⟨x,hx,hw,hc⟩ := fractional_two_batch hb bc L
  refine ⟨roundUp x,covers_round x hw,?_⟩
  intro G R fr c D dc N o
  obtain ⟨y,hy⟩ := hc G R c D dc N o
  exact ⟨roundUp y,covers_round y hy.2.1,total_bound hx hy⟩

end TwoBatch

