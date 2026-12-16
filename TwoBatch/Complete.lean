import TwoBatch.Residual

/-! # A feasible second-stage packing for every continuation -/

open Finset
noncomputable section
namespace TwoBatch

variable {I P G R : Type} {a : I → ℝ} {c : G → ℝ} {B : P → List I}
  {D : R → List G} {L : List I} {N : List G} {b : ℝ}

def slot (a : I → ℝ) (B : P → List I) : Option P → ℝ
  | none => 0
  | some k => load a (B k)

/-- None: fresh bins. Some k: residual space in first pattern k. -/
def column (a : I → ℝ) (c : G → ℝ) (B : P → List I) (D : R → List G)
    (u : Option P × R) := fit c (slot a B u.1) (D u.2)

variable [Fintype P]
def budget (x : P → ℝ) (K : ℝ) : Option P → ℝ
  | none => K - ∑ k, x k
  | some k => x k

def indicator {J : Type} (j i : J) : ℝ := by
  classical
  exact if i = j then 1 else 0

def mass {J T : Type} [Fintype T] (j : T → J) (p : T → ℝ) (i : J) :=
  ∑ t, p t * indicator (j t) i

lemma mass_nn {J T : Type} [Fintype T] (j : T → J) {p : T → ℝ} (hp : ∀ t, 0 ≤ p t)
    (i : J) : 0 ≤ mass j p i := by
  apply sum_nonneg
  intro t _
  apply mul_nonneg (hp t)
  unfold indicator; split <;> norm_num

lemma mass_sum {J T : Type} [Fintype J] [Fintype T] (j : T → J) (p : T → ℝ)
    (F : J → ℝ) : ∑ i, mass j p i * F i = ∑ t, p t * F (j t) := by
  classical
  unfold mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [indicator, mul_ite, ite_mul]

variable [Fintype R]

omit [Fintype P] [Fintype R] in
lemma fresh_bound (dc : Catalogue c D) (w : G → ℝ) (v : Option P → ℝ)
    (hval : ∀ u, load w (column a c B D u) ≤ v u.1) (k : R) :
    load w (D k) ≤ v none := by
  simpa [column,slot,fit,dc.sound k] using hval (none,k)

lemma completion_price (bc : Catalogue a B) (dc : Catalogue c D)
    (x : P → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hr : ∀ j : Test a L, (∑ k, j.h (load a (B k))*x k) ≤ j.cost b)
    (o : Offline a c L N) (w : G → ℝ) (v : Option P → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    (hval : ∀ u, load w (column a c B D u) ≤ v u.1) :
    load w N ≤ ∑ j, v j * budget x ((1+b)*o.bins.length) j := by
  have H := fresh_bound dc w v hval
  rw [Fintype.sum_option]
  simp only [budget]
  by_cases h0 : v none = 0
  · have hs : ∀ i, w i ≤ 0 := by
      intro i
      rcases dc.all [i] (by simpa using (dc.size i).2) with ha | ⟨k,hk⟩
      · simp at ha
      · simpa [hk,h0] using H k
    have hu : load w N ≤ 0 := by
      clear o
      induction N with
      | nil => simp
      | cons i N ih => rw [load_cons]; linarith [hs i]
    rw [h0,zero_mul,zero_add]
    exact hu.trans (sum_nonneg fun k _ => mul_nonneg (hv _) (hx k))
  have hm := lt_of_le_of_ne (hv none) (Ne.symm h0)
  let t := o.test bc.size dc w hm H
  have bound : v none * (∑ k, x k) - ∑ k, v (some k)*x k ≤
      v none * ∑ k, t.h (load a (B k))*x k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply sum_le_sum
    intro k _
    have hu : val c w D (load a (B k)) ≤ v (some k) :=
      val_le (hv _) (fun d => hval (some k,d))
    change _ ≤ v none * (residual c w D (v none) (load a (B k)) * x k)
    rw [← mul_assoc, residual, mul_sub, mul_div_cancel₀ _ h0]
    linarith [mul_le_mul_of_nonneg_right hu (hx k)]
  have hs := bound.trans (mul_le_mul_of_nonneg_left (hr t) hm.le)
  have hc : v none * t.cost b + load w N ≤ v none * ((1+b)*o.bins.length) :=
    o.cost_le bc.size dc w hm H b
  linarith

/-- Slot counts cover the entire second batch and satisfy each separate
    budget. In particular old bins are not charged twice. -/
def Completion (a : I → ℝ) (c : G → ℝ) (B : P → List I) (D : R → List G)
    (x : P → ℝ) (N : List G) (K : ℝ) (y : Option P × R → ℝ) : Prop :=
  (∀ u, 0 ≤ y u) ∧
  (∀ w : G → ℝ, (∀ i, 0 ≤ w i) →
    load w N ≤ ∑ u, load w (column a c B D u)*y u) ∧
  ∀ j, (∑ u, indicator j u.1*y u) ≤ budget x K j

theorem completion_exists (bc : Catalogue a B) (dc : Catalogue c D)
    (x : P → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hr : ∀ j : Test a L, (∑ k, j.h (load a (B k))*x k) ≤ j.cost b)
    (o : Offline a c L N) :
    ∃ y, Completion a c B D x N ((1+b)*o.bins.length) y := by
  refine cover_feasible (column a c B D) N (fun j u => indicator j u.1)
    (budget x ((1+b)*o.bins.length)) ?_ ?_
  · intro u
    refine ⟨u.1,by simp [indicator],?_⟩
    intro k; unfold indicator; split <;> norm_num
  · intro T ft j p w hp _ hval
    rw [← mass_sum j p]
    exact completion_price bc dc x hx hr o w (mass j p) (mass_nn j hp) hval

/-- Fractional version of the two-batch theorem. The existential first
    plan precedes the universal second types, sizes, counts and benchmark. -/
theorem fractional_two_batch (hb : Critical b) (bc : Catalogue a B) (L : List I) :
    ∃ x : P → ℝ, (∀ k, 0 ≤ x k) ∧
      (∀ w : I → ℝ, (∀ i, 0 ≤ w i) → load w L ≤ ∑ k, load w (B k)*x k) ∧
      ∀ (G R : Type) [Fintype R] (c : G → ℝ) (D : R → List G), Catalogue c D →
        ∀ (N : List G) (o : Offline a c L N),
          ∃ y, Completion a c B D x N ((1+b)*o.bins.length) y := by
  obtain ⟨x,hx,hw,hr⟩ := robust_plan hb bc L
  exact ⟨x,hx,hw,fun _ _ _ _ _ dc _ o => completion_exists bc dc x hx hr o⟩

end TwoBatch

