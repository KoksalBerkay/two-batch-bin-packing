import TwoBatch.Alternate

/-! # A pattern-covering LP with an arbitrary family of budgets -/

open Finset
noncomputable section
namespace TwoBatch

variable {I P J : Type*}

lemma load_linear (u v : ℝ) (f g : I → ℝ) (L : List I) :
    load (fun i => u*f i + v*g i) L = u*load f L + v*load g L := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [load_cons,ih]; ring

/-- All linear combinations of budget inequalities and item demands.
A finite family of multipliers is represented by an arbitrary finite type. -/
def CoverRows (B : P → List I) (L : List I) (A : J → P → ℝ) (D : J → ℝ)
    (a : P → ℝ) (b : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (j : T → J) (p : T → ℝ) (w : I → ℝ),
    (∀ t, 0 ≤ p t) ∧ (∀ i, 0 ≤ w i) ∧
    (∀ k, a k ≤ (∑ t, p t * A (j t) k) - load w (B k)) ∧
    b = (∑ t, p t * D (j t)) - load w L

@[simp] lemma load_zero (B : List I) : load (fun _ => 0) B = 0 := by
  induction B <;> simp_all

lemma mix_sum {S T : Type} [Fintype S] [Fintype T] (j : S → J) (k : T → J)
    (p : S → ℝ) (q : T → ℝ) (u v : ℝ) (F : J → ℝ) :
    (∑ t : S ⊕ T, Sum.elim (fun s => u*p s) (fun t => v*q t) t * F (Sum.elim j k t)) =
      u*(∑ s, p s*F (j s)) + v*(∑ t, q t*F (k t)) := by
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp [mul_assoc]

lemma cover_cone (B : P → List I) (L : List I) (A : J → P → ℝ) (D : J → ℝ)
    (hb : ∀ i, ∃ j, 0 < A j i ∧ ∀ k, 0 ≤ A j k) : RowCone (CoverRows B L A D) := by
  classical
  constructor
  · rintro a b d e ⟨S,fs,j,p,w,hp,hw,ha,rfl⟩ ⟨T,ft,k,q,z,hq,hz,hd,rfl⟩ u v hu hv
    refine ⟨S ⊕ T, inferInstance, Sum.elim j k,
      Sum.elim (fun s => u*p s) (fun t => v*q t), fun i => u*w i+v*z i,
      ?_,fun i => add_nonneg (mul_nonneg hu (hw i)) (mul_nonneg hv (hz i)),?_,?_⟩
    · rintro (s|t)
      · exact mul_nonneg hu (hp s)
      · exact mul_nonneg hv (hq t)
    · intro l
      change u*a l + v*d l ≤ _
      rw [mix_sum j k p q u v (fun t => A t l), load_linear]
      linarith [mul_le_mul_of_nonneg_left (ha l) hu, mul_le_mul_of_nonneg_left (hd l) hv]
    · rw [mix_sum j k p q u v D, load_linear]; ring
  · intro i
    obtain ⟨j,hj,hpos⟩ := hb i
    refine ⟨fun k => if k = i then A j i else 0, D j, ?_, by simpa using hj,
      fun k h => by simp [h]⟩
    refine ⟨Unit, inferInstance, fun _ => j, fun _ => 1, fun _ => 0,
      fun _ => zero_le_one,fun _ => le_rfl, ?_, by simp⟩
    intro k
    by_cases h : k = i
    · simp [h]
    · simpa [h] using hpos k

/-- A nonnegative fractional plan covers the items (tested by all nonnegative
weights) and meets every budget, even if J is infinite. -/
theorem cover_feasible [Fintype P]
    (B : P → List I) (L : List I) (A : J → P → ℝ) (D : J → ℝ)
    (hb : ∀ i, ∃ j, 0 < A j i ∧ ∀ k, 0 ≤ A j k)
    (hd : ∀ (T : Type) [Fintype T] (j : T → J) (p : T → ℝ) (w : I → ℝ),
      (∀ t, 0 ≤ p t) → (∀ i, 0 ≤ w i) →
      (∀ k, load w (B k) ≤ ∑ t, p t * A (j t) k) →
      load w L ≤ ∑ t, p t * D (j t)) :
    ∃ x : P → ℝ, (∀ k, 0 ≤ x k) ∧
      (∀ w : I → ℝ, (∀ i, 0 ≤ w i) → load w L ≤ ∑ k, load w (B k)*x k) ∧
      ∀ j, (∑ k, A j k*x k) ≤ D j := by
  have H0 : ∀ a b, CoverRows B L A D a b → (∀ k, 0 ≤ a k) → 0 ≤ b := by
    rintro a b ⟨T,ft,j,p,w,hp,hw,ha,rfl⟩ h
    exact sub_nonneg.mpr (hd T j p w hp hw (fun k => sub_nonneg.mp ((h k).trans (ha k))))
  obtain ⟨x,hx,hs⟩ := (cover_cone B L A D hb).feasible H0
  refine ⟨x,hx,?_,?_⟩
  · intro w hw
    have hu := hs (fun k => -load w (B k)) (-load w L)
      ⟨Empty,inferInstance,Empty.elim,fun _ => 0,w,fun _ => le_rfl,hw,by simp,by simp⟩
    simpa only [neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] using hu
  · intro j
    exact hs (A j) (D j)
      ⟨Unit,inferInstance,fun _ => j,fun _ => 1,fun _ => 0,
      fun _ => zero_le_one,fun _ => le_rfl,by simp,by simp⟩

end TwoBatch

