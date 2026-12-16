import TwoBatch.Dual

/-! # A bounded version of the theorem of alternatives

Eliminate coordinates in reverse. The largest possible choice of a
coordinate is the infimum of all current upper bounds. The row set is a
cone and is allowed to be infinite. -/

open Finset
noncomputable section
namespace TwoBatch

variable {P : Type*}

/-- Closed under nonnegative linear combinations; every coordinate has a cap. -/
structure RowCone (C : (P → ℝ) → ℝ → Prop) : Prop where
  combine : ∀ a b d e, C a b → C d e → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    C (fun k => u*a k+v*d k) (u*b+v*e)
  bounded : ∀ i, ∃ a b, C a b ∧ 0 < a i ∧ ∀ k, k ≠ i → a k = 0

lemma RowCone.extend {C : (P → ℝ) → ℝ → Prop} (hc : RowCone C)
    (h0 : ∀ a b, C a b → (∀ k, 0 ≤ a k) → 0 ≤ b) (S : Finset P) :
    ∃ x : P → ℝ, (∀ k, 0 ≤ x k) ∧
       ∀ a b, C a b → (∀ k ∉ S, 0 ≤ a k) → ∑ k ∈ S, a k*x k ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun a b ha h => by
      simpa using h0 a b ha (fun k => h k (by simp))⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx,hs⟩ := ih
    let T (a : P → ℝ) := ∑ k ∈ S, a k*x k
    let ok (a : P → ℝ) := ∀ k ∉ insert i S, 0 ≤ a k
    let U : Set ℝ := {r | ∃ a b, C a b ∧ ok a ∧ 0 < a i ∧ r = (b-T a)/a i}
    have hu : U.Nonempty := by
      obtain ⟨a,b,ha,hp,hz⟩ := hc.bounded i
      exact ⟨_, a,b,ha,(fun k hk => (hz k (by
        intro he; subst k; simp at hk)).ge),hp,rfl⟩
    have H (a : P → ℝ) (b : ℝ) (ha : C a b) (hk : ok a) (hp : 0 ≤ a i) :
        T a ≤ b := by
      apply hs a b ha
      intro k h
      by_cases he : k = i
      · simpa [he] using hp
      · exact hk k (by simp [he,h])
    have hn : ∀ r ∈ U, 0 ≤ r := by
      rintro r ⟨a,b,ha,hk,hp,rfl⟩
      exact div_nonneg (sub_nonneg.mpr (H a b ha hk hp.le)) hp.le
    have hr : 0 ≤ sInf U := le_csInf hu hn
    let y (k : P) := if k = i then sInf U else x k
    refine ⟨y, ?_, ?_⟩
    · intro k; unfold y; split <;> first | exact hr | exact hx k
    intro a b ha hk
    have hsum : ∑ k ∈ S, a k*y k = T a := by
      apply sum_congr rfl
      intro k hm
      have hne : k ≠ i := fun e => hi (e ▸ hm)
      simp [y,hne]
    rw [sum_insert hi, hsum, show y i = sInf U by simp [y]]
    rcases lt_trichotomy (a i) 0 with hneg|hz|hpos
    · have hlow : (b - T a)/a i ≤ sInf U := by
        apply le_csInf hu
        rintro r ⟨d,e,hd,hdok,hpd,rfl⟩
        have hcomb := hc.combine a b d e ha hd (d i) (-(a i)) hpd.le (by linarith)
        have hfull := hs _ _ hcomb (by
          intro k hh
          by_cases h : k = i
          · rw [h]; exact ge_of_eq (by ring)
          · have hm : k ∉ insert i S := by simp [h,hh]
            exact add_nonneg (mul_nonneg hpd.le (hk _ hm))
              (mul_nonneg (by linarith) (hdok _ hm)))
        have hlin : ∑ k ∈ S, (d i * a k + -a i * d k) * x k =
            d i*T a + -a i*T d := by
          unfold T
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
        rw [hlin] at hfull
        rw [div_le_iff_of_neg hneg, div_mul_eq_mul_div, div_le_iff₀ hpd]
        linarith
      rw [div_le_iff_of_neg hneg] at hlow
      linarith
    · rw [hz, zero_mul, zero_add]
      exact H a b ha hk hz.ge
    · have H' := csInf_le (show BddBelow U from ⟨0,hn⟩)
        (show (b - T a)/a i ∈ U from ⟨a,b,ha,hk,hpos,rfl⟩)
      rw [le_div_iff₀ hpos] at H'
      linarith

theorem RowCone.feasible [Fintype P] {C : (P → ℝ) → ℝ → Prop} (hc : RowCone C)
    (h0 : ∀ a b, C a b → (∀ k, 0 ≤ a k) → 0 ≤ b) :
    ∃ x : P → ℝ, (∀ k, 0 ≤ x k) ∧ ∀ a b, C a b → ∑ k, a k*x k ≤ b := by
  obtain ⟨x,hx,hs⟩ := hc.extend h0 univ
  exact ⟨x,hx,fun a b ha => hs a b ha (by simp)⟩

end TwoBatch

