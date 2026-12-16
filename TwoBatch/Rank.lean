import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-rank inequality
No measure theory or asymptotic approximation is needed for this part. -/

open Finset Real
noncomputable section
namespace TwoBatch

/-- The parameter is the excess ratio, not the ratio itself. -/
structure Critical (b : ℝ) : Prop where
  lo : 1 / 3 ≤ b
  hi : b ≤ 1 / 2
  eq : b * (2 + log ((1+b) / (2*b))) = 1

variable {b t u : ℝ}
lemma Critical.pos (hb : Critical b) : 0 < b := by linarith [hb.lo]

/-- Remaining area under the truncated reciprocal. -/
def area (b t : ℝ) : ℝ :=
  if t ≤ 1/2 then b * (1 + log (1/(2*t))) else 2*b*(1-t)

lemma area_step (hb : Critical b) (ht : 0 < t) (h : t ≤ u) :
    area b t ≤ area b u + b * (u-t) / min (1/2) t := by
  have hu : 0 < u := ht.trans_le h
  have aux : ∀ v : ℝ, 0 < v →
      b * (1 + log (1/(2*t))) ≤ b * (1 + log (1/(2*v))) + b*(v-t)/t := by
    intro v hv
    have H := Real.log_le_sub_one_of_pos (show 0 < v/t by positivity)
    rw [Real.log_div hv.ne' ht.ne'] at H
    rw [Real.log_div one_ne_zero (by positivity), Real.log_div one_ne_zero (by positivity),
        Real.log_mul (by norm_num) ht.ne', Real.log_mul (by norm_num) hv.ne']
    have hv' : (v-t)/t = v/t-1 := by rw [sub_div, div_self ht.ne']
    rw [mul_div_assoc, hv']
    nlinarith [mul_le_mul_of_nonneg_left H hb.pos.le]
  by_cases h₁ : t ≤ 1/2
  · rw [area, ite_eq_left h₁, min_eq_right h₁]
    by_cases h₂ : u ≤ 1/2
    · rw [area, ite_eq_left h₂]; exact aux u hu
    · rw [area, ite_eq_right h₂]
      have h₃ := aux (1/2) (by norm_num)
      rw [show 2*((1:ℝ)/2) = 1 by norm_num, div_one, Real.log_one, add_zero, mul_one] at h₃
      have h₄ : 2*b*(u-1/2) ≤ b*(u-1/2)/t := by
        rw [le_div_iff₀ ht]
        nlinarith [mul_nonneg (show 0 ≤ b*(u-1/2) by
          exact mul_nonneg hb.pos.le (by linarith)) (show 0 ≤ 1-2*t by linarith)]
      calc
        _ ≤ b + b*(1/2-t)/t := by linarith
        _ ≤ 2*b*(1-u) + b*(u-1/2)/t + b*(1/2-t)/t := by linarith
        _ = _ := by ring
  · rw [area, ite_eq_right h₁, area, ite_eq_right (by linarith : ¬u ≤ 1/2),
        min_eq_left (by linarith : (1:ℝ)/2 ≤ t)]
    exact le_of_eq (by ring)

lemma area_optimal (hb : Critical b) (ht : 0 < t) :
    1 ≤ (1+b)*t + area b t := by
  have h₀ := hb.pos
  by_cases h : t ≤ 1/2
  · rw [area, ite_eq_left h]
    have H := Real.log_le_sub_one_of_pos (show 0 < (1+b)*t/b by positivity)
    rw [Real.log_div (by positivity) h₀.ne', Real.log_mul (by positivity) ht.ne'] at H
    have M := mul_le_mul_of_nonneg_left H h₀.le
    rw [mul_sub b (_ / b), mul_div_cancel₀ _ h₀.ne'] at M
    have C := hb.eq
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) h₀.ne'] at C
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) ht.ne',
        Real.log_one]
    linarith
  · rw [area, ite_eq_right h]
    nlinarith [hb.lo, hb.hi, mul_nonneg (show 0 ≤ 1-b by linarith [hb.hi])
      (show 0 ≤ t-1/2 by linarith)]


theorem critical_exists : ∃ b : ℝ, Critical b := by
  let f (x : ℝ) := x * (2 + log ((1+x) / (2*x)))
  have h : ContinuousOn f (Set.Icc (1/3) (1/2)) := by
    refine continuousOn_id.mul (continuousOn_const.add (ContinuousOn.log
      ((continuousOn_const.add continuousOn_id).div
       (continuousOn_const.mul continuousOn_id) ?_) ?_))
    · intro x hx; have hx' : 0 < x := by linarith [hx.1]
      exact ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hx')
    · intro x hx; have hx' : 0 < x := by linarith [hx.1]
      positivity
  have ha : f (1/3) ≤ 1 := by
    unfold f
    rw [show (1+(1:ℝ)/3)/(2*(1/3))=2 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hc : 1 ≤ f (1/2) := by
    unfold f
    rw [show (1+(1:ℝ)/2)/(2*(1/2))=3/2 by norm_num]
    linarith [Real.log_pos (by norm_num : (1:ℝ)<3/2)]
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ :=
    intermediate_value_Icc (by norm_num : (1:ℝ)/3 ≤ 1/2) h (show (1:ℝ) ∈ Set.Icc (f (1/3)) (f (1/2)) from ⟨ha,hc⟩)
  exact ⟨b, hb1, hb2, hb⟩

/-- Abstract residual-bin prices; extend finite values constantly between
    successive loads. Doubling on feasible loads is imposed separately. -/
structure Price (h : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ h x
  le : ∀ x, h x ≤ 1
  mono : Monotone h
  full : h 1 = 1

/-- Any finite dual mixture of valuations. -/
structure Market (J : Type*) [Fintype J] where
  p : J → ℝ
  nn : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1
  h : J → ℝ → ℝ
  ok : ∀ j, Price (h j)

variable {J : Type*} [Fintype J] (M : Market J)

def Market.cap (x : ℝ) : ℝ := ∑ j, M.p j * M.h j x

@[simp] lemma Market.cap_one : M.cap 1 = 1 := by
  unfold Market.cap
  simp_rw [fun j => (M.ok j).full, mul_one]
  exact M.total

lemma Market.cap_le (x : ℝ) : M.cap x ≤ 1 := by
  rw [← M.total]
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (M.nn j) ((M.ok j).le _)

/-- The price offered at a witness load. -/
def rate (b q d : ℝ) : ℝ := (1+b)*q + b*(1-q) / min (1/2) d

/-- Peel a minimum witness load from a finite set. This is the discrete
    truncated reciprocal estimate, handling ties and zero masses too. -/
lemma rank_sum (hb : Critical b) (z : J → ℝ) (hz : ∀ i, 0 < M.cap (z i))
    (S : Finset J) :
    0 < 1 - ∑ i ∈ S, M.p i * (1-M.h i (z i)) ∧
    area b (1 - ∑ i ∈ S, M.p i * (1-M.h i (z i))) ≤
      ∑ i ∈ S, M.p i * (b*(1-M.h i (z i)) / min (1/2) (M.cap (z i))) := by
  classical
  let δ (i : J) := M.p i * (1-M.h i (z i))
  have dn (i : J) : 0 ≤ δ i := mul_nonneg (M.nn i) (sub_nonneg.mpr ((M.ok i).le _))
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := S.exists_min_image z hS
      have H : M.cap (z i) ≤ 1 - ∑ j ∈ S, δ j := by
        rw [le_sub_iff_add_le, ← M.total]
        have HH : ∑ j ∈ S, δ j ≤ ∑ j, M.p j * (1-M.h j (z i)) := by
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
            (fun j _ _ => mul_nonneg (M.nn j) (sub_nonneg.mpr ((M.ok j).le _))))
          exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (sub_le_sub_left ((M.ok j).mono (hmin j hj)) 1) (M.nn j)
        refine (add_le_add_right HH _).trans ?_
        unfold Market.cap
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j _; exact le_of_eq (by ring)
      let t := 1 - ∑ j ∈ S, δ j
      let u := 1 - ∑ j ∈ S.erase i, δ j
      have ht : 0 < t := lt_of_lt_of_le (hz i) H
      have hu : u-t = δ i := by
        unfold u t
        linarith only [Finset.add_sum_erase S δ hi]
      refine ⟨ht, ?_⟩
      conv_rhs => rw [← Finset.add_sum_erase S _ hi]
      have HS := area_step hb ht (show t ≤ u by linarith [dn i])
      refine HS.trans ?_
      · rw [add_comm]
        apply add_le_add _ (ih _ (erase_ssubset hi)).2
        rw [hu]
        calc
          _ ≤ b * δ i / min (1/2) (M.cap (z i)) :=
            div_le_div_of_nonneg_left (mul_nonneg hb.pos.le (dn i))
              (lt_min (by norm_num) (hz i)) (min_le_min_left _ H)
          _ = _ := by unfold δ; ring
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp [area]; norm_num

theorem rank_inequality (hb : Critical b) (z : J → ℝ) (hz : ∀ i, 0 < M.cap (z i)) :
    1 ≤ ∑ j, M.p j * rate b (M.h j (z j)) (M.cap (z j)) := by
  obtain ⟨ht, hs⟩ := rank_sum M hb z hz univ
  refine (area_optimal hb ht).trans ?_
  have hmass : 1 - ∑ i, M.p i * (1-M.h i (z i)) = ∑ i, M.p i * M.h i (z i) := by
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, M.total]; ring
  refine (add_le_add_right hs _).trans ?_
  rw [hmass, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => le_of_eq (by unfold rate; ring)

/-- Simultaneous coefficients, of mean exactly one, valid on an arbitrary
    finite collection of pattern loads. -/
theorem balanced_rates (hb : Critical b) (Z : Finset ℝ) :
    ∃ r : J → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, M.p i * r i) = 1 ∧
      ∀ i, ∀ x ∈ Z, 0 < M.cap x → r i ≤ rate b (M.h i x) (M.cap x) := by
  classical
  let T := (insert (1:ℝ) Z).filter (fun x => 0 < M.cap x)
  have ht : T.Nonempty := ⟨1, by simp [T]⟩
  let F (i : J) (x : ℝ) := rate b (M.h i x) (M.cap x)
  choose z hz hm using fun i => exists_min_image T (F i) ht
  have hc : ∀ i, 0 < M.cap (z i) := fun i => (mem_filter.mp (hz i)).2
  let s := ∑ i, M.p i * F i (z i)
  have hs : 1 ≤ s := rank_inequality M hb z hc
  have hp : 0 < s := by linarith
  have hf (i : J) : 0 ≤ F i (z i) := by
    unfold F rate
    exact add_nonneg (mul_nonneg (by linarith [hb.pos]) ((M.ok i).nn _))
      (div_nonneg (mul_nonneg hb.pos.le (sub_nonneg.mpr ((M.ok i).le _)))
       (le_min (by norm_num) (hc i).le))
  refine ⟨fun i => F i (z i)/s, fun i => div_nonneg (hf i) hp.le, ?_, ?_⟩
  · simp_rw [← mul_div_assoc, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv]; exact div_self hp.ne'
  · intro i x hx hx'
    exact (div_le_self (hf i) hs).trans (hm i x
      (mem_filter.mpr ⟨mem_insert_of_mem hx, hx'⟩))

end TwoBatch

