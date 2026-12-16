import TwoBatch.Cover

/-! # A single fractional plan before the second batch is known -/

open Finset
noncomputable section
namespace TwoBatch

variable {I P : Type*} {a : I → ℝ} {L : List I} {b : ℝ}

/-- The whole first-batch pattern catalogue. Each feasible nonempty list
has a representative. Distinct orderings are harmless. -/
structure Catalogue (a : I → ℝ) (B : P → List I) : Prop where
  size : ∀ i, 0 < a i ∧ a i ≤ 1
  sound : ∀ k, load a (B k) ≤ 1
  all : ∀ C, load a C ≤ 1 → C = [] ∨ ∃ k, B k = C

/-- A residual valuation tested against one offline partition. -/
structure Test (a : I → ℝ) (L : List I) where
  h : ℝ → ℝ
  price : Price h
  twice : ∀ C D, load a C ≤ 1 → load a D ≤ 2*load a C-1 →
    h (load a D) ≤ 2*h (load a C)-1
  Q : List (List I)
  exactQ : Q.flatten.Perm L
  valid : ∀ B ∈ Q, load a B ≤ 1

def Test.cost (b : ℝ) (t : Test a L) : ℝ :=
  load (fun B => b+t.h (load a B)) t.Q

def emptyTest (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (L : List I) : Test a L where
  h := fun _ => 1
  price := ⟨fun _ => zero_le_one,fun _ => le_rfl,monotone_const,rfl⟩
  twice := by intros; norm_num
  Q := L.map fun i => [i]
  exactQ := by
    induction L with
    | nil => exact List.Perm.refl _
    | cons i L ih => simpa only [List.map_cons, List.flatten_cons,List.cons_append,List.nil_append] using List.Perm.cons i ih
  valid := by
    intro B hB
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hB
    simpa using (ha i).2

variable {B : P → List I} [Fintype P]
lemma scaled_certificate (hb : Critical b) (hc : Catalogue a B) (L : List I)
    (T : Type) [Fintype T] (j : T → Test a L) (p : T → ℝ) (w : I → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hw : ∀ i, 0 ≤ w i)
    (hB : ∀ k, load w (B k) ≤ ∑ t, p t * (j t).h (load a (B k))) :
    load w L ≤ ∑ t, p t * (j t).cost b := by
  classical
  let m := ∑ t, p t
  have hm : 0 ≤ m := Finset.sum_nonneg fun t _ => hp t
  by_cases h0 : m = 0
  · have hzero : ∀ t, p t = 0 := by
      intro t
      have h := Finset.single_le_sum (f := p) (fun u _ => hp u) (mem_univ t)
      exact le_antisymm (h.trans h0.le) (hp t)
    have hw0 : w = fun _ => 0 := by
      funext i
      rcases hc.all [i] (by simpa using (hc.size i).2) with h|⟨k,hk⟩
      · simp at h
      · have ht := hB k
        simp [hk,hzero] at ht
        exact le_antisymm ht (hw i)
    simp [hw0,hzero]
  have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
  let M : Market T :=
    { p := fun t => m⁻¹*p t
      nn := fun t => mul_nonneg (inv_nonneg.mpr hm) (hp t)
      total := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ h0
      h := fun t => (j t).h
      ok := fun t => (j t).price }
  let Z := insert (0:ℝ) (univ.image (fun k => load a (B k)))
  have hz : ∀ C, load a C ≤ 1 → load a C ∈ Z := by
    intro C hC
    rcases hc.all C hC with rfl|⟨k,rfl⟩
    · simp [Z]
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ k))
  have hs : Priced a (fun i => m⁻¹*w i) M := by
    refine ⟨hc.size,fun i => mul_nonneg (inv_nonneg.mpr hm) (hw i),?_⟩
    intro C hC
    rw [load_const_mul]
    change _ ≤ ∑ t, m⁻¹*p t*(j t).h (load a C)
    simp_rw [mul_assoc, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm)
    rcases hc.all C hC with rfl|⟨k,rfl⟩
    · rw [load_nil]
      exact sum_nonneg fun t _ => mul_nonneg (hp t) ((j t).price.nn _)
    · exact hB k
  have h := dual_certificate hb hs Z hz (fun t => (j t).twice)
    L (fun t => (j t).Q) (fun t => (j t).exactQ) (fun t => (j t).valid)
  rw [load_const_mul] at h
  change _ ≤ ∑ t, m⁻¹*p t*(j t).cost b at h
  simp_rw [mul_assoc, ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hpos)

/-- Feasibility of the robust first-stage program for arbitrary inputs.
The same nonnegative counts work for ALL valuations and exact packings,
not merely for any preselected finite sample of second batches. -/
theorem robust_plan (hb : Critical b) (hc : Catalogue a B) (L : List I) :
    ∃ x : P → ℝ, (∀ k, 0 ≤ x k) ∧
      (∀ w : I → ℝ, (∀ i, 0 ≤ w i) → load w L ≤ ∑ k, load w (B k)*x k) ∧
      ∀ j : Test a L, (∑ k, j.h (load a (B k))*x k) ≤ j.cost b := by
  exact cover_feasible B L (fun (t : Test a L) k => t.h (load a (B k)))
    (Test.cost b) (fun _ => ⟨emptyTest hc.size L,zero_lt_one,fun _ => zero_le_one⟩)
    (fun T _ => scaled_certificate hb hc L T)

end TwoBatch

