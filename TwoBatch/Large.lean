import TwoBatch.Tiny
import Mathlib.Data.List.Sort

/-! # Linear grouping with an explicit one-block shift -/

open List
noncomputable section
namespace TwoBatch

variable {L N S T : List ℝ} {a s e : ℝ} {g : ℕ}

theorem shift_blocks (L : List ℝ) (hg : 0 < g) (hs : L.Pairwise (· ≥ ·))
    (hn : ∀ x ∈ L, 0 ≤ x) :
    ∃ H : List ℝ, H ⊆ L ∧ H.toFinset.card*g ≤ L.length ∧
      Packs (L.drop g) H ∧ Packs H L := by
  by_cases he : L.length ≤ g
  · have hd : L.drop g = [] := List.drop_eq_nil_of_le he
    exact ⟨[],by simp,by simp,by rw [hd];exact Packs.nil,Packs.empty_slots hn⟩
  have ht : g < L.length := Nat.lt_of_not_ge he
  let U := L.drop g
  have hlen : U.length + g = L.length := by unfold U;rw [length_drop];omega
  have hm : U.length < L.length := by omega
  have hu : U ⊆ L := List.drop_subset _ _
  have hs' : U.Pairwise (· ≥ ·) := hs.drop
  obtain ⟨H,hsub,hcard,hpack,hfit⟩ :=
    shift_blocks U hg hs' (fun x hx => hn x (hu hx))
  obtain ⟨s,hmem,hmax⟩ : ∃ s ∈ U, ∀ t ∈ U, t ≤ s := by
    have hu' : U.toFinset.Nonempty := by
      have hl : U ≠ [] := by intro hf;rw [hf] at hlen;simp at hlen;omega
      exact (List.toFinset_nonempty_iff U).mpr hl
    exact ⟨U.toFinset.max' hu',List.mem_toFinset.mp (Finset.max'_mem _ _),
      fun t h => Finset.le_max' _ _ (List.mem_toFinset.mpr h)⟩
  let r := (U.take g).length
  refine ⟨replicate r s ++ H,?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · rw [(List.mem_replicate.mp hx).2];exact hu hmem
    · exact hu (hsub hx)
  · have hc : (replicate r s ++ H).toFinset.card ≤ H.toFinset.card + 1 := by
      apply le_trans _ (Finset.card_insert_le s H.toFinset)
      apply Finset.card_le_card
      intro x hx
      rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hx|hx
      · exact Finset.mem_insert.mpr (Or.inl (List.mem_replicate.mp hx).2)
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
    have h := Nat.mul_le_mul_right g hc
    rw [Nat.add_mul,one_mul] at h
    omega
  · have h1 : Packs (U.take g) (replicate r s) := by
      refine Packs.simple (by simp [r]) ?_ ?_
      · intro t h;rw [(List.mem_replicate.mp h).2];exact hn s (hu hmem)
      · intro t h x hx;rw [(List.mem_replicate.mp hx).2]
        exact hmax t (List.take_subset _ _ h)
    simpa only [List.take_append_drop] using h1.append hpack
  · have h1 : Packs (replicate r s) (L.take g) := by
      refine Packs.simple ?_ ?_ ?_
      · simp only [length_replicate,r,length_take]; omega
      · intro t h;exact hn t (List.take_subset _ _ h)
      · intro t h x hx;rw [(List.mem_replicate.mp h).2]
        exact hs.rel_of_mem_take_of_mem_drop hx hmem
    simpa only [U,List.take_append_drop] using h1.append hfit
termination_by L.length

lemma large_volume (h : ∀ x ∈ L, e ≤ x) : e * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [length_cons,Nat.cast_succ,sum_cons]
    linarith [ih (fun t ht => h t (by simp [ht])),h x (by simp)]

/-- Use k as an integer reciprocal precision, so the number of types
    can be bounded by a natural uniform in the actual item sizes. -/
theorem group_large (L : List ℝ) (k : ℕ) (he : 0 < e) (hk : (k:ℝ)*e = 1)
    (h : ∀ x ∈ L, e^2 ≤ x ∧ x ≤ 1) :
    ∃ (H : List ℝ) (d : ℕ), H ⊆ L ∧ H.toFinset.card ≤ k^4 ∧
      (d:ℝ) ≤ e^2 * L.sum + 1 ∧ Packs L (replicate d 1 ++ H) ∧ Packs H L := by
  let g := max 1 ⌈e^4 * L.length⌉₊
  let U := List.mergeSort L (fun x y => decide (x ≥ y))
  have hu : U.Perm L := List.mergeSort_perm _ _
  have hn : ∀ x ∈ U, 0 ≤ x := fun x hx => le_trans (sq_nonneg _) (h x (hu.mem_iff.mp hx)).1
  have hg : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs : U.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) L
  obtain ⟨H,hsub,hcard,hpack,hfit⟩ := shift_blocks U hg hs hn
  refine ⟨H,(U.take g).length,fun x hx => hu.mem_iff.mp (hsub hx),?_,?_,?_,hfit.slots hu⟩
  · rw [hu.length_eq] at hcard
    have hlow : e^4 * L.length ≤ (g:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
    have Hc : (H.toFinset.card:ℝ)*g ≤ L.length := by exact_mod_cast hcard
    have HK : (k:ℝ)^4*e^4 = 1 := by rw [← mul_pow,hk,one_pow]
    have ht : (H.toFinset.card:ℝ) ≤ (k:ℝ)^4 := by
      apply le_of_mul_le_mul_right _ hg'
      calc
        _ ≤ (L.length:ℝ) := Hc
        _ = (k:ℝ)^4*(e^4*L.length) := by rw [← mul_assoc,HK,one_mul]
        _ ≤ (k:ℝ)^4*g := mul_le_mul_of_nonneg_left hlow (by positivity)
    exact_mod_cast ht
  · have hv := large_volume (L:=L) (e:=e^2) (fun x hx => (h x hx).1)
    have H1 : (g:ℝ) ≤ e^4*L.length+1 := by
      unfold g;rw [Nat.cast_max,Nat.cast_one]
      exact max_le (le_add_of_nonneg_left (by positivity))
        (Nat.ceil_lt_add_one (by positivity)).le
    have H2 : e^4 * L.length ≤ e^2 * L.sum := by
      linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg e)]
    have H3 : (↑(U.take g).length:ℝ) ≤ g := by
      exact_mod_cast (show (U.take g).length ≤ g by simp)
    linarith
  · have hf := Packs.fresh (U.take g) (fun t ht =>
      (h t (hu.mem_iff.mp (List.take_subset _ _ ht))).2)
    have ht := hf.append hpack
    rw [List.take_append_drop] at ht
    exact ht.items hu

end TwoBatch

