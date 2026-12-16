import TwoBatch.Transfer

/-! # Honouring irrevocable old slots in the physical instance -/

open List
noncomputable section
namespace TwoBatch

variable {I P G R : Type} [Fintype P] [Fintype R]
variable {a : I → ℝ} {c : G → ℝ} {B : P → List I}
  {D : R → List G} {L : List I} {N : List G}

def rowSize (y : Option P × R → ℕ) (u : Option P) : ℕ := ∑ d, y (u,d)

def rowItems (a : I → ℝ) (c : G → ℝ) (B : P → List I) (D : R → List G)
    (y : Option P × R → ℕ) (u : Option P) : List G :=
  copies (fun d => column a c B D (u,d)) (fun d => y (u,d))

omit [Fintype P] in
lemma rowPacking (bc : Catalogue a B) (c : G → ℝ) (D : R → List G)
    (y : Option P × R → ℕ) (u : Option P) :
    Packs ((rowItems a c B D y u).map c)
      (replicate (rowSize y u) (1-slot a B u)) := by
  have H : slot a B u ≤ 1 := by cases u with
    | none => exact zero_le_one
    | some k => exact bc.sound k
  unfold rowItems copies rowSize
  rw [cat_map,← cat_rep]
  apply cat_pack
  intro d
  apply copy_packing
  change load c (fit c (slot a B u) (D d)) ≤ _
  unfold fit
  split
  · assumption
  · rw [load_nil];linarith

lemma rowCostNat (x : P → ℕ) (y : Option P × R → ℕ) :
    integralCost x y = ((reserve a B x).length:ℝ) +
      ((∑ k, (rowSize y (some k)-x k)) + rowSize y none : ℕ) := by
  unfold reserve integralCost
  rw [cat_len]
  simp only [length_replicate,Nat.cast_add,Nat.cast_sum,add_assoc]
  have hs : ∀ i, (rowSize y i : ℝ) = slots y i := by
    intro i;unfold slots rowSize;rw [Nat.cast_sum]
  have ht (k : P) :
      ((rowSize y (some k)-x k:ℕ):ℝ) = max 0 (slots y (some k) - (x k:ℝ)) := by
    rw [← hs]
    rcases le_total (x k) (rowSize y (some k)) with h|h
    · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  simp_rw [ht,hs];ring

lemma rowEnlarge {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 1) (x n : ℕ) :
    Packs (replicate n v) (replicate x v ++ replicate (n-x) 1) := by
  apply Packs.simple
  · simp;omega
  · intro s hs
    rcases List.mem_append.mp hs with H|H
    · rw [(List.mem_replicate.mp H).2];exact h
    · rw [(List.mem_replicate.mp H).2];norm_num
  · intro t ht s hs
    rw [(List.mem_replicate.mp ht).2]
    rcases List.mem_append.mp hs with H|H
    · rw [(List.mem_replicate.mp H).2]
    · rw [(List.mem_replicate.mp H).2];exact hv

lemma physical_second (bc : Catalogue a B) (dc : Catalogue c D)
    (x : P → ℕ) (y : Option P × R → ℕ) (hy : Covers (column a c B D) N y) :
    Extends (reserve a B x) (N.map c) (integralCost x y) := by
  let F := rowItems a c B D y
  let U (k : P) := replicate (x k) (1-load a (B k))
  let V (k : P) := replicate (rowSize y (some k)-x k) (1:ℝ)
  have hn := enough_slots (L:=N) (L':=cat (fun k : P => F (some k)) ++ F none)
    (a:=c) (by
      intro w hw
      rw [load_add,load_cat]
      refine (hy w hw).trans (le_of_eq ?_)
      rw [Fintype.sum_prod_type, Fintype.sum_option,add_comm]
      unfold F rowItems
      simp_rw [copies_load]) (fun i => (dc.size i).1.le)
  have ho : Packs ((cat (fun k : P => F (some k))).map c)
      (cat (fun k => U k ++ V k)) := by
    rw [cat_map]
    apply cat_pack
    intro k
    exact (rowPacking bc c D y (some k)).compose
      (rowEnlarge (sub_nonneg.mpr (bc.sound k))
        (sub_le_self _ (load_nn (fun i => (bc.size i).1.le) _)) _ _)
  have hs : (cat (fun k => U k ++ V k)).Perm (cat U ++ cat V) :=
    (List.flatMap_append_perm _ U V).symm
  have hu : cat U = holes (reserve a B x) := by
    unfold reserve holes U
    rw [cat_map];simp
  have hv : cat V = replicate (∑ k, (rowSize y (some k)-x k)) (1:ℝ) :=
    cat_rep _ _
  rw [hu,hv] at hs
  have hf : Packs ((F none).map c) (replicate (rowSize y none) 1) := by
    simpa [slot] using rowPacking bc c D y none
  refine ⟨(∑ k, (rowSize y (some k)-x k))+rowSize y none,?_,?_⟩
  · apply hn.compose
    rw [List.map_append,replicate_add,← List.append_assoc]
    exact (ho.slots hs).append hf
  · rw [rowCostNat (a:=a) (B:=B)]

end TwoBatch

