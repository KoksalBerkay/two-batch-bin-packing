import TwoBatch.Reduce

/-! # Releasing the reduction without touching old bins -/

open List
noncomputable section
namespace TwoBatch

variable {L N S T : List ℝ} {e : ℝ} {k K : ℕ}

lemma Room.append (hs : Room S) (ht : Room T) : Room (S++T) := by
  intro t h
  rcases List.mem_append.mp h with h|h
  · exact hs t h
  · exact ht t h

lemma room_one (d : ℕ) : Room (replicate d 1) := by
  intro t h; rw [(mem_replicate.mp h).2];norm_num
lemma room_zero (d : ℕ) : Room (replicate d 0) := by
  intro t h; rw [(mem_replicate.mp h).2];norm_num

theorem Joint.reduce (A : Reduced L k e) (B : Reduced N k e) (h : Joint L N K) :
    ∃ k' : ℕ, (k':ℝ) ≤ (1+12*e)*K+4 ∧ Joint A.items B.items k' := by
  obtain ⟨S,hs,hl,hn,rfl⟩ := h
  obtain ⟨d,hd,hA⟩ := A.volume S hs hl
  obtain ⟨m,hm,hB⟩ := B.volume _ hs.holes_ok hn
  have he : (holes S).length = S.length := by simp [holes]
  rw [he] at hm
  let U := S ++ replicate d 1 ++ replicate m 0
  refine ⟨U.length,?_,U,(hs.append (room_one d)).append (room_zero m),
    hA.pad (fun x hx => (room_zero m x hx).1),?_,rfl⟩
  · simp only [U,length_append,length_replicate,Nat.cast_add];linarith
  · have hh := hB.pad (fun t ht => (room_zero d t ht).1)
    apply hh.slots
    unfold U holes
    simp only [List.map_append,List.map_replicate,sub_self,sub_zero,List.append_assoc]
    exact List.perm_append_comm.append_left _

lemma Extends.recover (A : Reduced L k e) (B : Reduced N k e) {z : ℝ}
    (h : Extends S B.items z) :
    Extends (replicate A.extra 1 ++ S) N (z + A.extra+B.extra) := by
  obtain ⟨d,hd,hc⟩ := h
  refine ⟨d+B.extra,?_,?_⟩
  · apply B.recover.compose
    have H := (Packs.ident (replicate B.extra 1)).append hd
    have H' := H.pad (fun t ht => (room_zero A.extra t ht).1)
    apply H'.slots
    simp only [holes,List.map_append,List.map_replicate,sub_self,List.replicate_add]
    apply Perm.trans List.perm_append_comm
    rw [List.append_assoc (replicate A.extra 0), ← List.append_assoc (List.map (fun x => 1-x) S)
      (replicate d 1) (replicate B.extra 1)]
    exact Perm.append_left _ List.perm_append_comm
  · simp only [List.length_append,length_replicate,Nat.cast_add];linarith

abbrev Reduced.Alphabet (A : Reduced L k e) := ↥A.items.toFinset

def Reduced.named (A : Reduced L k e) : List A.Alphabet :=
  A.items.attach.map (fun x => ⟨x.1,List.mem_toFinset.mpr x.2⟩)

@[simp] lemma Reduced.named_eq (A : Reduced L k e) :
    A.named.map Subtype.val = A.items := by
  simp [Reduced.named, Function.comp_def]

lemma Reduced.good (A : Reduced L k e) (he : 0 < e) :
    ∀ i : A.Alphabet, 0 < i.val ∧ i.val ≤ 1 := by
  intro i
  have H := A.size i.1 (List.mem_toFinset.mp i.2)
  exact ⟨lt_of_lt_of_le (by positivity) H.1,H.2⟩

lemma Reduced.reciprocal (A : Reduced L k e) (hk : (k : ℝ)*e = 1) :
    ∀ i : A.Alphabet, 1 ≤ ((k^2:ℕ):ℝ)*i.val := by
  intro i
  rw [Nat.cast_pow]
  have H := A.size i.1 (List.mem_toFinset.mp i.2)
  calc
    _ = (k:ℝ)^2*e^2 := by rw [← mul_pow,hk,one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left H.1 (sq_nonneg _)

def countBound (k : ℕ) : ℝ := ((k:ℝ)^4+2)^(k^2)

lemma Reduced.count (A : Reduced L k e) : patterns A.Alphabet (k^2) ≤ countBound k := by
  have hc : Fintype.card A.Alphabet ≤ k^4+1 := by
    exact le_trans (le_of_eq (Fintype.card_coe A.items.toFinset)) A.types
  unfold patterns countBound
  apply pow_le_pow_left₀ (by positivity)
  have hc' : (Fintype.card A.Alphabet:ℝ) ≤ (k:ℝ)^4+1 := by exact_mod_cast hc
  linarith

end TwoBatch

