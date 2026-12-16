import TwoBatch.Physical

/-! # Filling residual space with tiny items -/

open List
noncomputable section
namespace TwoBatch

variable {L N S T : List ℝ} {a s e : ℝ}

lemma sum_nn (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [sum_cons]
    exact add_nonneg (h _ (by simp)) (ih fun t ht => h t (by simp [ht]))

lemma Valid.volume (h : Valid L) : 0 ≤ L.sum := sum_nn (fun x hx => (h x hx).1.le)

lemma Packs.pad (p : Packs L S) (ht : ∀ s ∈ T, 0 ≤ s) : Packs L (S++T) := by
  simpa only [List.append_nil] using p.append (Packs.empty_slots ht)

lemma Packs.empty_items (p : Packs L []) : L = [] := by
  obtain ⟨Q,hq,hf⟩ := p
  have : Q = [] := List.forall₂_nil_left_iff.mp hf
  subst Q
  simpa using hq.symm

lemma take_space (h : ∀ x ∈ N, x ≤ e) (he : 0 < e) (hs : 0 ≤ s) (hv : s < N.sum) :
    ∃ U V, N = U++V ∧ U.sum ≤ s ∧ s - e ≤ U.sum := by
  by_cases h0 : s = 0
  · exact ⟨[],N,rfl,by simp [h0],by simp [h0];linarith⟩
  have h' : s ≤ load id N := by simpa [load] using hv.le
  obtain ⟨U,i,R,hB,hL,hI⟩ := cross id N s (lt_of_le_of_ne hs (Ne.symm h0)) h'
  have hi := h i (by simp [hB])
  simp only [load,List.map_id,id_eq] at hI hL
  exact ⟨U,i::R,hB,hL.le,by linarith⟩

lemma Packs.fill (p : Packs L S) (hn : ∀ x ∈ N, 0 < x ∧ x ≤ e) (he : 0 < e)
    (hv : L.sum + N.sum + S.length*e ≤ S.sum) : Packs (L++N) S := by
  obtain ⟨Q,hq,hf⟩ := p
  rw [← hq.sum_eq] at hv
  refine Packs.items (L:=Q.flatten ++ N) ?_ (hq.append_right _)
  clear hq
  induction hf generalizing N with
  | nil =>
    simp at hv
    cases N with
    | nil => exact Packs.nil
    | cons x N =>
      rw [sum_cons] at hv
      linarith [(hn x (by simp)).1, sum_nn (L:=N) (fun u hu => (hn u (by simp [hu])).1.le)]
  | @cons s B S Q hs hf ih =>
    simp only [flatten_cons,sum_append,length_cons,Nat.cast_succ,sum_cons] at hv
    rw [flatten_cons]
    by_cases h : s - B.sum < N.sum
    · obtain ⟨U,V,rfl,hu,hl⟩ := take_space (N:=N) (fun x hx => (hn x hx).2) he
        (sub_nonneg.mpr hs) h
      rw [sum_append] at hv
      have p := ih (N:=V) (fun x hx => hn x (by simp [hx])) (by linarith)
      have t := Packs.one (L:=B++U) (s:=s) (by rw [sum_append];linarith)
      apply (t.append p).items
      have H := (List.perm_append_comm (l₁:=U) (l₂:=Q.flatten)).append_right V
      simpa only [List.append_assoc] using H.append_left B
    · have p : Packs Q.flatten S := ⟨Q,Perm.refl _,hf⟩
      have t := Packs.one (L:=B++N) (s:=s) (by rw [sum_append];linarith)
      apply (t.append p).items
      simpa only [List.append_assoc] using (List.perm_append_comm
        (l₁:=N) (l₂:=Q.flatten)).append_left B

/-- Enough equal slots to bundle the tiny items of a single batch. -/
def bundleCount (e : ℝ) (N : List ℝ) : ℕ := ⌈N.sum/(e-e^2)⌉₊

lemma bundle_pack (he : 0 < e) (he' : e ≤ 1/2) (h : ∀ x ∈ N, 0 < x ∧ x ≤ e^2) :
    Packs N (replicate (bundleCount e N) e) := by
  have hp : 0 < e-e^2 := by nlinarith
  have hv := (div_le_iff₀ hp).mp (Nat.le_ceil (N.sum/(e-e^2)))
  have ht := Packs.empty_slots (S:=replicate (bundleCount e N) e) (by
    intro x hx; rw [(mem_replicate.mp hx).2];exact he.le)
  apply ht.fill h (by positivity)
  simp only [sum_nil,zero_add,length_replicate,sum_replicate,nsmul_eq_mul]
  unfold bundleCount
  linarith

lemma bundle_size (he : 0 < e) (he' : e ≤ 1/2) (hn : 0 ≤ N.sum) :
    (replicate (bundleCount e N) e).sum ≤ N.sum+2*e*N.sum+e := by
  rw [sum_replicate,nsmul_eq_mul]
  have hp : 0 < e-e^2 := by nlinarith
  have hu := Nat.ceil_lt_add_one (div_nonneg hn hp.le)
  have heq : N.sum/(e-e^2)*e ≤ N.sum+2*e*N.sum := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    have H := mul_nonneg hn (mul_nonneg (sq_nonneg e)
      (show 0 ≤ 1-2*e by linarith))
    linarith
  unfold bundleCount
  linarith [mul_lt_mul_of_pos_right hu he]

end TwoBatch

