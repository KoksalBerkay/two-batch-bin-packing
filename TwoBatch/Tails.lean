import TwoBatch.Diagonal

/-! # The obstruction from a homogeneous first batch
For a real threshold t, tally S t counts old reservations strictly above t.
Such reservations cannot hold a second item of size 1-t. -/

open List
noncomputable section
namespace TwoBatch

variable {S L N : List ℝ} {y t u r : ℝ}

def tally (S : List ℝ) (t : ℝ) : ℝ :=
  (S.map (fun x => if t < x then (1:ℝ) else 0)).sum

def enough (S : List ℝ) (y : ℝ) : ℝ :=
  (S.map (fun x => if y ≤ x then (1:ℝ) else 0)).sum

def cut (S : List ℝ) (t : ℝ) := (S.map (fun x => min x t)).sum

lemma tally_anti (S : List ℝ) : Antitone (tally S) := by
  intro t u h
  induction S with
  | nil => simp [tally]
  | cons s S ih =>
    unfold tally at *
    rw [map_cons,map_cons,sum_cons,sum_cons]
    apply add_le_add _ ih
    split <;> split <;> linarith

lemma cut_step (S : List ℝ) (_h : t ≤ u) :
    cut S u ≤ cut S t + (u-t)*tally S t := by
  induction S with
  | nil => simp [cut,tally]
  | cons s S ih =>
    have H : min s u ≤ min s t + (u-t)*(if t < s then 1 else 0) := by
      split
      · rw [min_eq_right (by linarith : t ≤ s),mul_one];linarith [min_le_right s u]
      · rw [min_eq_left (by linarith : s ≤ t),mul_zero];linarith [min_le_left s u]
    unfold cut tally at *
    simp only [map_cons,sum_cons]
    linarith

lemma cut_bound (S : List ℝ) (t : ℝ) : cut S t ≤ t*S.length := by
  induction S with
  | nil => simp [cut]
  | cons s S ih =>
    unfold cut at *
    rw [map_cons,sum_cons,length_cons,Nat.cast_succ];linarith [min_le_right s t]

lemma cut_total (hs : Room S) : cut S 1 = S.sum := by
  unfold cut
  have H := List.map_congr_left (f:=fun t : ℝ => min t 1) (g:=id)
    (l:=S) (fun s hs' => min_eq_left (hs s hs').2)
  rw [H,map_id]

lemma enough_holes (S : List ℝ) (t : ℝ) :
    enough (holes S) (1-t) = S.length - tally S t := by
  induction S with
  | nil => simp [enough,holes,tally]
  | cons s S ih =>
    unfold enough holes tally at *
    simp only [map_cons,sum_cons,length_cons,Nat.cast_succ]
    split <;> split <;> linarith

lemma enough_append (S : List ℝ) (t : ℝ) (d : ℕ) :
    enough (S++replicate d 1) t ≤ enough S t + d := by
  unfold enough
  rw [map_append,sum_append,map_replicate,sum_replicate,nsmul_eq_mul]
  split <;> simp

lemma too_large {x : ℝ} (hy : 1/2 < y) (hn : ∀ s ∈ L, y ≤ s) (hv : L.sum ≤ x)
    (hx : x ≤ 1) : (L.length:ℝ) ≤ if y ≤ x then 1 else 0 := by
  have h := large_volume hn
  cases L with
  | nil => split <;> norm_num
  | cons a L =>
    cases L with
    | nil =>
      simp only [length_cons,length_nil,Nat.cast_succ,Nat.cast_zero] at *
      split <;> linarith
    | cons b L =>
      have hc : (2:ℝ) ≤ ((a::b::L).length:ℝ) := by
        exact_mod_cast (show 2 ≤ (a::b::L).length by simp)
      linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ y)]

lemma Packs.count_large (p : Packs N S) (hs : Room S)
    (hy : 1/2 < y) (hn : ∀ t ∈ N, y ≤ t) : (N.length:ℝ) ≤ enough S y := by
  obtain ⟨Q,hq,hf⟩ := p
  have H : ∀ t ∈ Q.flatten, y ≤ t := fun t ht => hn t (hq.mem_iff.mp ht)
  rw [← hq.length_eq]
  clear hq hn
  induction hf with
  | nil => simp [enough]
  | @cons s B S Q hb _ ih =>
    rw [flatten_cons] at H ⊢
    have hu := ih (fun x hx => hs x (by simp [hx]))
      (fun x hx => H x (List.mem_append.mpr (Or.inr hx)))
    have hv := too_large hy (L:=B) (fun t ht => H t (List.mem_append.mpr (Or.inl ht)))
      hb (hs s (by simp)).2
    unfold enough at *
    rw [map_cons,sum_cons,length_append,Nat.cast_add]
    exact add_le_add hv hu

lemma Extends.blocked {n : ℕ} (p : Extends S (replicate n (1-t)) r)
    (hs : Room S) (ht : t < 1/2) : tally S t + n ≤ r := by
  obtain ⟨d,hp,hc⟩ := p
  have h := hp.count_large (hs.holes_ok.append (room_one d))
    (y:=1-t) (by linarith) (fun x hx => (List.mem_replicate.mp hx).2.ge)
  rw [length_replicate] at h
  have H := h.trans (enough_append _ _ _)
  rw [enough_holes] at H
  linarith

/-- Offline solution with n identical bins: j copies of v per bin. -/
lemma copy_joint (n j : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : j*v ≤ 1) :
    Joint (replicate (n*j) v) (replicate n (1-j*v)) n := by
  have H : Packs (replicate (n*j) v) (replicate n ((j:ℝ)*v)) := by
    induction n with
    | zero => simp;exact Packs.nil
    | succ n ih =>
      rw [Nat.succ_mul,replicate_add,replicate_succ]
      have h := Packs.one (L:=replicate j v) (s:=j*v) (by simp)
      exact (ih.append h).slots List.perm_append_comm
  refine ⟨replicate n ((j:ℝ)*v),?_,H,?_,length_replicate⟩
  · intro x hx;rw [(mem_replicate.mp hx).2];exact ⟨by positivity,hv'⟩
  · simp only [holes,map_replicate];exact Packs.ident _

lemma copy_empty (n j : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : j*v ≤ 1) :
    Joint (replicate (n*j) v) [] n := by
  obtain ⟨S,hs,hp,_,he⟩ := copy_joint n j hv hv'
  exact ⟨S,hs,hp,Packs.empty_slots (fun x hx => (hs.holes_ok x hx).1),he⟩

end TwoBatch

