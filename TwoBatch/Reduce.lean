import TwoBatch.Large
import TwoBatch.Honour

/-! # Exact compression and decompression of an arbitrary batch -/

open List
noncomputable section
namespace TwoBatch

variable {L N S T : List ℝ} {e : ℝ} {k : ℕ}

lemma Room.volume (hs : Room S) : S.sum ≤ S.length := by
  induction S with
  | nil => simp
  | cons s S ih =>
    rw [length_cons,Nat.cast_succ,sum_cons]
    linarith [(hs s (by simp)).2,ih (fun t ht => hs t (by simp [ht]))]

structure Reduced (L : List ℝ) (k : ℕ) (e : ℝ) where
  items : List ℝ
  extra : ℕ
  types : items.toFinset.card ≤ k^4+1
  size : ∀ t ∈ items, e^2 ≤ t ∧ t ≤ 1
  cost : (extra : ℝ) ≤ e^2 * L.sum + 1
  recover : Packs L (replicate extra 1 ++ items)
  volume : ∀ S, Room S → Packs L S → ∃ d : ℕ,
    (d : ℝ) ≤ 6*e*S.length+2 ∧ Packs items (S ++ replicate d 1)

theorem reduce_batch (hl : Valid L) (k : ℕ) (he : 0 < e) (he' : e ≤ 1/2)
    (hk : (k:ℝ)*e = 1) : Nonempty (Reduced L k e) := by
  let p (x : ℝ) := decide (e^2 < x)
  let A := L.filter p
  let T := L.filter (fun x => !p x)
  have hsplit : (A++T).Perm L := List.filter_append_perm p L
  have ha : ∀ x ∈ A, e^2 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨hl',hp⟩ := List.mem_filter.mp hx
    exact ⟨le_of_lt (of_decide_eq_true hp),(hl x hl').2⟩
  have ht : ∀ x ∈ T, 0 < x ∧ x ≤ e^2 := by
    intro x hx
    obtain ⟨hl',hp⟩ := List.mem_filter.mp hx
    exact ⟨(hl x hl').1,by simpa [p] using hp⟩
  obtain ⟨H,hsize,hsub,hcard,hcost,hpack,hfit⟩ := group_large A k he hk ha
  have hvol : A.sum + T.sum = L.sum := by simpa only [sum_append] using hsplit.sum_eq
  have hn := sum_nn (L:=T) (fun x hx => (ht x hx).1.le)
  let W := replicate (bundleCount e T) e
  refine ⟨⟨H++W,hsize,?_,?_,?_,?_,?_⟩⟩
  · have H' : (H++W).toFinset.card ≤ H.toFinset.card+1 := by
      apply le_trans _ (Finset.card_insert_le e H.toFinset)
      apply Finset.card_le_card
      intro x hx
      rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hx|hx
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
      · exact Finset.mem_insert.mpr (Or.inl (List.mem_replicate.mp hx).2)
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ha x (hsub hx)
    · rw [(List.mem_replicate.mp hx).2];constructor <;> nlinarith
  · exact hcost.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (by linarith : A.sum ≤ L.sum) (sq_nonneg _)) _)
  · rw [← List.append_assoc]
    exact (hpack.append (bundle_pack he he' ht)).items hsplit
  · intro S hs hp
    let d := ⌈6*e*S.length+1⌉₊
    have hu : (d:ℝ) ≤ 6*e*S.length+2 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 6*e*S.length+1 by positivity)
      unfold d;linarith
    have hd : 6*e*S.length+1 ≤ (d:ℝ) := Nat.le_ceil _
    have haf := hp.filter (fun x hx => (hl x hx).1.le) p
    have hh := hfit.compose haf
    have pad := hh.pad (T:=replicate d 1) (by
      intro t ht';rw [(List.mem_replicate.mp ht').2];norm_num)
    refine ⟨d,hu,pad.fill ?_ he ?_⟩
    · intro t h
      rw [(List.mem_replicate.mp h).2];exact ⟨he,le_rfl⟩
    · have hA := sum_nn (L:=A) (fun x hx => le_trans (sq_nonneg _) (ha x hx).1)
      have ht' : T.sum ≤ S.length := by linarith [hp.volume,hs.volume]
      have hW : W.sum ≤ T.sum + 2*e*T.sum + e := bundle_size he he' hn
      simp only [length_append,length_replicate,Nat.cast_add,sum_append,sum_replicate,
        nsmul_eq_mul,mul_one]
      linarith [hfit.volume,hp.volume,mul_le_mul_of_nonneg_left ht' he.le,
        mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) d)]

end TwoBatch

