import TwoBatch.Recovery

/-! # The uniform error bound for arbitrary item sizes -/

open List
noncomputable section
namespace TwoBatch

variable {L N S T : List ℝ} {e b : ℝ} {k K : ℕ}

def additive (k : ℕ) : ℝ := countBound k * countBound k + 2*countBound k + 8

theorem uniform_bound (hb : Critical b) (he : 0 < e) (he' : e ≤ 1/2)
    (hk : (k : ℝ)*e = 1) (L : List ℝ) (hl : Valid L) :
    ∃ S : List ℝ, Room S ∧ Packs L S ∧
      ∀ N : List ℝ, Valid N → ∀ K : ℕ, Joint L N K →
        Extends S N ((1+b+20*e)*K+additive k) := by
  obtain ⟨A⟩ := reduce_batch hl k he he' hk
  let a : A.Alphabet → ℝ := Subtype.val
  let P := catalogue a (k^2)
  have hc : Catalogue a P := catalogue_ok (A.good he) (A.reciprocal hk)
  obtain ⟨x,hx,hfirst⟩ := finite_type_two_batch hb (A.good he) (A.reciprocal hk) A.named
  obtain ⟨hs,hp⟩ := physical_first hc hx
  have hp' : Packs A.items (reserve a P x) := by simpa only [a,A.named_eq] using hp
  refine ⟨replicate A.extra 1 ++ reserve a P x,(room_one _).append hs,
    A.recover.compose ((Packs.ident _).append hp'),?_⟩
  intro N hn K hJ
  obtain ⟨C⟩ := reduce_batch hn k he he' hk
  let c : C.Alphabet → ℝ := Subtype.val
  let D := catalogue c (k^2)
  have hd : Catalogue c D := catalogue_ok (C.good he) (C.reciprocal hk)
  obtain ⟨k',hk',hJ'⟩ := hJ.reduce A C
  have hj : Joint (A.named.map a) (C.named.map c) k' := by simpa only [a,c,A.named_eq,C.named_eq] using hJ'
  obtain ⟨o,ho⟩ := hj.typed
  obtain ⟨y,hy,hcost⟩ := hfirst C.Alphabet c (k^2) (C.good he) (C.reciprocal hk) C.named o
  have H := physical_second hc hd x y hy
  rw [ho] at hcost
  have H' : Extends (reserve a P x) C.items (integralCost x y) := by simpa only [c,C.named_eq] using H
  obtain ⟨d,hpacks,hd'⟩ := H'.recover A C
  refine ⟨d,hpacks,?_⟩
  have hcount : patterns A.Alphabet (k^2) * patterns C.Alphabet (k^2)
      ≤ countBound k * countBound k :=
    mul_le_mul A.count C.count (by unfold patterns; positivity) (by unfold countBound; positivity)
  have he2 := mul_le_mul_of_nonneg_left hJ.volume (sq_nonneg e)
  have hm := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 1+b by linarith [hb.lo])
  have he3 := mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) K))
    (show 0 ≤ 8 - 12*b - e by linarith [hb.hi])
  unfold additive
  linarith [A.count,C.count,hb.hi,A.cost,C.cost]

lemma Extends.monotone {z z' : ℝ} (h : Extends S N z) (hz : z ≤ z') : Extends S N z' := by
  obtain ⟨d,hd,hc⟩ := h
  exact ⟨d,hd,hc.trans hz⟩

lemma Extends.lower {z : ℝ} (h : Extends S N z) : (S.length : ℝ) ≤ z := by
  obtain ⟨d,hd,hc⟩ := h
  linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma fresh_completion (hs : Room S) (hj : Joint L N K) :
    Extends S N (S.length + (K:ℝ)) := by
  obtain ⟨U,hu,_,hn,rfl⟩ := hj
  refine ⟨U.length,?_,le_rfl⟩
  have h : Packs (holes U) (replicate U.length 1) := by
    have H := Packs.fresh (holes U) (fun x hx => (hu.holes_ok x hx).2)
    simpa [holes] using H
  exact ((hn.compose h).pad (fun x hx => (hs.holes_ok x hx).1)).slots List.perm_append_comm

lemma first_offline (hl : Valid L) : Joint L [] L.length := by
  have hS : Room L := fun x hx => ⟨(hl x hx).1.le,(hl x hx).2⟩
  exact ⟨L,hS,Packs.ident _,Packs.empty_slots (fun x hx => (hS.holes_ok x hx).1),rfl⟩

/-- Least bin count on the first batch. -/
def optFirst (L : List ℝ) (hl : Valid L) : ℕ := by
  classical
  exact Nat.find (show ∃ K : ℕ, Joint L [] K from ⟨_,first_offline hl⟩)

lemma optFirst_valid (hl : Valid L) : Joint L [] (optFirst L hl) := by
  classical
  exact Nat.find_spec (show ∃ K : ℕ, Joint L [] K from ⟨_,first_offline hl⟩)

lemma optFirst_le (hl : Valid L) (h : Joint L N K) : optFirst L hl ≤ K := by
  classical
  apply Nat.find_min' (show ∃ M : ℕ, Joint L [] M from ⟨_,first_offline hl⟩)
  obtain ⟨U,hu,hp,_,rfl⟩ := h
  exact ⟨U,hu,hp,Packs.empty_slots (fun x hx => (hu.holes_ok x hx).1),rfl⟩

end TwoBatch

