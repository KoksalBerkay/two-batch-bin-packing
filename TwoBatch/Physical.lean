import TwoBatch.Catalogue
import Mathlib.Data.List.Perm.Subperm

/-! # Physical packings
Each list entry is an individual item, not an item type. A reservation
of one entry s is a single bin with room s. -/

open List
noncomputable section
namespace TwoBatch

/-- An indivisible assignment to a list of capacities. -/
def Packs (L S : List ℝ) : Prop :=
  ∃ Q : List (List ℝ), Q.flatten.Perm L ∧ Forall₂ (fun s B => B.sum ≤ s) S Q

variable {L N S T : List ℝ} {a s : ℝ}

lemma Packs.nil : Packs [] [] := ⟨[],.nil,.nil⟩

lemma Packs.one (h : L.sum ≤ s) : Packs L [s] :=
  ⟨[L], by simp, .cons h .nil⟩

lemma Packs.perm (p : Packs L S) (hl : L.Perm N) (hs : S.Perm T) : Packs N T := by
  obtain ⟨Q,hq,hf⟩ := p
  obtain ⟨Q',h',hp⟩ := List.perm_comp_forall₂ hs.symm hf
  exact ⟨Q',hp.flatten.trans (hq.trans hl),h'⟩

lemma Packs.items (p : Packs L S) (hl : L.Perm N) : Packs N S :=
  p.perm hl (Perm.refl _)

lemma Packs.slots (p : Packs L S) (hs : S.Perm T) : Packs L T :=
  p.perm (Perm.refl _) hs

lemma rel_append {α β : Type*} {r : α → β → Prop} {A B C D}
    (h : List.Forall₂ r A B) (h' : List.Forall₂ r C D) : List.Forall₂ r (A++C) (B++D) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact List.Forall₂.cons h ih

lemma Packs.append (p : Packs L S) (q : Packs N T) : Packs (L++N) (S++T) := by
  obtain ⟨Q,hq,hf⟩ := p
  obtain ⟨R,hr,hg⟩ := q
  exact ⟨Q++R,by rw [List.flatten_append]; exact hq.append hr, rel_append hf hg⟩

lemma Packs.disjoin (p : Packs L (S++T)) :
    ∃ U V, Packs U S ∧ Packs V T ∧ (U++V).Perm L := by
  obtain ⟨Q,hq,hf⟩ := p
  have ha := List.forall₂_take S.length hf
  have hb := List.forall₂_drop S.length hf
  simp at ha hb
  refine ⟨(Q.take S.length).flatten, (Q.drop S.length).flatten,
    ⟨_,Perm.refl _,ha⟩,⟨_,Perm.refl _,hb⟩,?_⟩
  rw [← List.flatten_append, List.take_append_drop]; exact hq

lemma Packs.volume (p : Packs L S) : L.sum ≤ S.sum := by
  obtain ⟨Q,hq,hf⟩ := p
  rw [← hq.sum_eq]
  clear hq
  induction hf with
  | nil => simp
  | cons h _ ih => rw [List.flatten_cons,List.sum_append,List.sum_cons]; exact add_le_add h ih

lemma Packs.empty_slots (hs : ∀ s ∈ S, 0 ≤ s) : Packs [] S := by
  induction S with
  | nil => exact Packs.nil
  | cons s S ih =>
    exact (Packs.one (L:=[]) (by simpa using hs s (by simp))).append
      (ih fun t ht => hs t (by simp [ht]))

lemma Packs.ident (L : List ℝ) : Packs L L := by
  induction L with
  | nil => exact Packs.nil
  | cons s S ih =>
    exact (Packs.one (L:=[s]) (s:=s) (by simp)).append ih

lemma Packs.compose (p : Packs L S) (q : Packs S T) : Packs L T := by
  obtain ⟨Q,hq,hf⟩ := q
  have ht := p.slots hq.symm
  clear hq p
  induction hf generalizing L with
  | nil => exact ht
  | @cons s B T Q h _ ih =>
    rw [List.flatten_cons] at ht
    obtain ⟨U,V,hu,hv,he⟩ := ht.disjoin
    exact ((Packs.one (hu.volume.trans h)).append (ih hv)).items he

lemma Packs.sublist (h : L.Sublist S) (hs : ∀ s ∈ S, 0 ≤ s) : Packs L S := by
  induction h with
  | slnil => exact Packs.nil
  | @cons U V x _ ih =>
    exact (Packs.one (L:=[]) (s:=x) (by simpa using hs x (by simp))).append
      (ih fun t ht => hs t (by simp [ht]))
  | @cons_cons U V x _ ih =>
    exact (Packs.ident [x]).append (ih fun t ht => hs t (by simp [ht]))

lemma Packs.mono (h : L.Subperm S) (hs : ∀ s ∈ S, 0 ≤ s) : Packs L S := by
  obtain ⟨A,hA,hS⟩ := h
  exact (Packs.sublist hS hs).items hA

lemma Packs.filter (p : Packs L S) (hn : ∀ x ∈ L, 0 ≤ x) (q : ℝ → Bool) :
    Packs (L.filter q) S :=
  (Packs.sublist (List.filter_sublist (p:=q)) hn).compose p

lemma Packs.simple (h : L.length ≤ S.length) (hn : ∀ s ∈ S, 0 ≤ s)
    (hs : ∀ x ∈ L, ∀ s ∈ S, x ≤ s) : Packs L S := by
  induction S generalizing L with
  | nil =>
    have : L = [] := by simpa using h
    subst L; exact Packs.nil
  | cons s S ih =>
    cases L with
    | nil => exact Packs.empty_slots hn
    | cons x L =>
      have h' : x ≤ s := hs x (by simp) s (by simp)
      exact (Packs.one (L:=[x]) (s:=s) (by simpa using h')).append
        (ih (by simpa using h) (fun u hu => hn u (by simp [hu]))
          (fun v hv u hu => hs v (by simp [hv]) u (by simp [hu])))

lemma Packs.fresh (L : List ℝ) (h : ∀ x ∈ L, x ≤ 1) : Packs L (replicate L.length 1) := by
  refine Packs.simple (by simp) ?_ ?_
  · intro s hs
    have := (List.mem_replicate.mp hs).2; subst s; norm_num
  · intro x hx s hs
    have := (List.mem_replicate.mp hs).2; subst s; exact h x hx

def Valid (L : List ℝ) : Prop := ∀ x ∈ L, 0 < x ∧ x ≤ 1
def Room (S : List ℝ) : Prop := ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1
def holes (S : List ℝ) := S.map (fun x => 1-x)

lemma Room.holes_ok (hs : Room S) : Room (holes S) := by
  intro x hx
  obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hx
  constructor <;> linarith [(hs s hs').1,(hs s hs').2]

lemma holes_sum (S : List ℝ) : (holes S).sum = S.length - S.sum := by
  induction S with
  | nil => simp [holes]
  | cons x S ih =>
    unfold holes at *
    simp only [map_cons,sum_cons,length_cons,Nat.cast_succ]; linarith

/-- Joint offline packing in K bins. Old and future loads share each bin. -/
def Joint (L N : List ℝ) (K : ℕ) : Prop :=
  ∃ S, Room S ∧ Packs L S ∧ Packs N (holes S) ∧ S.length = K

/-- A second stage honoring the old reservations. Only the d new bins are fresh. -/
def Extends (S N : List ℝ) (K : ℝ) : Prop :=
  ∃ d : ℕ, Packs N (holes S ++ replicate d 1) ∧ (S.length:ℝ) + d ≤ K

lemma Joint.volume {K : ℕ} (h : Joint L N K) : L.sum + N.sum ≤ K := by
  obtain ⟨S,_,hl,hn,rfl⟩ := h
  linarith [hl.volume,hn.volume,holes_sum S]

end TwoBatch

