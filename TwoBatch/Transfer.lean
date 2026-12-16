import TwoBatch.Physical

/-! # Relating physical holes to the two lists in an offline witness -/

open List
noncomputable section
namespace TwoBatch

variable {I G : Type} {a : I → ℝ} {c : G → ℝ} {L : List I} {N : List G}
variable {S : List ℝ}

lemma typed_front (a : I → ℝ) (L : List I) (S : List ℝ) (hp : Packs (L.map a) S) :
    ∃ Q : List (List I), Q.flatten.Perm L ∧ Forall₂ (fun s B => load a B ≤ s) S Q := by
  obtain ⟨W,hw,hf⟩ := hp
  have E : Relation.Comp (fun (l : List ℝ) (k : List I) => l = k.map a) List.Perm
      W.flatten L := by
    rw [List.eq_map_comp_perm]; exact hw
  obtain ⟨K,hK,hKL⟩ := E
  clear hw
  induction hf generalizing K L with
  | nil =>
    have : K = [] := by simpa using hK.symm
    subst K; exact ⟨[],hKL,.nil⟩
  | @cons s B S W hB _ ih =>
    rw [flatten_cons] at hK
    obtain ⟨U,V,rfl,hu,hv⟩ := append_eq_map_iff.mp hK
    obtain ⟨Q,hq,hf⟩ := ih V V hv.symm (Perm.refl _)
    refine ⟨U::Q,?_,.cons ?_ hf⟩
    · rw [flatten_cons]; exact (hq.append_left U).trans hKL
    · unfold load; rw [hu]; exact hB

lemma paired_rows {L₁ : List (List I)} {L₂ : List (List G)} (hs : Forall₂ (fun s B => load a B ≤ s) S L₁)
    (ht : Forall₂ (fun s B => load c B ≤ s) (holes S) L₂) :
    ∃ Q : List (List I × List G), Q.map Prod.fst = L₁ ∧ Q.map Prod.snd = L₂ ∧
        ∀ t ∈ Q, load a t.1 + load c t.2 ≤ 1 := by
  induction hs generalizing L₂ with
  | nil =>
    have : L₂ = [] := List.forall₂_nil_left_iff.mp ht
    subst L₂; exact ⟨[],rfl,rfl,by simp⟩
  | @cons s B S W hB _ ih =>
    obtain ⟨C,V,hc,hv,rfl⟩ := List.forall₂_cons_left_iff.mp ht
    obtain ⟨Q,hq,hq',hf⟩ := ih hv
    refine ⟨(B,C)::Q,by simp [hq],by simp [hq'],?_⟩
    intro t h
    rcases mem_cons.mp h with rfl|h
    · change load a B + load c C ≤ 1
      change load c C ≤ 1-s at hc
      linarith
    · exact hf t h

theorem Joint.typed {K : ℕ} (hj : Joint (L.map a) (N.map c) K) :
    ∃ o : Offline a c L N, o.bins.length = K := by
  obtain ⟨S,_,hl,hn,rfl⟩ := hj
  obtain ⟨U,hu,hf⟩ := typed_front a L S hl
  obtain ⟨V,hv,hg⟩ := typed_front c N (holes S) hn
  obtain ⟨Q,hq,hq',hfit⟩ := paired_rows hf hg
  refine ⟨⟨Q,hfit,by rw [hq];exact hu,by rw [hq'];exact hv⟩,?_⟩
  change Q.length = S.length
  rw [← hf.length_eq.symm, ← hq, length_map]

variable {P A : Type} [Fintype P]
def cat (U : P → List A) : List A := (Finset.univ : Finset P).toList.flatMap U

lemma load_cat (f : A → ℝ) (U : P → List A) :
    load f (cat U) = ∑ p, load f (U p) := by
  unfold cat
  rw [← Finset.sum_map_toList]
  generalize (Finset.univ : Finset P).toList = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [flatMap_cons,load_add,map_cons,sum_cons,ih]

lemma cat_len (U : P → List A) :
    (cat U).length = ∑ p, (U p).length := by
  unfold cat
  rw [← Finset.sum_map_toList]
  generalize (Finset.univ : Finset P).toList = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [flatMap_cons,length_append,map_cons,sum_cons,ih]

lemma cat_map (f : I → G) (U : P → List I) :
    (cat U).map f = cat (fun p => (U p).map f) := by
  unfold cat
  generalize (Finset.univ : Finset P).toList = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [flatMap_cons,map_append,ih]

lemma cat_pack (U V : P → List ℝ) (h : ∀ p, Packs (U p) (V p)) :
    Packs (cat U) (cat V) := by
  unfold cat
  generalize (Finset.univ : Finset P).toList = l
  induction l with
  | nil => exact Packs.nil
  | cons i l ih => simp only [flatMap_cons]; exact (h i).append ih

lemma cat_rep (x : P → ℕ) (u : A) :
    cat (fun p => replicate (x p) u) = replicate (∑ p, x p) u := by
  unfold cat
  rw [← Finset.sum_map_toList]
  generalize (Finset.univ : Finset P).toList = l
  induction l with
  | nil => simp
  | cons i l ih => rw [flatMap_cons,map_cons,sum_cons,List.replicate_add,ih]

def copies (B : P → List I) (x : P → ℕ) : List I :=
  cat (fun k => (replicate (x k) (B k)).flatten)

lemma copies_load (B : P → List I) (x : P → ℕ) (w : I → ℝ) :
    load w (copies B x) = ∑ k, load w (B k) * (x k : ℝ) := by
  unfold copies
  rw [load_cat]
  apply Finset.sum_congr rfl
  intro k _
  induction x k with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ,flatten_cons,load_add,ih,Nat.cast_succ];ring

lemma enough_slots {L' : List I} (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → load w L ≤ load w L')
    (ha : ∀ i, 0 ≤ a i) : Packs (L.map a) (L'.map a) := by
  classical
  have hs : L.Subperm L' := by
    apply List.subperm_iff_count.mpr
    intro i
    let w (k : I) := if i=k then (1:ℝ) else 0
    have H (U : List I) : load w U = (U.count i : ℝ) := by
      induction U with
      | nil => simp
      | cons k U ih =>
        rw [load_cons,ih]
        by_cases he : i=k
        · subst k; simp [w,add_comm]
        · simp [w,he,Ne.symm he]
    have H' := h w (by intro k; unfold w; split <;> norm_num)
    rw [H,H] at H'; exact_mod_cast H'
  obtain ⟨U,hu,hv⟩ := hs
  apply Packs.mono (show (L.map a).Subperm (L'.map a) from ⟨U.map a,hu.map a,hv.map a⟩)
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ha i

lemma copy_packing {s : ℝ} (B : List I) (a : I → ℝ) (n : ℕ) (h : load a B ≤ s) :
    Packs (((replicate n B).flatten).map a) (replicate n s) := by
  induction n with
  | zero => exact Packs.nil
  | succ n ih =>
    rw [replicate_succ,replicate_succ,flatten_cons,map_append]
    exact (Packs.one (L:=B.map a) (s:=s) h).append ih

def reserve (a : I → ℝ) (B : P → List I) (x : P → ℕ) : List ℝ :=
  cat (fun k => replicate (x k) (load a (B k)))

lemma physical_first {B : P → List I} (bc : Catalogue a B) {x : P → ℕ} (h : Covers B L x) :
    Room (reserve a B x) ∧ Packs (L.map a) (reserve a B x) := by
  have ha (i : I) := (bc.size i).1.le
  constructor
  · intro s hs
    obtain ⟨k,_,hr⟩ := List.mem_flatMap.mp hs
    have he := (List.mem_replicate.mp hr).2; subst s
    exact ⟨load_nn ha _,bc.sound k⟩
  · have hh := enough_slots (L:=L) (L':=copies B x) (by
      intro w hw;rw [copies_load];exact h w hw) ha
    apply hh.compose
    unfold copies reserve
    rw [cat_map]
    exact cat_pack _ _ (fun k => copy_packing (B k) a (x k) le_rfl)

end TwoBatch

