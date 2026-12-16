import TwoBatch.Upper

/-! # One strategy and the asymptotic quantifiers -/

open List
noncomputable section
namespace TwoBatch

/-- A strategy fixes the list of first-bin reservations before the next
    batch. Existence of a first assignment is independent of every later
    choice. At the second stage finite exhaustive search can minimize new bins. -/
structure Strategy where
  plan : List ℝ → List ℝ
  sound : ∀ L, Valid L → Room (plan L) ∧ Packs L (plan L)

/-- For every tolerance there is a uniform large-benchmark threshold.
    K is any feasible offline benchmark, so the optimum is included. -/
def AtMost (F : Strategy) (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℕ, ∀ L N, Valid L → Valid N →
    ∀ K : ℕ, t ≤ K → Joint L N K → Extends (F.plan L) N ((r+δ)*K)

def eps (n : ℕ) := 1/((n:ℝ)+2)

def score (n J : ℕ) := 20*eps n + additive (n+2) / ((J:ℝ)+1)

lemma add_pos (k : ℕ) : 0 < additive k := by unfold additive countBound;positivity
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps;positivity

lemma score_bound {J K : ℕ} (h : J ≤ K) (n : ℕ) :
    20*eps n*K + additive (n+2) ≤ score n J * ((K:ℝ)+1) := by
  have hJ : 0 < (J:ℝ)+1 := by positivity
  have hk : (J:ℝ)+1 ≤ (K:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
  have hc := mul_le_mul_of_nonneg_left hk
    (div_nonneg (add_pos (n+2)).le hJ.le)
  rw [div_mul_cancel₀ _ hJ.ne'] at hc
  unfold score
  linarith [eps_pos n]

lemma score_small {δ : ℝ} (hd : 0 < δ) :
    ∃ n J : ℕ, n ≤ J ∧ ∀ j ≥ J, score n j ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (40/δ)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*additive (n+2)/δ)
  refine ⟨n,n+m,Nat.le_add_right _ _,?_⟩
  intro j hj
  rw [div_lt_iff₀ hd] at hn hm
  have h1 : 20*eps n ≤ δ/2 := by
    unfold eps
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h2 : additive (n+2) / ((j:ℝ)+1) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hj' : (m:ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right hj' hd.le]
  unfold score;linarith

lemma choose_precision (J : ℕ) :
    ∃ n : ℕ, ∀ i ≤ J, score n J ≤ score i J := by
  obtain ⟨n,_,hn⟩ := Finset.exists_min_image (Finset.range (J+1))
    (fun n => score n J) ⟨0,by simp⟩
  exact ⟨n,fun i hi => hn i (by simp;omega)⟩

lemma one_plan {b : ℝ} (hb : Critical b) :
    ∃ F : Strategy, ∀ L, ∀ hl : Valid L, ∀ N, Valid N → ∀ K : ℕ, Joint L N K →
      ∀ i ≤ optFirst L hl, Extends (F.plan L) N
        ((1+b)*K + score i (optFirst L hl)*((K:ℝ)+1)) := by
  classical
  have localplan (L : List ℝ) (hl : Valid L) :
      ∃ S, (Room S ∧ Packs L S) ∧ ∀ N, Valid N → ∀ K : ℕ, Joint L N K →
        ∀ i ≤ optFirst L hl, Extends S N
        ((1+b)*K + score i (optFirst L hl)*((K:ℝ)+1)) := by
    obtain ⟨n,hn⟩ := choose_precision (optFirst L hl)
    have h1 : eps n ≤ 1/2 := by
      unfold eps;rw [div_le_iff₀ (by positivity)];linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    have h2 : ((n+2:ℕ):ℝ)*eps n = 1 := by
      unfold eps
      rw [Nat.cast_add,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
    obtain ⟨S,hs,hp,h⟩ := uniform_bound hb (eps_pos n) h1 h2 L hl
    refine ⟨S,⟨hs,hp⟩,?_⟩
    intro N hN K hj i hi
    apply (h N hN K hj).monotone
    have H := score_bound (optFirst_le hl hj) n
    linarith [mul_le_mul_of_nonneg_right (hn i hi) (show 0 ≤ (K:ℝ)+1 by positivity)]
  let F : Strategy :=
    { plan := fun L => if h : Valid L then (localplan L h).choose else []
      sound := by
        intro L hl; rw [dite_eq_left hl];exact (localplan L hl).choose_spec.1 }
  refine ⟨F,?_⟩
  intro L hl N hn K hj i hi
  simp only [F,dite_eq_left hl]
  exact (localplan L hl).choose_spec.2 N hn K hj i hi

/-- The full upper theorem, for arbitrary real sizes, with a single
    first-batch strategy independent of the tolerance and second list. -/
theorem asymptotic_upper {b : ℝ} (hb : Critical b) :
    ∃ F : Strategy, AtMost F (1+b) := by
  obtain ⟨F,hF⟩ := one_plan hb
  refine ⟨F,?_⟩
  intro δ hd
  obtain ⟨n,J,hn,hj⟩ := score_small (show 0 < δ/2 by linarith)
  let M := (1+b)*(J:ℝ)+10*((J:ℝ)+1)+additive 2
  obtain ⟨t,ht⟩ := exists_nat_gt (M/δ)
  refine ⟨t+1,?_⟩
  intro L N hl hN K hk H
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  let j := optFirst L hl
  by_cases h : J ≤ j
  · apply (hF L hl N hN K H n (hn.trans h)).monotone
    change (1+b)*K + score n j*((K:ℝ)+1) ≤ _
    have hs := mul_le_mul_of_nonneg_right (hj j h) (show 0 ≤ (K:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_left hk' hd.le]
  · have hj' : (j:ℝ) ≤ J := by exact_mod_cast (le_of_not_ge h)
    have hr := (hF L hl [] (by simp [Valid]) j (optFirst_valid hl) 0 (Nat.zero_le _)).lower
    change ((F.plan L).length:ℝ) ≤ (1+b)*j+score 0 j*((j:ℝ)+1) at hr
    have h0 : score 0 j*((j:ℝ)+1) = 10*((j:ℝ)+1)+additive 2 := by
      unfold score eps;rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      norm_num
    rw [h0] at hr
    have hc : ((F.plan L).length:ℝ) ≤ M := by
      unfold M
      linarith [mul_le_mul_of_nonneg_left hj' hb.pos.le]
    have ht' : (t:ℝ) ≤ K := by exact_mod_cast (show t ≤ K by omega)
    rw [div_lt_iff₀ hd] at ht
    apply (fresh_completion (F.sound L hl).1 H).monotone
    linarith [mul_le_mul_of_nonneg_right ht' hd.le,mul_nonneg hb.pos.le (show 0 ≤ (K:ℝ) by positivity)]

end TwoBatch

