import TwoBatch.Tails

/-! # The finite logarithmic obstruction
The odd denominator 2k+1 makes the last rectangle contribute exactly
one extra unit of b. No unformalized passage from sums to integrals is used. -/

open Real
noncomputable section
namespace TwoBatch

variable {S : List ℝ} {b v V s : ℝ} {l k : ℕ}

lemma log_step (j : ℕ) (hj : 0 < j) :
    1 ≤ ((j:ℝ)+1)*(log ((j:ℝ)+1) - log (j:ℝ)) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have H := Real.log_le_sub_one_of_pos
    (show 0 < (j:ℝ)/((j:ℝ)+1) by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at H
  have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ (j:ℝ)+1 by positivity)
  rw [sub_mul (_ / _),div_mul_cancel₀ _ (by positivity)] at H'
  linarith

lemma cut_grid (hl : 0 < l) (hlk : l ≤ k) (hv : 0 < v) (hbV : 0 ≤ b*V)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ k → tally S (j*v) * (j*v) ≤ b*V) :
    cut S (((k:ℝ)+1)*v) ≤ cut S (((l:ℝ)+1)*v) + b*V*(log k-log l) := by
  induction k,hlk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hj' : 0 < j := hl.trans_le hj
    have H := ih (fun i hi h => ht i hi (by omega))
    have step := cut_step S (show ((j:ℝ)+1)*v ≤ (((j+1:ℕ):ℝ)+1)*v by
      rw [Nat.cast_succ];linarith)
    have htail := ht (j+1) (by omega) le_rfl
    rw [Nat.cast_succ] at htail step ⊢
    have haux : tally S (((j:ℝ)+1)*v)*v ≤ b*V*(log ((j:ℝ)+1)-log j) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
      have hh := mul_le_mul_of_nonneg_left (log_step j hj') hbV
      linarith
    linarith

lemma blocking_contradiction (hb : Critical b) (hs : Room S) (hV : 0 < V)
    (hh : V ≤ S.sum) (hli : 0 < l) (hlk : l ≤ k)
    (hv : 0 < v) (hm : (2*(k:ℝ)+1)*v=1)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ k → tally S (j*v) * (j*v) ≤ b*V)
    (hsmall : (((l:ℝ)+1)*v) * S.length < b*V)
    (hratio : (k:ℝ)/l ≤ (1+b)/(2*b)) : False := by
  have hbp := hb.pos
  have hpos : 0 ≤ b*V := by positivity
  have hk : (0:ℝ) < k := by exact_mod_cast hli.trans_le hlk
  have hl : (0:ℝ) < l := by exact_mod_cast hli
  have H := cut_grid hli hlk hv hpos ht
  have step := cut_step S (show ((k:ℝ)+1)*v ≤ 1 by
    linarith [mul_nonneg hk.le hv.le])
  rw [cut_total hs] at step
  have he : 1-((k:ℝ)+1)*v = k*v := by linarith
  rw [he] at step
  have hlast := ht k (by omega) le_rfl
  have ht' := tally_anti S (show (k:ℝ)*v ≤ ((k:ℝ)+1)*v by linarith)
  have last := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (k:ℝ)*v by positivity)
  have first := cut_bound S (((l:ℝ)+1)*v)
  have hlog := Real.log_le_log (show (0:ℝ) < k/l by positivity) hratio
  rw [Real.log_div hk.ne' hl.ne'] at hlog
  have hlog' := mul_le_mul_of_nonneg_left hlog hpos
  have hroot := congrArg (fun z : ℝ => z*V) hb.eq
  linarith

/-- Select the finite mesh before choosing the common multiple of the
    possible second-batch group sizes. -/
lemma mesh (hb : Critical b) (hp : 0 < s) (hs : s < 1+b) :
    ∃ k l : ℕ, 0 < l ∧ l ≤ k ∧
      (((l:ℝ)+1) * (1/((2*k+1:ℕ):ℝ))) * s < b ∧ (k:ℝ)/l ≤ (1+b)/(2*b) := by
  have hb' := hb.pos
  let a := b/(1+b)
  have ha : 0 < a := by unfold a;positivity
  have he : a*(1+b) = b := div_mul_cancel₀ _ (by positivity)
  have hd : 0 < b-a*s := by linarith [mul_lt_mul_of_pos_left hs ha]
  obtain ⟨k,hk⟩ := exists_nat_gt (2*s/(b-a*s))
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : (1:ℝ) ≤ k := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < k by exact_mod_cast hk')
  let m := ((2*k+1:ℕ):ℝ)
  have hm : m = 2*(k:ℝ)+1 := by unfold m;push_cast;rfl
  have hm' : 0 < m := by rw [hm];positivity
  let l := ⌈a*m⌉₊
  have hl : a*m ≤ (l:ℝ) := Nat.le_ceil _
  have hu : (l:ℝ) < a*m+1 := Nat.ceil_lt_add_one (by positivity)
  have hl' : (0:ℝ) < l := (show 0 < a*m by positivity).trans_le hl
  refine ⟨k,l,by exact_mod_cast hl',?_,?_,?_⟩
  · have ha' : a ≤ 1/3 := by
      unfold a;rw [div_le_iff₀ (by positivity)];linarith [hb.hi]
    apply Nat.ceil_le.mpr
    linarith [mul_le_mul_of_nonneg_right ha' hm'.le]
  · change ((l:ℝ)+1)*(1/m)*s < b
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ hm']
    rw [div_lt_iff₀ hd] at hk
    have H := mul_lt_mul_of_pos_right (show (l:ℝ)+1 < a*m+2 by linarith) hp
    have hkm := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ m by linarith) hd.le
    linarith
  · rw [div_le_div_iff₀ hl' (by positivity)]
    calc
      _ ≤ m*b := by linarith [congrArg (fun z => z*b) hm]
      _ = (1+b)*(a*m) := by rw [← mul_assoc, mul_comm (1+b),he,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end TwoBatch

