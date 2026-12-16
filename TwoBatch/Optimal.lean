import TwoBatch.Layers
import Mathlib.Data.Nat.Factorial.Basic

/-! # The exact asymptotic ratio for two batches -/

open List
noncomputable section
namespace TwoBatch

/-- Exactly the minimum offline bin count, without a padded benchmark. -/
def Optimum (L N : List ℝ) (K : ℕ) : Prop :=
  Joint L N K ∧ ∀ J : ℕ, Joint L N J → K ≤ J

lemma tight {L N : List ℝ} {K : ℕ} (hj : Joint L N K)
    (hv : L.sum + N.sum = (K:ℝ)) : Optimum L N K := by
  refine ⟨hj,fun J hJ => ?_⟩
  have H := hJ.volume
  rw [hv] at H
  exact_mod_cast H

/-- The uniform large-OPT formulation of the asymptotic ratio. -/
def Competitive (F : Strategy) (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℕ, ∀ L N, Valid L → Valid N →
    ∀ K : ℕ, t ≤ K → Optimum L N K → Extends (F.plan L) N ((r+δ)*K)

lemma AtMost.competitive {F : Strategy} {r : ℝ} (h : AtMost F r) : Competitive F r := by
  intro δ hd
  obtain ⟨t,ht⟩ := h δ hd
  exact ⟨t,fun L N hl hn K hk ho => ht L N hl hn K hk ho.1⟩

/-- No strategy with irreversible reservations beats the critical ratio. -/
theorem asymptotic_lower {b r : ℝ} (hb : Critical b) (F : Strategy)
    (hF : Competitive F r) : 1+b ≤ r := by
  by_contra! h
  have hp := hb.pos
  let s := (max r 1+(1+b))/2
  have h1 : r < s := by unfold s;linarith [le_max_left r (1:ℝ)]
  have h2 : 0 < s := by unfold s;linarith [le_max_right r (1:ℝ)]
  have h3 : s < 1+b := by
    have H := max_lt h (show (1:ℝ) < 1+b by linarith)
    unfold s;linarith
  obtain ⟨t,ht⟩ := hF (s-r) (by linarith)
  rw [show r+(s-r)=s by ring] at ht
  obtain ⟨k,l,hl,hlk,hmesh,hratio⟩ := mesh hb h2 h3
  let m := 2*k+1
  let v : ℝ := 1/(m:ℝ)
  let n := (t+1) * Nat.factorial m
  have hm : 0 < m := by unfold m;omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv : 0 < v := by unfold v; positivity
  have hmv : (m:ℝ)*v = 1 := mul_div_cancel₀ _ hm'.ne'
  have hv' : v ≤ 1 := by
    unfold v;rw [div_le_iff₀ hm'];rw [one_mul];exact_mod_cast hm
  have hkt : t+1 ≤ n := by
    unfold n
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let L := replicate (n*m) v
  have hL : Valid L := by
    intro x hx;rw [(mem_replicate.mp hx).2];exact ⟨hv,hv'⟩
  let S := F.plan L
  have hs : Room S := (F.sound L hL).1
  have hfirst : (n:ℝ) ≤ S.sum := by
    have H := (F.sound L hL).2.volume
    unfold L at H
    rw [sum_replicate,nsmul_eq_mul,Nat.cast_mul,mul_assoc,hmv,mul_one] at H
    exact H
  have hempty := ht L [] hL (by simp [Valid]) n (by omega)
    (tight (copy_empty n m hv.le hmv.le) (by
      unfold L;rw [sum_replicate,nsmul_eq_mul,Nat.cast_mul,mul_assoc,hmv,mul_one,sum_nil,add_zero]))
  have hslots : (S.length:ℝ) ≤ s*n := hempty.lower
  have hcut : ((l:ℝ)+1)*v*S.length < b*n := by
    have hmesh' : ((l:ℝ)+1)*v*s < b := hmesh
    have H := mul_le_mul_of_nonneg_left hslots (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    linarith [mul_lt_mul_of_pos_right hmesh' hn]
  have hm2 : (2*(k:ℝ)+1)*v = 1 := by
    simpa [m] using hmv
  refine blocking_contradiction hb hs hn hfirst hl hlk hv hm2 ?_ hcut hratio
  intro j hj hjk
  have hjm : j ≤ m := by unfold m; omega
  have hjm' : 2*(j:ℝ) < m := by
    exact_mod_cast (show 2*j < m by unfold m;omega)
  have hjp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hvj : (j:ℝ)*v < 1/2 := by linarith [mul_lt_mul_of_pos_right hjm' hv]
  have hd : j ∣ n := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hjm) (t+1)
  obtain ⟨d,hd⟩ := hd
  let q := d*m
  have hq : t ≤ q := by
    have H := Nat.mul_le_mul_right d hjm
    rw [Nat.mul_comm m d] at H
    unfold q;omega
  have he : n*m = q*j := by unfold q;rw [hd];ring
  let N := replicate q (1-(j:ℝ)*v)
  have hN : Valid N := by
    intro x hx;rw [(mem_replicate.mp hx).2]
    constructor <;> linarith [mul_pos hjp hv]
  have Hbench : Joint L N q := by
    unfold L N; rw [he];exact copy_joint q j hv.le (by linarith)
  have Hopt : Optimum L N q := tight Hbench (by
    unfold L N; rw [he,sum_replicate,sum_replicate,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul];ring)
  have H := (ht L N hL hN q hq Hopt).blocked hs hvj
  have H' : tally S (j*v) ≤ b*q := by
    linarith [mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg (α:=ℝ) q)]
  have E : (n:ℝ)*m = q*(j:ℝ) := by exact_mod_cast he
  calc
    _ ≤ b*q*(j*v) := mul_le_mul_of_nonneg_right H' (mul_pos hjp hv).le
    _ = b*(q*(j:ℝ))*v := by ring
    _ = b*n := by rw [← E];ring_nf;linarith [congrArg (fun z : ℝ => b*n*z) hmv]

/-- Gutin--Jensen--Yeo, Conjecture 1: a single unrestricted strategy
    achieves the optimal ratio, and the matching obstruction is included. -/
theorem optimal_two_batch :
    ∃ b : ℝ, Critical b ∧ (∃ F : Strategy, Competitive F (1+b)) ∧
      ∀ (G : Strategy) (r : ℝ), Competitive G r → 1+b ≤ r := by
  obtain ⟨b,hb⟩ := critical_exists
  obtain ⟨F,hF⟩ := asymptotic_upper hb
  exact ⟨b,hb,⟨F,hF.competitive⟩,fun G _ hG => asymptotic_lower hb G hG⟩

end TwoBatch

