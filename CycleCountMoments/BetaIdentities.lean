import Mathlib.Tactic
import CycleCountMoments.Basic

open Finset BigOperators

noncomputable section

namespace CCM

section BetaBasic

theorem Bfn_symm (a b : ℕ) : Bfn a b = Bfn b a := by
  simp [Bfn]; ring

theorem Bfn_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ Bfn a b := by
  unfold Bfn
  apply div_nonneg
  · apply mul_nonneg <;> exact_mod_cast Nat.zero_le _
  · exact_mod_cast Nat.zero_le _

end BetaBasic

section HarmonicSquare

theorem H_sq_decomp (n : ℕ) :
    H n ^ 2 = (∑ i ∈ Finset.Icc 1 n, (1 : ℚ)/↑i) ^ 2 := by
  rw [H_as_sum]

theorem Hg2_as_sum (N : ℕ) :
    Hg 2 N = ∑ i ∈ Finset.Icc 1 N, (1 : ℚ)/↑i^2 := by
  induction N with
  | zero => simp [Hg]
  | succ n ih =>
    rw [Hg, ih]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    simp

end HarmonicSquare

section ElemSymmProps

lemma esym_nil_zero (k : ℕ) (hk : 0 < k) : esym [] k = 0 := by
  cases k with
  | zero => omega
  | succ k => rfl

lemma esym_nil_base : esym [] 0 = 1 := rfl

lemma esym_cons_zero (x : ℚ) (xs : List ℚ) : esym (x :: xs) 0 = 1 := rfl

lemma esym_cons_succ (x : ℚ) (xs : List ℚ) (k : ℕ) :
    esym (x :: xs) (k+1) = x * esym xs k + esym xs (k+1) := rfl

lemma esym_single (x : ℚ) (k : ℕ) :
    esym [x] k = if k = 0 then 1 else if k = 1 then x else 0 := by
  cases k with
  | zero => simp [esym]
  | succ k =>
    cases k with
    | zero => simp [esym]
    | succ k => simp [esym, esym_nil_zero]

lemma esym_zero_product (l : List ℚ) :
    esym l 0 = 1 := by
  cases l with
  | nil => rfl
  | cons x xs => rfl

lemma esym_vanish_long (l : List ℚ) (k : ℕ) (hk : l.length < k) :
    esym l k = 0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [esym_cons_succ]
      have hxs : xs.length < k := by simp at hk; omega
      have hxs2 : xs.length < k + 1 := by omega
      rw [ih k hxs, ih (k+1) hxs2]
      ring

end ElemSymmProps

end CCM
