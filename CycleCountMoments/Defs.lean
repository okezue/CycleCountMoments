import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Basic

open Finset BigOperators Equiv.Perm

noncomputable section

namespace CycleCountMoments

section HarmonicNumbers

def H : ℕ → ℚ
  | 0 => 0
  | n+1 => H n + 1/(↑n+1)

def Hgen (s : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => Hgen s n + 1/(↑n+1)^s

@[simp] lemma H_zero : H 0 = 0 := rfl
@[simp] lemma H_succ (n : ℕ) : H (n+1) = H n + 1/(↑n+1) := rfl
@[simp] lemma Hgen_zero (s : ℕ) : Hgen s 0 = 0 := rfl

lemma H_one : H 1 = 1 := by simp [H]
lemma H_two : H 2 = 3/2 := by simp [H]; ring

end HarmonicNumbers

section YoungDiagrams

structure YDiag where
  parts : List ℕ
  sorted' : parts.Pairwise (· ≥ ·)
  pos' : ∀ p ∈ parts, 0 < p

namespace YDiag

def sz (λ : YDiag) : ℕ := λ.parts.sum

def rows (λ : YDiag) : ℕ := λ.parts.length

def boxes (λ : YDiag) : List (ℕ × ℕ) :=
  λ.parts.enum.bind fun ⟨i, w⟩ => (List.range w).map fun j => (i, j)

def ct (i j : ℕ) : ℤ := (j : ℤ) - (i : ℤ)

def cts (λ : YDiag) : List ℤ := λ.boxes.map fun ⟨i, j⟩ => ct i j

def cPoly (λ : YDiag) (x : ℚ) : ℚ :=
  (λ.cts).foldl (fun a c => a * (x + ↑c)) 1

def d (λ : YDiag) : ℕ := λ.boxes.countP fun ⟨i, j⟩ => ct i j = -1

def isHook (λ : YDiag) : Bool :=
  match λ.parts with
  | [] => true
  | [_] => true
  | _ :: rest => rest.all (· == 1)

def hook (n r : ℕ) (hr : r < n) (hn : 0 < n) : YDiag where
  parts := if r = 0 then [n] else (n - r) :: List.replicate r 1
  sorted' := by
    split
    · exact List.pairwise_singleton _ _
    · constructor
      · intro x hx
        simp [List.mem_replicate] at hx
        omega
      · exact List.pairwise_replicate.mpr (fun _ _ _ => le_refl 1)
  pos' := by
    intro p hp
    split_ifs at hp with h
    · simp [List.mem_singleton] at hp; omega
    · simp [List.mem_cons, List.mem_replicate] at hp
      rcases hp with rfl | ⟨_, rfl⟩ <;> omega

def trivial (n : ℕ) (hn : 0 < n) : YDiag where
  parts := [n]
  sorted' := List.pairwise_singleton _ _
  pos' := by simp; omega

end YDiag

end YoungDiagrams

section CycleStats

def cycCt {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := σ.cycleType.card

end CycleStats

section FallingFactorial

def ff (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | m+1 => ff x m * (x - ↑m)

lemma ff_zero (x : ℚ) : ff x 0 = 1 := rfl
lemma ff_succ (x : ℚ) (m : ℕ) : ff x (m+1) = ff x m * (x - ↑m) := rfl

end FallingFactorial

section OddHarmonic

def oddH : ℕ → ℚ
  | 0 => 1
  | p+1 => oddH p + 1/(2*↑p+3)

@[simp] lemma oddH_zero : oddH 0 = 1 := rfl

end OddHarmonic

end CycleCountMoments
