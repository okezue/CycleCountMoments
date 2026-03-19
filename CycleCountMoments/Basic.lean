import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

open Finset BigOperators Equiv.Perm

noncomputable section

namespace CCM

section HarmonicNumbers

def H : ℕ → ℚ
  | 0 => 0
  | n+1 => H n + 1/(↑n+1)

def Hg (s : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => Hg s n + 1/(↑n+1)^s

@[simp] lemma H_z : H 0 = 0 := rfl
@[simp] lemma H_s (n : ℕ) : H (n+1) = H n + 1/(↑n+1) := rfl
@[simp] lemma Hg_z (s : ℕ) : Hg s 0 = 0 := rfl

lemma H_1 : H 1 = 1 := by norm_num [H]
lemma H_2 : H 2 = 3/2 := by norm_num [H]
lemma H_3 : H 3 = 11/6 := by norm_num [H]

lemma H_as_sum (N : ℕ) : H N = ∑ i ∈ Finset.Icc 1 N, (1 : ℚ)/↑i := by
  induction N with
  | zero => simp [H]
  | succ n ih =>
    rw [H_s, ih]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    simp

end HarmonicNumbers

section YoungDiagrams

structure YD where
  p : List ℕ
  srt : p.Pairwise (· ≥ ·)
  ps : ∀ x ∈ p, 0 < x

namespace YD

def sz (yd : YD) : ℕ := yd.p.sum
def nr (yd : YD) : ℕ := yd.p.length

def ct (i j : ℕ) : ℤ := (j : ℤ) - (i : ℤ)

def bx (yd : YD) : List (ℕ × ℕ) :=
  (yd.p.zipIdx).flatMap fun ⟨w, i⟩ => (List.range w).map fun j => (i, j)

def cts (yd : YD) : List ℤ := yd.bx.map fun ⟨i, j⟩ => ct i j

def cpoly (yd : YD) (x : ℚ) : ℚ :=
  (yd.cts).foldl (fun a c => a * (x + ↑c)) 1

def dcount (yd : YD) : ℕ := yd.bx.countP fun ⟨i, j⟩ => ct i j = -1

def triv (n : ℕ) (h : 0 < n) : YD where
  p := [n]
  srt := List.pairwise_singleton _ _
  ps := by simp; omega

def hk (n r : ℕ) (hr : r < n) (hn : 0 < n) : YD where
  p := if r = 0 then [n] else (n-r) :: List.replicate r 1
  srt := by
    split_ifs with h
    · exact List.pairwise_singleton _ _
    · simp [List.pairwise_cons, List.mem_replicate, List.pairwise_replicate]; omega
  ps := by
    intro x hx
    split_ifs at hx with h
    · simp at hx; omega
    · simp [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega

end YD

end YoungDiagrams

section CycleStats

def cycCt {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := σ.cycleType.card

end CycleStats

section FallingFactorial

def ff (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | m+1 => ff x m * (x - ↑m)

end FallingFactorial

section OddHarmonic

def oddH : ℕ → ℚ
  | 0 => 1
  | p+1 => oddH p + 1/(2*↑p+3)

@[simp] lemma oddH_z : oddH 0 = 1 := rfl

end OddHarmonic

section ModelADefs

def Aj (k m j : ℕ) : ℚ :=
  ↑(Nat.choose m j) * (-1 : ℚ)^((k+1)*j) *
  (↑(Nat.factorial (k*j-1)) * ↑(Nat.factorial (k*m-k*j+1)) / ↑(Nat.factorial (k*m+1)))

def Dj (k m j : ℕ) : ℚ := H (k*m-k*j+1) - H (k*j-1)

def Sj (k m j : ℕ) : ℚ := Hg 2 (k*m-k*j+1) + Hg 2 (k*j-1)

def Uk (k m : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 m, Aj k m j
def Vk (k m : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 m, Aj k m j * Dj k m j
def Wk (k m : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 m, Aj k m j * (Dj k m j ^ 2 - Sj k m j)

end ModelADefs

section Beta

def Bfn (a b : ℕ) : ℚ :=
  ↑(Nat.factorial (a-1)) * ↑(Nat.factorial (b-1)) / ↑(Nat.factorial (a+b-1))

end Beta

section ElemSymm

def esym : List ℚ → ℕ → ℚ
  | [], 0 => 1
  | [], _+1 => 0
  | _ :: _, 0 => 1
  | x :: xs, k+1 => x * esym xs k + esym xs (k+1)

end ElemSymm

end CCM
