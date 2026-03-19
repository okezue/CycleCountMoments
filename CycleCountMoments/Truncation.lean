import Mathlib.Tactic
import CycleCountMoments.Basic
import CycleCountMoments.ContentPoly
import CycleCountMoments.BetaIdentities

open Finset BigOperators

noncomputable section

namespace CCM

section Truncation

theorem moment_truncation_vanish (yd : YD) (M : ℕ) (hd : yd.dcount > M) :
    esym (YD.bvs yd) (yd.sz - M) = 0 :=
  YD.dcount_gt_M_vanish yd M hd

end Truncation

section SparseMean

private lemma sum_eq_length_of_all_one {l : List ℕ} (h : ∀ x ∈ l, x = 1) :
    l.sum = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 1 := h x (by simp)
    have hxs : ∀ y ∈ xs, y = 1 := fun y hy => h y (by simp [hy])
    simp [hx, ih hxs]; omega

private lemma box_mem_bx_of_row (yd : YD) (i : ℕ) (j : ℕ)
    (hi : i < yd.p.length) (hj : j < yd.p[i]) :
    (i, j) ∈ yd.bx := by
  unfold YD.bx
  apply List.mem_flatMap.mpr
  have hlen : i < (yd.p.zipIdx).length := by simp; exact hi
  have hgi : (yd.p.zipIdx)[i] = (yd.p[i], i) := by
    simp [List.getElem_zipIdx]
  refine ⟨(yd.p.zipIdx)[i], List.getElem_mem hlen, ?_⟩
  rw [hgi]
  simp only [List.mem_map, List.mem_range]
  exact ⟨j, hj, rfl⟩

private lemma dcount_ge_of_content_neg1 (yd : YD) (i j : ℕ)
    (hi : i < yd.p.length) (hj : j < yd.p[i]) (hct : YD.ct i j = -1) :
    1 ≤ yd.dcount := by
  unfold YD.dcount
  apply Nat.one_le_iff_ne_zero.mpr
  intro hc
  rw [List.countP_eq_zero] at hc
  exact absurd (hc _ (box_mem_bx_of_row yd i j hi hj)) (by simp [hct])

private lemma bx_nodup_rows (yd : YD) (i1 j1 i2 j2 : ℕ)
    (h1 : (i1, j1) ∈ yd.bx) (h2 : (i2, j2) ∈ yd.bx) (hne : i1 ≠ i2) :
    (i1, j1) ≠ (i2, j2) := by
  intro heq; simp at heq; exact hne heq.1

private lemma countP_ge2_of_two_mem {α : Type*} {l : List α} {p : α → Bool}
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (hpx : p x = true) (hpy : p y = true) :
    2 ≤ l.countP p := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.mem_cons] at hx hy
    simp only [List.countP_cons]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hne
    · rw [if_pos (by exact hpx)]
      suffices 1 ≤ zs.countP p by omega
      apply Nat.one_le_iff_ne_zero.mpr
      intro hc; rw [List.countP_eq_zero] at hc
      exact (hc y hy hpy).elim
    · rw [if_pos (by exact hpy)]
      suffices 1 ≤ zs.countP p by omega
      apply Nat.one_le_iff_ne_zero.mpr
      intro hc; rw [List.countP_eq_zero] at hc
      exact (hc x hx hpx).elim
    · have := ih hx hy
      by_cases hz : p z = true
      · rw [if_pos hz]; omega
      · rw [if_neg hz]; exact this

private lemma dcount_ge2_of_third_ge2 (yd : YD)
    (hlen : 2 < yd.p.length)
    (hb : 0 < yd.p[1])
    (hc : 2 ≤ yd.p[2]) :
    2 ≤ yd.dcount := by
  unfold YD.dcount
  apply countP_ge2_of_two_mem
    (box_mem_bx_of_row yd 1 0 (by omega) hb)
    (box_mem_bx_of_row yd 2 1 hlen (by omega))
  · simp
  · simp [YD.ct]
  · simp [YD.ct]

private lemma third_row_le1 (yd : YD)
    (hlen : 2 < yd.p.length)
    (hd : yd.dcount ≤ 1) :
    yd.p[2] ≤ 1 := by
  by_contra hc
  push_neg at hc
  have hb : 0 < yd.p[1] := yd.ps _ (List.getElem_mem (by omega))
  have := dcount_ge2_of_third_ge2 yd hlen hb (by omega)
  omega

private lemma sorted_getElem_ge {l : List ℕ} (hs : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≥ l[j] := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    match i, j with
    | 0, 0 => exact le_refl _
    | 0, j+1 =>
      have hxs := (List.pairwise_cons.mp hs).1
      have hjx : j < xs.length := by simp at hj; omega
      have : xs[j] ∈ xs := List.getElem_mem hjx
      exact hxs _ this
    | i+1, 0 => omega
    | i+1, j+1 =>
      simp at hi hj
      exact ih (List.pairwise_cons.mp hs).2 hi hj (by omega)

private lemma getElem_cons2 (a b : ℕ) (rest : List ℕ) (i : ℕ)
    (hi : i < rest.length) :
    (a :: b :: rest)[i+2]'(by simp; omega) = rest[i] := by
  simp

theorem sparse_mean_partitions (n : ℕ) (hn : 2 ≤ n)
    (yd : YD) (hyd : yd.sz = n) (hd : yd.dcount ≤ 1) (h : 1 < yd.nr) :
    ∃ a b k, a ≥ b ∧ 0 < b ∧ a + b + k = n ∧ yd.p.length = k + 2 := by
  have hlen := h; simp only [YD.nr] at hlen
  obtain ⟨a, b, rest, hp⟩ : ∃ a b rest, yd.p = a :: b :: rest := by
    match yd.p, hlen with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
  have hab : a ≥ b := by
    have := yd.srt; rw [hp] at this
    exact (List.pairwise_cons.mp this).1 b (by simp)
  have hbp : 0 < b := yd.ps b (by rw [hp]; simp)
  have hrest1 : ∀ x ∈ rest, x = 1 := by
    intro x hx
    have hxp : 0 < x := yd.ps x (by rw [hp]; simp [hx])
    suffices x ≤ 1 by omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi2 : i + 2 < yd.p.length := by rw [hp]; simp; omega
    have hplen3 : 2 < yd.p.length := by omega
    have hp2 : yd.p[2] ≤ 1 := third_row_le1 yd hplen3 hd
    have hsrt := yd.srt
    have hge : yd.p[2] ≥ yd.p[i+2] := sorted_getElem_ge hsrt (by omega) hi2 (by omega)
    have hi2' : i + 2 < (a :: b :: rest).length := by simp; omega
    have heq : yd.p[i+2] = (a :: b :: rest)[i+2]'(by rw [hp] at hi2; exact hi2) := by
      simp [hp]
    have heq2 : (a :: b :: rest)[i+2]'hi2' = rest[i] := by simp
    omega
  have hsum : rest.sum = rest.length := sum_eq_length_of_all_one hrest1
  refine ⟨a, b, rest.length, hab, hbp, ?_, ?_⟩
  · have hsz : yd.sz = a + b + rest.sum := by
      simp only [YD.sz]; rw [hp]; simp; omega
    omega
  · rw [hp]; simp

end SparseMean

end CCM
