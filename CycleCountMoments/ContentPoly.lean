import Mathlib.Tactic
import CycleCountMoments.Basic

open Finset BigOperators

noncomputable section

namespace CCM
namespace YD

section ContentPolyProps

lemma triv_bx (n : ℕ) (hn : 0 < n) :
    (triv n hn).bx = (List.range n).map fun j => (0, j) := by
  simp [triv, bx, List.zipIdx, List.flatMap]

lemma triv_cts (n : ℕ) (hn : 0 < n) :
    (triv n hn).cts = (List.range n).map fun j => (j : ℤ) := by
  simp [cts, triv_bx, ct, List.map_map]
  induction (List.range n) with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap]; exact ih

lemma dcount_triv (n : ℕ) (hn : 0 < n) : (triv n hn).dcount = 0 := by
  simp only [dcount]; rw [triv_bx]; rw [List.countP_map]; simp [ct]

private lemma foldl_mul_zero_acc (l : List ℤ) :
    l.foldl (fun (acc : ℚ) (c : ℤ) => acc * (1 + ↑c)) (0 : ℚ) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, zero_mul, ih]

private lemma foldl_mul_has_zero (l₁ l₂ : List ℤ) (a : ℚ) :
    (l₁ ++ ((-1 : ℤ) :: l₂)).foldl (fun (acc : ℚ) (c : ℤ) => acc * (1 + ↑c)) a = 0 := by
  rw [List.foldl_append, List.foldl_cons]
  simp only [Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero]
  exact foldl_mul_zero_acc l₂

lemma cpoly_multirow_at1 (yd : YD) (h : 1 < yd.nr)
    (h2 : (1, 0) ∈ yd.bx) :
    yd.cpoly 1 = 0 := by
  unfold cpoly
  have hmem : (-1 : ℤ) ∈ yd.cts := List.mem_map.mpr ⟨(1, 0), h2, by simp [ct]⟩
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hmem
  rw [hl]
  exact foldl_mul_has_zero l₁ l₂ 1

end ContentPolyProps

section HookContent

lemma hk_bx_r0 (n : ℕ) (hn : 0 < n) :
    (hk n 0 (by omega) hn).bx = (List.range n).map fun j => (0, j) := by
  simp [hk, bx, List.zipIdx, List.flatMap]

lemma hk_dcount_0 (n : ℕ) (hn : 0 < n) :
    (hk n 0 (by omega) hn).dcount = 0 := by
  simp only [dcount]; rw [hk_bx_r0]; rw [List.countP_map]; simp [ct]

lemma hk_has_neg1 (n r : ℕ) (hr : r < n) (hn : 0 < n) (h : 0 < r) :
    (1, 0) ∈ (hk n r hr hn).bx := by
  simp only [bx, hk, if_neg h.ne']
  apply List.mem_flatMap.mpr
  refine ⟨⟨1, 1⟩, ?_, by simp⟩
  cases r with
  | zero => omega
  | succ r => simp [List.replicate, List.zipIdx]

theorem hk_dcount_pos (n r : ℕ) (hr : r < n) (hn : 0 < n) (h : 0 < r)
    (h2 : 2 ≤ n - r ∨ r = 1) :
    (hk n r hr hn).dcount = 1 := by
  have hge1 : 1 ≤ (hk n r hr hn).dcount := by
    unfold dcount
    apply Nat.one_le_iff_ne_zero.mpr
    intro hc
    have := hk_has_neg1 n r hr hn h
    have : ct 1 0 = -1 := by simp [ct]
    have hmem : (1, 0) ∈ (hk n r hr hn).bx := hk_has_neg1 n r hr hn h
    rw [List.countP_eq_zero] at hc
    exact absurd (hc _ hmem) (by simp [ct])
  have hle1 : (hk n r hr hn).dcount ≤ 1 := by
    unfold dcount bx hk
    simp only [if_neg h.ne']
    rw [List.zipIdx]
    simp only [List.flatMap_cons, List.countP_append, List.countP_map]
    have hr0 : List.countP ((fun x => decide (ct x.1 x.2 = -1)) ∘ fun j => (0, j)) (List.range (n - r)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; simp [Function.comp, ct]
    rw [hr0]; simp only [Nat.zero_add]
    have aux : ∀ (s k : ℕ), 1 < s → List.countP (fun x => decide (ct x.1 x.2 = -1)) (List.flatMap (fun x => List.map (fun j => (x.2, j)) (List.range x.1)) ((List.replicate k 1).zipIdx s)) = 0 := by
      intro s k hs
      induction k generalizing s with
      | zero => simp [List.replicate]
      | succ k ih =>
        simp only [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons, List.countP_append]
        have hsct : List.countP (fun x => decide (ct x.1 x.2 = -1)) (List.map (fun j => (s, j)) (List.range 1)) = 0 := by
          rw [List.countP_map, List.range_one, List.countP_cons, List.countP_nil]
          simp only [Function.comp, ct, Nat.cast_zero, zero_sub, decide_eq_true_eq]
          split
          · omega
          · simp
        rw [hsct, Nat.zero_add]
        exact ih (s+1) (by omega)
    cases r with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons, List.countP_append]
      have h1box : List.countP (fun x => decide (ct x.1 x.2 = -1)) (List.map (fun j => (1, j)) (List.range 1)) = 1 := by
        rw [List.countP_map, List.range_one, List.countP_cons, List.countP_nil]
        simp [Function.comp, ct]
      rw [h1box, aux 2 r (by omega)]
  omega

end HookContent

section Derivatives

def bvs (yd : YD) : List ℚ := yd.cts.map (fun c => 1 + ↑c)

private lemma esym_few_nz (l : List ℚ) (k : ℕ)
    (hk : l.countP (fun x => !decide (x = 0)) < k) :
    esym l k = 0 := by
  induction l generalizing k with
  | nil => cases k with
    | zero => simp at hk
    | succ k => simp [esym]
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      by_cases hx : x = 0
      · subst hx; simp only [esym, zero_mul, zero_add]; apply ih
        simp only [List.countP_cons, decide_true, Bool.not_true,
          Bool.false_eq_true, if_false] at hk; exact hk
      · simp only [esym]
        have hk' : xs.countP (fun x => !decide (x = 0)) < k := by
          simp only [List.countP_cons] at hk
          simp only [hx, decide_false, Bool.not_false, if_true] at hk
          omega
        rw [ih k hk', ih (k+1) (by omega), mul_zero, zero_add]
private lemma bvs_len (yd : YD) : (bvs yd).length = yd.sz := by
  simp [bvs, cts, bx, sz]
private lemma dcount_eq_zero_count (yd : YD) :
    yd.dcount = (bvs yd).countP (fun x => decide (x = 0)) := by
  simp only [dcount, bvs, cts, ct, List.countP_map]
  congr 1; ext ⟨i, j⟩
  simp only [Function.comp, decide_eq_decide]
  constructor
  · intro h; simp only [h]; push_cast; ring
  · intro h
    have h' : ((1 : ℚ) + ((↑j : ℚ) - (↑i : ℚ))) = 0 := by
      push_cast at h; exact h
    have : ((↑j : ℚ) - (↑i : ℚ)) = -1 := by linarith
    exact_mod_cast this
private lemma nz_add_z_eq_len (l : List ℚ) :
    l.countP (fun x => !decide (x = 0)) +
    l.countP (fun x => decide (x = 0)) = l.length := by
  have := @List.length_eq_countP_add_countP ℚ
    (fun x : ℚ => decide (x = 0)) l
  simp at this; omega
theorem dcount_gt_M_vanish (yd : YD) (M : ℕ) (hM : M < yd.dcount) :
    esym (bvs yd) (yd.sz - M) = 0 := by
  apply esym_few_nz
  have hlen := bvs_len yd
  have hdc := dcount_eq_zero_count yd
  have hnzz := nz_add_z_eq_len (bvs yd)
  have : (bvs yd).countP (fun x => !decide (x = 0)) +
    yd.dcount = yd.sz := by
    rw [hdc]; rw [← hlen]; exact hnzz
  omega

end Derivatives

section FirstDerivative

def Dr (n r : ℕ) : ℚ := H (n-r) - H (r-1)
def Sr (n r : ℕ) : ℚ := Hg 2 (n-r) + Hg 2 (r-1)

end FirstDerivative

section SmallCases

lemma H_1_val : H 1 = 1 := by norm_num [H]
lemma H_2_val : H 2 = 3/2 := by norm_num [H]
lemma H_3_val : H 3 = 11/6 := by norm_num [H]
lemma H_4_val : H 4 = 25/12 := by norm_num [H]

end SmallCases

end YD
end CCM
