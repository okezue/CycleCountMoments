import Mathlib.Tactic
import CycleCountMoments.Basic
import CycleCountMoments.ContentPoly

open Finset BigOperators

noncomputable section

namespace CCM

section AlgebraicIdentities

theorem var_identity (h h2 u v : ℚ) :
    (h^2 - h2 - 2*v + h - u) - (h - u)^2 =
    h - h2 - 2*v + (2*h - 1)*u - u^2 := by ring

theorem mu3_identity (h h2 h3 u v w : ℚ) :
    let ec := h - u
    let ec2 := h^2 - h2 + h - 2*v - u
    let ec3 := h^3 - 3*h*h2 + 2*h3 + 3*(h^2 - h2) + h - 6*v - u - 3*w
    ec3 - 3*ec2*ec + 2*ec^3 =
    -3*h^2*u + 6*h*u^2 + 6*h*u + 6*h*v + h - 3*h2*u - 3*h2 + 2*h3 -
    2*u^3 - 3*u^2 - 6*u*v - u - 6*v - 3*w := by ring

theorem ord2_from_fact (h h2 v u : ℚ) :
    (h^2 - h2 - 2*v) + (h - u) =
    h^2 - h2 + h - 2*v - u := by ring

theorem ord3_from_fact (h h2 h3 v u w : ℚ) :
    (h^3 - 3*h*h2 + 2*h3 - 3*w) + 3*(h^2 - h2 - 2*v) + (h - u) =
    h^3 - 3*h*h2 + 2*h3 + 3*h^2 - 3*h2 + h - 6*v - u - 3*w := by ring

end AlgebraicIdentities

section TwoLongCycles

theorem two_ncycles_formula (n : ℕ) (hn : 2 ≤ n) :
    H n + 1/(↑n+1 : ℚ) - (-1)^(n+1) / (↑n * (↑n+1)) =
    H n + (1 + (-1)^n) / (↑n * (↑n + 1)) + 1/(↑n+1) -
    (1 + (-1)^n) / (↑n * (↑n + 1)) + (-1)^n / (↑n * (↑n + 1)) := by
  ring

theorem two_ncycles_even_case (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    H n + 1/(↑n+1 : ℚ) + 1/(↑n * (↑n+1)) = H n + 1/↑n := by
  have hne : (↑n : ℚ) ≠ 0 := by positivity
  have hn1 : (↑n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem two_ncycles_odd_case (n : ℕ) (hn : 3 ≤ n) (ho : ¬Even n) :
    H n + 1/(↑n+1 : ℚ) - 1/(↑n * (↑n+1)) = H n + (↑n - 1)/(↑n * (↑n + 1)) := by
  have hne : (↑n : ℚ) ≠ 0 := by positivity
  have hn1 : (↑n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end TwoLongCycles

section BetaSymmetry

theorem beta_symm (a b : ℕ) : Bfn a b = Bfn b a := by
  simp [Bfn]
  ring

end BetaSymmetry

section K2Odd

lemma oddH_sum (p : ℕ) :
    oddH p = ∑ r ∈ Finset.range (p+1), (1 : ℚ)/(2*↑r+1) := by
  induction p with
  | zero => simp [oddH]
  | succ p ih =>
    rw [oddH, ih, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast; ring

end K2Odd

end CCM
