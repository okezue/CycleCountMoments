import Mathlib.Tactic
import CycleCountMoments.Basic
import CycleCountMoments.ContentPoly
import CycleCountMoments.ModelA
import CycleCountMoments.BetaIdentities

open Finset BigOperators

noncomputable section

namespace CCM

section SmallCaseVerification

example : H 1 = 1 := by norm_num [H]
example : H 2 = 3/2 := by norm_num [H]
example : H 3 = 11/6 := by norm_num [H]
example : H 4 = 25/12 := by norm_num [H]
example : H 5 = 137/60 := by norm_num [H]

example : Hg 2 1 = 1 := by norm_num [Hg]
example : Hg 2 2 = 5/4 := by norm_num [Hg]

example : oddH 0 = 1 := by rfl
example : oddH 1 = 4/3 := by norm_num [oddH]
example : oddH 2 = 23/15 := by norm_num [oddH]

example : ff (3 : ℚ) 0 = 1 := by rfl
example : ff (3 : ℚ) 1 = 3 := by norm_num [ff]
example : ff (3 : ℚ) 2 = 6 := by norm_num [ff]
example : ff (3 : ℚ) 3 = 6 := by norm_num [ff]

example : Bfn 1 1 = 1 := by norm_num [Bfn]
example : Bfn 2 1 = 1/2 := by norm_num [Bfn]
example : Bfn 1 2 = 1/2 := by norm_num [Bfn]

end SmallCaseVerification

section IdentityVerification

example (h h2 : ℚ) : h^2 - h2 + h - 0 - 0 = h^2 - h2 + h := by ring

end IdentityVerification

section YDVerification

example : (YD.triv 3 (by omega)).sz = 3 := by native_decide
example : (YD.triv 3 (by omega)).nr = 1 := by native_decide
example : (YD.triv 3 (by omega)).dcount = 0 := by native_decide

example : (YD.hk 4 0 (by omega) (by omega)).sz = 4 := by native_decide
example : (YD.hk 4 0 (by omega) (by omega)).dcount = 0 := by native_decide

example : (YD.hk 4 1 (by omega) (by omega)).dcount = 1 := by native_decide
example : (YD.hk 4 2 (by omega) (by omega)).dcount = 1 := by native_decide
example : (YD.hk 4 3 (by omega) (by omega)).dcount = 1 := by native_decide

example : (YD.hk 5 1 (by omega) (by omega)).dcount = 1 := by native_decide
example : (YD.hk 5 2 (by omega) (by omega)).dcount = 1 := by native_decide

example : (YD.triv 4 (by omega)).cpoly 1 = 24 := by native_decide
example : (YD.triv 5 (by omega)).cpoly 1 = 120 := by native_decide

example : (YD.hk 4 1 (by omega) (by omega)).cpoly 1 = 0 := by native_decide
example : (YD.hk 4 2 (by omega) (by omega)).cpoly 1 = 0 := by native_decide
example : (YD.hk 5 1 (by omega) (by omega)).cpoly 1 = 0 := by native_decide

end YDVerification

section EsymVerification

example : esym [1, 2, 3] 0 = 1 := by native_decide
example : esym [1, 2, 3] 1 = 6 := by native_decide
example : esym [1, 2, 3] 2 = 11 := by native_decide
example : esym [1, 2, 3] 3 = 6 := by native_decide

example : esym [0, 1, 2] 2 = 2 := by native_decide

end EsymVerification

end CCM
