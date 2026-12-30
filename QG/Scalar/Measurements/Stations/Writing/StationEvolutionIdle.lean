import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.Fields.Reconstruction.StrongSourceODE

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Records (left_of_commute split_commute)
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-- An evolution generated on the first leg stays in that leg's operator algebra. -/
theorem stationEvolutionIdle {H I Y : Hilbert} (J : Split H I Y)
    (z : I.E) (hz : ‖z‖ = 1) (G : ℝ → Op H) (hG : ∀ t, (G t).adjoint = -G t)
    (V : ℝ → Unitary Y Y) (a : ℝ) (ha : ∀ v, V a v = v)
    (hd : ∀ s v, HasDerivAt (fun r => V r v) (J.left.pull (G s) (V s v)) s) (t : ℝ) :
    ∃ A : Op H, J.left.pull A = unitaryOp (V t) := by
  let B (s : ℝ) := J.left.pull (G s)
  have hSkew (s : ℝ) : (B s).adjoint = -B s :=
    (pullAdjoint J.left.toOperation _).symm.trans (by rw [hG, map_neg])
  have hIdle (X : Op I) : Commute (unitaryOp (V t)) (J.right.pull X) := by
    let Q := J.right.pull X
    apply ContinuousLinearMap.ext
    intro v
    change V t (Q v) = Q (V t v)
    have hRight (s : ℝ) :
        HasDerivAt (fun r => Q (V r v)) (B s (Q (V s v))) s := by
      have hSwap : Q (B s (V s v)) = B s (Q (V s v)) :=
        DFunLike.congr_fun (split_commute J (G s) X).symm.eq _
      rw [← hSwap]
      exact (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s v)
    exact congrFun (skewODE_unique hSkew (fun s => hd s (Q v)) hRight
      (by rw [ha, ha])) t
  exact ⟨sandwich (pairWith J z) (unitaryOp (V t)), left_of_commute J z hz _ hIdle⟩

end QG.Scalar.Measurements.Stations
