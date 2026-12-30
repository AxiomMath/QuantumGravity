import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceMotion
import QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion
import QG.Spectral.Forms

/-! Radial motion preserves the installed distance mean on the simultaneous cuts. -/

noncomputable section

open MeasureTheory QG.Spectral

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Scattering

set_option autoImplicit false

/-- On the simultaneous number and rounded-energy cut, the first moment of
any installed distance spectrum is invariant under radial motion. -/
theorem lineDistance_mean {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (M : RadialMotion) (j : ℕ) (L : Spectrum x.H)
    (hL : Guard.distance g j L) (N : ℕ) (v : x.H.E)
    (hN : x.F.number.P (Set.Iic (N : ℝ)) v = v)
    (hA : g.a.P (Set.Iic (N : ℝ)) v = v) : rawMean L (M.act x v) = rawMean L v := by
  have hmN : x.F.number.P (Set.Iic (N : ℝ)) (M.act x v) = M.act x v := M.count hN
  have hmA : g.a.P (Set.Iic (N : ℝ)) (M.act x v) = M.act x v :=
    (lineGuard_rounded_motion g M measurableSet_Iic v).trans (congrArg (M.act x) hA)
  obtain ⟨y, hy, hSum⟩ := hL.2.2 N v hN hA
  obtain ⟨w, hw, hmSum⟩ := hL.2.2 N (M.act x v) hmN hmA
  change (∫ e, e ∂L.law (M.act x v)) = ∫ e, e ∂L.law v
  rw [← operatorPair hw, ← operatorPair hy]
  exact hmSum.unique (by simpa only [lineDistance_motion x M] using hSum)

end QG.Scalar.Integration.RegisteredClockBlocks
