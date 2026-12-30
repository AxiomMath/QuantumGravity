import QG.Scalar.Scattering.Reserves.FittedFibreEnvelope
import QG.Scalar.Scattering.Reserves.FittedFibreDefect

/-! The physical reserve envelope discharges the reserve premise of the
ambient adjoint free-limit criterion on the represented fibre sum. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open CellReserve RadialDelay LogMass

local notation "K" => internalFibreHilbert

/-- The fitted physical splice gives ambient adjoint decay at both time
ends from decay of the projected trial-minus-target operator. -/
theorem fittedFibreAdjoint_decaysOnFree_of_physicalSplices
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre] {c : Constants} {M : UpperMesh}
    (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (j : ℕ) (m : Option ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (F T U : Op x.H)
    (hFVac : F * x.F.number.P {(0 : ℝ)} = 0) (hUVac : U * x.F.number.P {(0 : ℝ)} = 0)
    (hAdj : Commute F.adjoint (x.F.number.P {(0 : ℝ)}))
    (hTN : Commute T (x.F.number.P {(0 : ℝ)})) (hUN : Commute U (x.F.number.P {(0 : ℝ)}))
    (A X Z : Space3 → Op K) (L Q B : ℤ → Bool → Space3 → Op K)
    (hArep : ∀ v, trialPositiveBundle x (trialPositiveRestrict x F.adjoint hAdj v) =ᵐ[volume]
      fun P => (A P).adjoint (trialPositiveBundle x v P))
    (hXrep : ∀ v, trialBundleLift x (trialPositiveRestrict x T hTN) v =ᵐ[volume] fun P => X P (v P))
    (hZrep : ∀ v, trialBundleLift x (trialPositiveRestrict x U hUN) v =ᵐ[volume] fun P => Z P (v P))
    (hA : ∀ᵐ P ∂volume, ∀ s odd, A P * (physicalAxialAction P).classProjection (-s) odd = L s odd P)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hSplice : ∀ᵐ P ∂volume, ∀ s odd,
      let D := (physicalAxialAction P).classProjection (-s) odd
      let R := if eligible c M j P then fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P else 0
      FourReserveCellPolar (D * X P) (D * Z P) R (Q s odd P) (B s odd P) a ∧
        (L s odd P).adjoint * L s odd P = D * X P ∧
        L s odd P * (L s odd P).adjoint = D * Z P ∧
        L s odd P * Q s odd P = B s odd P)
    (hTrialDiff : CellFrame.decaysOnFree x (T - U)) : CellFrame.decaysOnFree x (F.adjoint - U) := by
  obtain ⟨S, Y, hSN, hReserve, hYrep, hR⟩ := exists_fittedFibreReserveEnvelope x C ϑ j m hfloor
  let R (s : ℤ) (odd : Bool) (P : Space3) : Op K :=
    if eligible c M j P then fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P else 0
  exact fittedFibreAdjoint_decaysOnFree_of_splices x F T U S hFVac hUVac hAdj hTN hUN hSN
    A X Z Y L R Q B hArep hXrep hZrep hYrep hA hR ha hSplice hTrialDiff hReserve

end QG.Scalar.Scattering
