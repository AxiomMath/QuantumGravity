import QG.Scalar.Fields.Newton.Activation.NewtonJetMultiply
import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn

/-! The signed jet of the ordered soft copy. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- The five signed input jets give the signed jet of the physical soft
copy, keeping both operator sandwiches in their prescribed order. -/
theorem newton_jet_softCopy {H : Hilbert} (S : Sectors H) (c : Constants)
    (bias gamma beta C : ℝ) :
    ∃ B ≥ (1 : ℝ), ∀ {L : ℝ} {f : Amp} {M W A E₀ Eν : Op H} {m w a e₀ eν : Amp → ℝ},
      1 ≤ L → NewtonSignedJet S c L f M m C → NewtonSignedJet S c L f W w C →
      NewtonSignedJet S c L f A a C → NewtonSignedJet S c L f E₀ e₀ C →
      NewtonSignedJet S c L f Eν eν C →
      NewtonSignedJet S c L f (movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν)
        (fun z => newtonCopyValue bias gamma beta (m z) (w z) (a z) (e₀ z) (eν z)) B := by
  let K := newtonJetFactor S c
  let cutPrice := K * (K * (1 + C) * C) * (1 + C)
  let energyPrice := K * (K * C * C) * C
  let middlePrice := (|bias| * C + |beta| * C) + energyPrice
  let outerPrice := K * (K * C * middlePrice) * C
  let P := (C + |gamma| * cutPrice) + outerPrice
  refine ⟨max 1 P, le_max_left _ _, ?_⟩
  intro L f M W A E₀ Eν m w a e₀ eν hL hm hw ha he₀ heν
  let one : Amp → ℝ := fun _ => 1
  have hComplement : NewtonSignedJet S c L f (1 - W) (one - w) (1 + C) := by
    simpa only [one_smul, abs_one] using ((NewtonSignedJet.const S c L f 1).sub hw)
  have hCut := ((hComplement.mul hm hL).mul hComplement hL).smul gamma
  have hEnergy := (ha.mul heν hL).mul ha hL
  have hMiddle := ((hm.smul bias).sub (he₀.smul beta)).sub hEnergy
  have hOuter := (hw.mul hMiddle hL).mul hw hL
  have hCopy := (hm.sub hCut).add hOuter
  have hValue :
      m - gamma • ((one - w) * m * (one - w)) + w * (bias • m - beta • e₀ - a * eν * a) * w =
        fun z => newtonCopyValue bias gamma beta (m z) (w z) (a z) (e₀ z) (eν z) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, one,
      newtonCopyValue]
    ring
  rw [← hValue]
  exact hCopy.mono (le_max_right _ _)

end QG.Scalar.Fields
