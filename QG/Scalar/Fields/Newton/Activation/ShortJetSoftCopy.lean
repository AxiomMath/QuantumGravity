import QG.Scalar.Fields.Newton.Activation.ShortJetProduct
import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn

/-! Joint graph estimates for the ordered soft copy. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- The five input estimates give the simultaneous bounds of the physical soft
copy, keeping both operator sandwiches in their prescribed order. -/
theorem short_jet_softCopy {H : Hilbert} (k : ℕ) (S : Sectors H) (c : Constants)
    (bias gamma beta C : ℝ) :
    ∃ B ≥ (1 : ℝ), ∀ {L : ℝ} {f : Amp} {M W A E₀ Eν : Op H} {m w a e₀ eν : Amp → ℝ},
      1 ≤ L → ShortJets k S c L f M m C → ShortJets k S c L f W w C →
      ShortJets k S c L f A a C → ShortJets k S c L f E₀ e₀ C →
      ShortJets k S c L f Eν eν C →
      ShortJets k S c L f (movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν)
        (fun z => newtonCopyValue bias gamma beta (m z) (w z) (a z) (e₀ z) (eν z)) B := by
  let K : ℝ := 5
  let cutPrice := K * (K * (1 + C) * C) * (1 + C)
  let energyPrice := K * (K * C * C) * C
  let middlePrice := (|bias| * C + |beta| * C) + energyPrice
  let outerPrice := K * (K * C * middlePrice) * C
  let P := (C + |gamma| * cutPrice) + outerPrice
  refine ⟨max 1 P, le_max_left _ _, ?_⟩
  intro L f M W A E₀ Eν m w a e₀ eν hL hm hw ha he₀ heν
  let one : Amp → ℝ := fun _ => 1
  have hComplement : ShortJets k S c L f (1 - W) (one - w) (1 + C) := by
    simpa only [one_smul, abs_one] using ((ShortJets.const k S c hL f 1).sub hw)
  have hCut := ((hComplement.mul hm).mul hComplement).smul gamma
  have hEnergy := (ha.mul heν).mul ha
  have hMiddle := ((hm.smul bias).sub (he₀.smul beta)).sub hEnergy
  have hOuter := (hw.mul hMiddle).mul hw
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
