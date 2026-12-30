import QG.Scalar.Laboratory.Communication.Offers.MatchedProgramme
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleMeterPrice

/-! Polynomial graph prices for every carried row of the scaled programme. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The forward and adjoint prices are uniform over all scaled equipment,
working gauges, and programme rows at the selected stage. -/
theorem eventually_programmePrices {c : Constants} {x : Realized c}
    {w₀ : Field x} {n : ℕ} (E₀ : Equipment w₀ 1 n) (w : Field x) (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (E : Equipment w (physicalS j) n),
      E.D = ScaledSpares.stageOrdinary E₀ E →
      ∀ G : Unitary x.H x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
        ∀ Q ∈ E.ordinaryRows,
          RowPrice (physicalSpectrum x E₀.B) (priceDepth (StageIndex n) m) m
            ((j : ℝ)^d) (carry G Q) ∧
          RowPrice (physicalSpectrum x E₀.B) (priceDepth (StageIndex n) m) m
            ((j : ℝ)^d) (carry G Q).adjoint := by
  let k := 2 * priceDepth (StageIndex n) m + 3
  have hq := eventually_axisBudget
    (a := fun _ => E₀.modes.q) (g := E₀.modes.q)
    (fun i => ReferenceLabel.const (E₀.modes.skew.1 i).1 (E₀.axes_weighted i).1) k
  have hp := eventually_axisBudget
    (a := fun _ => E₀.modes.p) (g := E₀.modes.p)
    (fun i => ReferenceLabel.const (E₀.modes.skew.1 i).2 (E₀.axes_weighted i).2) k
  obtain ⟨d, hPrice⟩ := eventually_meterPrices E₀.a E₀.B E₀.b E₀.hx w
    (StageIndex n) m n E₀.positive
  refine ⟨d, ?_⟩
  filter_upwards [hq, hp, hPrice] with j hqj hpj hPricej
  intro E hD G hG Q hQ
  obtain ⟨hqScale, hpScale⟩ := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have hLadders : PhysicalLadders w j E₀.modes.q E₀.modes.p E.modes.toColumns := by
    refine ⟨?_, ?_⟩
    · rw [← hqScale, ← hpScale]
      exact E.modes.skew
    · intro i
      change ladderAt E.modes.toColumns (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.Φ ((dilate (physicalS j) ∘ E₀.modes.q) i))
        (w.Φ ((dilate (physicalS j) ∘ E₀.modes.p) i)) i
      rw [← hqScale, ← hpScale]
      exact E.modes.numbers i
  have hDials (P : Pilot (StageIndex n)) : Nonempty (Dials E.modes P) := by
    obtain ⟨T, _⟩ := QG.Scalar.Laboratory.labJointPilotMeters_exists E.a E.B E.b E.hx E.modes P
    exact ⟨T.physical⟩
  obtain ⟨M⟩ := E₀.exists_matchedProgramme E E.modes hG hDials hD hQ
  refine hPricej hqj.2.1 hpj.2.1 E.modes.toColumns hLadders M.pilot M.physical ?_
    ⟨M.occupations, M.weight, M.physical_write⟩ (carry G Q) M.physical_match.mem_rows.1
  intro i s hs
  rw [M.physical_joint, M.physicalDials.read i s hs, hqScale]
  rfl

end QG.Scalar.Measurements.Laboratory
