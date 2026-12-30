import QG.Scalar.BlackHoles.Microscopic.Emission.MainPrefixFlight

/-! The closed score-window event in the original shifted observable law. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.TerminalWalkCalibration
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassFlight MainMassReference MainWordBlock MainGeometricSmallWindow

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The normalized shifted score sees exactly the original unscaled window of half-width
`width`, including both endpoints. Taking `shift = -log u` reproduces the old column at
bare eigenvalue `u`. -/
theorem observableLaw_shift_window_eq (g : Gates F d) (n m : ℕ)
    {R : ℝ} (hR : 0 < R) (shift width : ℝ) :
    (observableLaw g n m
      (fun w => centeredScore g n m R 0 w - (-shift) / R) : Measure ℝ).real
      (Icc (-width / R) (width / R)) =
        (scoreWindowMass g n m shift width).toReal := by
  rw [observableLaw_apply _ _ _ _ measurableSet_Icc]
  let : MeasurableSpace (WordPath n) := ⊤
  change (@PMF.toMeasure (WordPath n) ⊤ (walkLaw g n m)).real _ = _
  rw [measureReal_def, PMF.toMeasure_apply _ (by trivial : MeasurableSet _)]
  congr 1
  unfold scoreWindowMass
  apply tsum_congr
  intro w
  unfold walkLaw
  have h : w ∈ (fun w => centeredScore g n m R 0 w - (-shift) / R) ⁻¹'
      Icc (-width / R) (width / R) ↔
      |shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width := by
    simp only [mem_preimage, centeredScore, sub_zero]
    rw [← sub_div, mem_Icc, div_le_div_iff_of_pos_right hR, div_le_div_iff_of_pos_right hR, abs_le]
    ring_nf
  by_cases hw : |shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width
  · simp only [ite_eq_left hw, indicator_of_mem (h.mpr hw)]
    rfl
  · simp only [ite_eq_right hw, indicator_of_notMem (mt h.mp hw)]

/-- The full cut's window bound with the failed-prefix term paid by the
compact physical flight. Any real shift can be used. -/
theorem eventually_mainFlightCutScoreWindow (F : Barrier) (modes : Finset ModeIndex)
    (xlo xhi a H ρ rateMax K Y E error p : ℝ) (hxlo : 0 < xlo) (hxhi : xlo ≤ xhi)
    (ha : 0 < a) (hH : a ≤ H) (hρ : 0 < ρ) (hrate : ρ ≤ rateMax) (hK : 0 ≤ K)
    (hY : 0 < Y) (hE : 0 ≤ E) (herror : 0 < error) :
    ∃ M₀ C A B μlo μhi slopeMin : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 < μlo ∧ 0 < slopeMin ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        a ≤ d.low → d.high ≤ H → xlo ≤ d.x₀ → ρ ≤ d.rate → d.rate ≤ rateMax →
        d.list ⊆ modes → (d.list.card : ℝ) ≤ K → 2 * (2 * Real.pi / length₂ s) ≤ d.high - d.low →
        ∀ (g : Gates F d) (k n m : ℕ), 0 < n →
          IdleLaw.mass s m ≤ 2 * s.2.1 → IdleLaw.mass s m / s.2.1 ≤ xhi →
          ∀ {lo : ℝ} (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s m / s.2.1)),
            flight.eulerConstant ≤ E →
            d.x₀ + error + (n : ℝ) * (H * C * physicalStep s) ≤ lo →
            (k : ℝ) * physicalStep s ≤ Y → (k : ℝ) * physicalStep s ≤ flight.duration →
            ∀ (width shift : ℝ), 0 ≤ width →
              let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / s.2.1 ^ 2)
              let W := width + δ + d.rate * ((n : ℝ) * (H * C * length₂ s / s.2.1)) ^ 2 + Real.log 2
              scoreWindowMass g (n + k) m shift width ≤
                (ENNReal.ofReal ((2 * W / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))) +
                  ENNReal.ofReal (Real.exp δ - 1) + (n : ℝ≥0∞) * ENNReal.ofReal (11 * Real.exp (-4 * length₂ s))) +
                  ENNReal.ofReal (s.2.1 ^ (-p)) := by
  obtain ⟨Mw, C, A, B, μlo, μhi, slopeMin, hC, hA, hB, hμlo, hslope, hbound⟩ :=
    eventually_mainCutScoreWindow F modes xlo xhi a H ρ rateMax K hxlo hxhi ha hH hρ hrate hK
  have hH₀ : 0 ≤ H := ha.le.trans hH
  obtain ⟨Md, hdev⟩ :=
    eventually_deviationMass_le_rpow F modes ρ a xlo H K Y E error p hρ ha hxlo hH₀ hK hY hE herror
  refine ⟨max (max Mw Md) 1, C, A, B, μlo, μhi, slopeMin, hC, hA, hB, hμlo, hslope, ?_⟩
  intro s hmass d hlow hhigh hx hr hrateHi hmodes hcard hwidth g k n m hn hentry hxhi' lo flight
    hflight hlo hk htime width shift hw
  have hM : 0 < s.2.1 := zero_lt_one.trans_le ((le_max_right _ _).trans hmass)
  have hs : 0 ≤ spacing s := div_nonneg (by positivity) (mul_nonneg hM.le (sq_nonneg _))
  have hstep : 0 ≤ physicalStep s := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlo' := (le_add_of_nonneg_right (show 0 ≤ (n : ℝ) * (H * C * physicalStep s) by positivity)).trans hlo
  have hf := failedPrefixMass_le_of_flight g (k := k) hM hs hentry hxhi' flight hlo
  have heal := hdev ((le_max_right _ _).trans ((le_max_left _ _).trans hmass)) d
    hr hlow hx hhigh hcard hmodes g k m hentry flight hflight hlo' hk htime
  exact (hbound ((le_max_left _ _).trans ((le_max_left _ _).trans hmass)) d
    hlow hhigh hx hr hrateHi hmodes hcard hwidth g k n m hn width shift hw).trans
      (add_le_add le_rfl (hf.trans heal))

end QG.Scalar.Microscopic.MainPrefix
