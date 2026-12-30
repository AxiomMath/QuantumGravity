import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCommonBank
import QG.Scalar.Integration.Calibration.RegisteredFractionInstallation

/-! The annular clearance on the original registered fraction bank. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Integration QG.Scalar.Geometry.NativeFractionPairOperator

/-- The registered launch cost pays for the reciprocal lower annular
edge on the very probes used in the fitted energy and the fraction.
The index comparison preserves the literal, undilated Fourier probes. -/
theorem regularPhysicalCorrection_registered_probe_clearance {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (V : RegisteredFractionInstallation a s) :
    ∃ lower : ℕ → ℝ, (∀ j, 0 < lower j) ∧
      subpower atTop r (fun j => (lower j)⁻¹) 0 ∧
      subpower atTop r (fun j => native_pair_probe_norm_price (V.stage j)) 0 ∧
      ∀ j i k, ‖k‖ ≤ lower j → (V.stage j).probe i k = 0 := by
  obtain ⟨base, F, hMatch, hPaid⟩ := V.bank
  let T (j : ℕ) := (F (s.m j)).template
  choose lower hLower K hK hInv hKle hOff hMoment using
    fun j => registeredLaunchProbeCost_spec (T j)
  refine ⟨lower, hLower, ?_, V.pairPrice, ?_⟩
  · apply regularHeatScheduledTube_subpower_of_paid_depth s
    exact hPaid.mono fun j hj => ⟨inv_nonneg.mpr (hLower j).le, (hInv j).trans hj⟩
  · intro j
    exact (regularEnergyGate_probeMatch_of_stageMatches _ (hMatch j)).clearance (hOff j)

/-- The outer support cost keeps the original probes inside the upper
energy band. The lower clearance may be chosen independently from the
registered launch cost. -/
theorem regularPhysicalCorrection_probe_annulus_of_paid_outer {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {base s : Schedule} {j m : ℕ} {T : Stage base 0}
    (B : RegularHeatScheduledTubeDepthProbeBudget a T m) {S : Stage s j}
    (hMatch : B.stageMatches S) {lower : ℝ}
    (hOff : ∀ i k, ‖k‖ ≤ lower → S.probe i k = 0)
    (hOuter : B.fixedCost ≤ 2 * s.band j) :
    ∀ i k p, ‖k‖ ∉ Icc lower ((s.band j)^2) → S.probe i k p = 0 := by
  intro i k p hOutside
  by_cases hLower : ‖k‖ ≤ lower
  · rw [hOff i k hLower]
    rfl
  have hBand : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hOuterBand : B.outer ≤ (s.band j)^2 := by
    have hPay := B.fixedCost_bounds.2.1.trans hOuter
    nlinarith only [hPay, hBand, sq_nonneg (s.band j - 1)]
  have hk : B.outer < ‖k‖ := hOuterBand.trans_lt <|
    lt_of_not_ge fun h => hOutside ⟨(lt_of_not_ge hLower).le, h⟩
  have hProbe := (regularEnergyGate_probeMatch_of_stageMatches _ hMatch).probe i
  rw [hProbe]
  exact congrFun (B.outerSupport (Fin.cast hMatch.1 i) k hk) p

end QG.Scalar.Fields
