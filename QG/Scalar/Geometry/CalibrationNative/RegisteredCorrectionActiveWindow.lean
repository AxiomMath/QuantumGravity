import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionCommonClockSeed
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRegisteredPrices
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows

/-! The paid coherent correction in the closed regular compression. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition
open ScalarModel.BH hiding Compression Windows
open Canonical.BH (Compression)
open Canonical.BH.FractionSymbol
open QG.Scalar.Fields QG.Scalar.Integration PhysicalCorrectionSeed
open NativeCountPair PhysicalCorrectionCappedRemoval
open private regularPairing_diagonal_window from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows

set_option autoImplicit false

/-- Install the seed in the canonical regular closed form with the original
placement guard. The two-sided active-energy sandwich is chosen together with
the compression. Its form uses the same three narrow spatial entries and the
same reciprocal physical volume as the wide seed. -/
theorem registeredCorrection_compression_exists {c : Constants} {x : Realized c}
    {J : ℝ} {s : Schedule} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hs : 0 < s.floor) (hJ : 0 < J)
    (baseMin : ℝ) (energy wide counts : Plateau)
    (hNest : ∀ j, 2 * energy.edge j ≤ wide.edge j) (stage : ∀ j, Stage s j)
    (taper : ℕ → ℝ → ℝ) (htaper : ∀ j, Measurable (taper j))
    (fit : ∀ j, QG.Scalar.Geometry.NativeAntiWickCoherent.MeshSpace (stage j).modes → ℝ) (hFit : ∀ j, ContDiff ℝ 2 (fit j))
    (hCompact : ∀ j, HasCompactSupport (fit j))
    (Z : ℕ → Op x.H) (hZ : ∀ j, IsSelfAdjoint (Z j))
    (A : ∀ j, RegularCutPairAnalysis x.H (Fin (stage j).count))
    (hRows : ∀ j, RegularCutPairRealizes S c s j wide
      (fun i => dilate (length c (r j)) ((stage j).probe i)) (A j))
    (M : ℕ → Op x.H)
    (B V : ℕ → x.H.E →L[ℂ] RemovalSpace)
    (hAdj : ∀ j, IsSelfAdjoint
      (correctionSeed S c.hbar (length c (r j)) (M j) (B j) (V j) (A j)))
    (hSlow : subpower atTop r
      (fun j => ‖correctionSeed S c.hbar (length c (r j)) (M j) (B j) (V j) (A j)‖) 0) :
    let L j := length c (r j)
    let Q j := registeredAntiWickModes c j (stage j).modes
    let symbol (j : ℕ) : QG.Scalar.Geometry.NativeAntiWickCoherent.MeshSpace (Q j) → ℝ := fun w => ((L j) ^ 3)⁻¹ * fit j w
    let smooth (j : ℕ) : ContDiff ℝ 2 (symbol j) := by
      change ContDiff ℝ 2 (fun w : QG.Scalar.Geometry.NativeAntiWickCoherent.MeshSpace (stage j).modes =>
        ((L j) ^ 3)⁻¹ * fit j w)
      exact contDiff_const.mul (hFit j)
    let compact (j : ℕ) : HasCompactSupport (symbol j) := (hCompact j).mul_left
    let K j := regularTransportedEnergyFitSeed S (Q j) c s j c.hbar c.quantum
      (taper j) (htaper j) wide (symbol j) (smooth j) (compact j) (A j)
    let D j := correctionSeed S c.hbar (length c (r j)) (M j) (B j) (V j) (A j)
    ∃ d : Compression x J s, baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧
      d.guard.w = selectorWeight ∧ GuardInput S d.guard d.P d.G ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧ regularFormPriceBounds d.P d.C ∧
      ∀ j,
        let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window x.F.number j ((r j) ^ 2)
        let C (i k : Fin (stage j).count) (w : x.H.E) (y : Space3) := spatialTranslation S c.hbar y (A j i k (T w) y)
        RegularCutPairRealizes S c s j energy
          (fun i => dilate (L j) ((stage j).probe i)) (fun i k => (A j i k).comp T) ∧
        (d.windows.fit j).operator = everywhere (T * K j * T) ∧
          d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U ∧
          ∀ u v,
            ⟪u, d.windows.correction j v⟫_ℂ =
              (((length c (r j)) ^ 3)⁻¹ : ℝ) • ∑ i, ∑ k, ∫ y : Space3,
                ⟪C i k u y, M j (C i k v y)⟫_ℂ +
                  ⟪B j (C i k u y), V j (C i k v y)⟫_ℂ +
                  ⟪V j (C i k u y), B j (C i k v y)⟫_ℂ := by
  intro L Q symbol smooth compact K D
  have hK (j : ℕ) : IsSelfAdjoint (K j) := regularTransportedEnergyFitSeed_selfAdjoint ..
  obtain ⟨d, hBase, hSteps, hw, hGuard, hEnergy, hCounts, hPrice, hSeeds⟩ :=
    regularCompressionWithPrice_exists S hF hs hJ baseMin energy counts K D Z hK hAdj hZ hSlow
  refine ⟨d, hBase, hSteps, hw, hGuard, hEnergy, hCounts, hPrice, ?_⟩
  intro j T U C
  obtain ⟨hFit, hCorrection, hZ'⟩ := hSeeds j
  refine ⟨?_, hFit, hCorrection, hZ', fun u v => ?_⟩
  · have hT : T = energy.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 :=
      (regularPairing_diagonal_window d.windows S hF j).trans (by rw [hEnergy])
    rw [hT]
    exact regularCutPairRealizes_narrow S c s j energy wide (hNest j) _ (A j) (hRows j)
  rw [hCorrection]
  exact correctionSeed_narrow_entry S c.hbar (length c (r j)) (M j) (B j) (V j) (A j)
    T (plateauWindow_spec d.windows.energy (d.windows.activeEnergy j) j 1).1 u v

end QG.Scalar.Geometry
