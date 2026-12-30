import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionRegisteredProbe
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalPair

/-! Wide pair analyses for the active rows of the registered line. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields Canonical.BH.FractionSymbol
open Geometry.NativeFractionPairOperator (native_pair_probe_norm_price)

set_option autoImplicit false

private def emptyProbeStage {s : Schedule} {j : ℕ} (D : Stage s j) : Stage s j :=
  { D with
    count := 0
    probe := Fin.elim0
    probes := fun i => Fin.elim0 i
    radial := fun i => Fin.elim0 i
    centredPower := by
      intro z _ y
      simp [probePower] }

/-- The auxiliary pair-sum stages agree with the installed stages at every
active label and use empty probe sets below the floor. The retained probe
budget supplies the annulus for the literal wide pair analysis. -/
theorem lineWide_rows {H : Hilbert} (Q : Sectors H) (c : Constants)
    {J : ℝ} {a : Canonical.BH.Pair J} {s base : Schedule}
    (V : RegisteredFractionInstallation a s)
    (G : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
    (hBank : ∀ j, (G (s.m j)).stageMatches (V.stage j))
    (hOuter : ∀ j ≥ s.floor, (G (s.m j)).fixedCost ≤ 2 * s.band j)
    (wide : Plateau) :
    ∃ (S : ∀ j, Stage s j) (lower : ℕ → ℝ) (A : ∀ j, RegularCutPairAnalysis H (Fin (S j).count)),
      (∀ j ≥ s.floor, S j = V.stage j) ∧
      (∀ j < s.floor, (S j).count = 0) ∧
      (∀ j, 0 < lower j) ∧
      subpower atTop r (fun j => (lower j)⁻¹) 0 ∧
      subpower atTop r (fun j => native_pair_probe_norm_price (S j)) 0 ∧
      (∀ j i k p, ‖k‖ ∉ Icc (lower j) ((s.band j)^2) → (S j).probe i k p = 0) ∧
      (∀ j, RegularCutPairRealizes Q c s j wide
        (fun i => dilate (length c (r j)) ((S j).probe i)) (A j)) := by
  obtain ⟨lower, hLower, hInv, hPrice, hClear⟩ :=
    regularPhysicalCorrection_registered_probe_clearance V
  let S (j : ℕ) : Stage s j :=
    if s.floor ≤ j then V.stage j else emptyProbeStage (V.stage j)
  have hActive (j : ℕ) (hj : s.floor ≤ j) : S j = V.stage j := ite_eq_left hj
  have hEmpty (j : ℕ) (hj : j < s.floor) : (S j).count = 0 := by
    dsimp only [S]
    rw [ite_eq_right (not_le.mpr hj)]
    rfl
  have hPriceS : subpower atTop r (fun j => native_pair_probe_norm_price (S j)) 0 := by
    intro ε hε
    filter_upwards [eventually_ge_atTop s.floor, hPrice ε hε] with j hj hBound
    rwa [hActive j hj]
  have hSupp (j : ℕ) : ∀ i k p, ‖k‖ ∉ Icc (lower j) ((s.band j)^2) → (S j).probe i k p = 0 := by
    by_cases hj : s.floor ≤ j
    · rw [hActive j hj]
      exact regularPhysicalCorrection_probe_annulus_of_paid_outer (G (s.m j)) (hBank j)
        (hClear j) (hOuter j hj)
    · intro i
      exact Fin.elim0 (Fin.cast (hEmpty j (lt_of_not_ge hj)) i)
  have hPair (j : ℕ) : ∃ A : RegularCutPairAnalysis H (Fin (S j).count),
      RegularCutPairRealizes Q c s j wide
        (fun i => dilate (length c (r j)) ((S j).probe i)) A := by
    obtain ⟨A, hA, _, _⟩ := regularPhysicalEnergyFit_wide_pair Q c (S j) wide (hLower j) (hSupp j)
    exact ⟨A, hA⟩
  choose A hA using hPair
  exact ⟨S, lower, A, hActive, hEmpty, hLower, hInv, hPriceS, hSupp, hA⟩

end QG.Scalar.Integration.RegisteredClockBlocks
