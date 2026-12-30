import QG.Scalar.Integration.ClockLines.RegisteredLineFit
import QG.Scalar.Integration.ClockLines.RegisteredLineWideRows
import QG.Scalar.Integration.ClockLines.RegisteredLineRawPrice
import QG.Scalar.Integration.ClockLines.RegisteredLinePhysicalCompression

/-! The raw fit and its average on the rows shared with the counterterm. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Fields Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.NativeAntiWickCoherent (MeshSpace)
open QG.Scalar.Geometry.NativeFractionPairOperator (native_pair_probe_norm_price)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ} {L : LineLaunch D N}
  {c : Constants} {wide : Plateau}

local notation "Q" => completedSectors

/-- Inert rows have no pairs. Every live row is the original stage. -/
structure LineWide (L : LineLaunch D N) (c : Constants) (wide : Plateau) where
  stage : ∀ j, Stage (D.schedule N) j
  lower : ℕ → ℝ
  rows : ∀ j, RegularCutPairAnalysis completedHilbert (Fin (stage j).count)
  live : ∀ j ≥ (D.schedule N).floor, stage j = L.V.stage j
  early : ∀ j < (D.schedule N).floor, (stage j).count = 0
  positive : ∀ j, 0 < lower j
  slow : subpower atTop r (fun j => (lower j)⁻¹) 0
  probes : subpower atTop r (fun j => native_pair_probe_norm_price (stage j)) 0
  support : ∀ j i k p, ‖k‖ ∉ Icc (lower j) (((D.schedule N).band j)^2) → (stage j).probe i k p = 0
  realizes : ∀ j, RegularCutPairRealizes Q c (D.schedule N) j wide
    (fun i => dilate (length c (r j)) ((stage j).probe i)) (rows j)

theorem LineLaunch.wideRows (L : LineLaunch D N) (c : Constants) (wide : Plateau) :
    Nonempty (LineWide L c wide) := by
  obtain ⟨S, b, rows, live, early, pos, slow, price, supp, legs⟩ :=
    lineWide_rows Q c L.V L.bank L.matchesStage L.outer wide
  exact ⟨⟨S, b, rows, live, early, pos, slow, price, supp, legs⟩⟩

/-- The cube factor converts the spatial integration to physical coordinates. -/
def LineFit.physical (B : LineFit L) (c : Constants) (j : ℕ) :
    MeshSpace (L.V.stage j).modes → ℝ :=
  fun w => ((length c (r j))^3)⁻¹ * B.symbol j w

theorem LineFit.physical_smooth (B : LineFit L) (c : Constants) (j : ℕ) :
    ContDiff ℝ 2 (B.physical c j) :=
  ((B.smooth j).const_smul (((length c (r j))^3)⁻¹)).of_le (by decide)

theorem LineFit.physical_compact (B : LineFit L) (c : Constants) (j : ℕ) :
    HasCompactSupport (B.physical c j) := (B.compact j).mul_left

def LineFit.seed (B : LineFit L) (W : LineWide L c wide) (j : ℕ) : Op completedHilbert :=
  let S := L.V.stage j
  regularTransportedEnergyFitSeed Q (registeredAntiWickModes c j S.modes)
    c (D.schedule N) j c.hbar c.quantum S.taper (lineTaper_measurable S) wide
    (B.physical c j) (B.physical_smooth c j) (B.physical_compact c j) (W.rows j)

/-- The order-zero and order-two mesh prices pay the transported seed
and its parity and Haar average at the registered scale. -/
theorem LineFit.seed_price (B : LineFit L) (W : LineWide L c wide) :
    subpower atTop r (fun j => ‖B.seed W j‖) 0 ∧
    subpower atTop r (fun j => ‖lineAverage Q (B.seed W j)‖) 0 := by
  have h : subpower atTop r (fun j => ‖B.seed W j‖) 0 := by
    refine lineRaw_price (x := (elementaryInputs c).witness) L.V Q rfl wide
      (fun j => (L.V.stage j).taper) (fun j => lineTaper_measurable _)
      W.stage W.lower W.positive W.support W.slow W.probes W.rows W.realizes
      B.symbol (fun j => (B.smooth j).of_le (by decide)) B.compact
      (fun j => B.price j 0) (fun j => B.price j 2)
      (fun j => B.nonneg j 0) (fun j => B.nonneg j 2) ?_
      (fun j => B.bound j 2 (by decide)) (B.slow 0) (B.slow 2)
    intro j z
    simpa only [norm_iteratedFDeriv_zero] using B.bound j 0 (by decide) z
  exact ⟨h, lineAverage_subpower Q (B.seed W) h⟩

end QG.Scalar.Integration.RegisteredClockBlocks
