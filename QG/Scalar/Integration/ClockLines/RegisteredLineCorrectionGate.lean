import QG.Scalar.Fields.Energy.Traces.PhysicalTraceHighEnergyRead
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarRegisteredThrough
import QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! Transfer the registered collar germs to the signed high-band path representatives. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Canonical.ClockMargins
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open private physical_mem_screenSpace from QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- On the full gate of each sufficiently large dyad, the signed high-band
representatives of both paths preserve the collar germ and exterior margin. -/
theorem lineCorrection_gate {s : Schedule} {J : ℝ} {a : Canonical.BH.Pair J}
    {V : RegisteredFractionInstallation a s} {F : ℕ → Amp → ℝ}
    (B : NativeCollarInstallationThrough 4 a V F) (P : FittedPath s a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy V.stage F) :
    ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) → ∀ f : Bool,
        let u := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        ∃ x : SignedFreeNativeBand (s.band j),
          frameRep x =ᵐ[volume] registeredTrace_highBand (s.band j) u ∧
          (∀ y ∈ closedBall (0 : Space3) (s.band j),
            B.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (V.stage j) (DS.translate y (frameRep x)))]
              nativeCollarLiteralQuotient (V.stage j) (F j)) ∧
          ∀ y ∉ closedBall (0 : Space3) (s.band j),
            probePower (V.stage j).probe ((V.stage j).project (DS.translate y (frameRep x))) ≤
              (V.stage j).edge / 2 := by
  obtain ⟨j₀, hGerms⟩ := B.fullGerm P hP
  obtain ⟨j₁, hBand⟩ := eventually_atTop.mp ((s.slow s.band (by simp)).1.eventually_ge_atTop 2)
  refine ⟨max j₀ j₁, fun i => ?_⟩
  filter_upwards [hGerms i, P.follows i, eventually_gt_atTop (0 : ℝ)] with
    R hRGerm hFollows hRpos t ht j hj hGate f u
  have hAmp : Amplitude (toAmp units (regularHeatScheduledPath (referencePath a) P.z f i R t)) := by
    cases f
    · exact ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.2.1
    · exact (hFollows t ht).2.1
  have hu : Amplitude u := NativePlaneLocality.amplitude_native hRpos j hAmp
  let w : screenSpace := ⟨ampLp u, physical_mem_screenSpace hu⟩
  let x := signedFreeNativeHighBand (s.band j) w
  have hRep : frameRep w =ᵐ[volume] u := frameRep_ampLp hu
  have hHigh : frameRep x =ᵐ[volume] registeredTrace_highBand (s.band j) u := by
    apply (signedFreeNativeHighBand_read (s.band j) w).trans
    filter_upwards [hRep] with k hk
    by_cases h : ‖k‖ ≤ (s.band j) ^ 2 <;> simp [registeredTrace_highBand, h, hk]
  let S := V.stage j
  have hLabel (y : Space3) : nativeCollarProjectedLabel S (DS.translate y (frameRep x)) =
      nativeCollarProjectedLabel S (DS.translate y u) :=
    (physicalTrace_translate_projected_congr S y hHigh).trans
      (registeredTrace_highBand_projectedLabel S (V.modes j) (hBand j ((le_max_right _ _).trans hj)) u y)
  have hProject (y : Space3) : S.project (DS.translate y (frameRep x)) = S.project (DS.translate y u) :=
    congrArg (amplitude S) ((nativeCollarEnergyCoordinates S).injective (hLabel y))
  obtain ⟨hIn, hExt⟩ := hRGerm t ht j ((le_max_left _ _).trans hj) hGate f
  refine ⟨x, hHigh, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hLabel y]
    exact hIn y hy
  · rw [hProject y]
    exact hExt y hy

end QG.Scalar.Integration.RegisteredClockBlocks
