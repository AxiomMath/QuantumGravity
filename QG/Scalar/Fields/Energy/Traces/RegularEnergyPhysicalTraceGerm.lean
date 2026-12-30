import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNative

/-! The translated integral germ is invariant under the choice of amplitude representative. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol NativePairCoherent
open ScalarModel.BH (Schedule)

variable {s : Schedule} {j : ℕ}

private theorem physicalTrace_translate_pair_congr (p : Amp) (y : Space3)
    {f g : Amp} (h : f =ᵐ[volume] g) :
    pairAmp p (DS.translate y f) = pairAmp p (DS.translate y g) := by
  simp only [← pairAmp_translate_probe]
  exact realFrame_pair_congr EventuallyEq.rfl h

private theorem physicalTrace_translate_label_congr (S : Stage s j) (y : Space3)
    {f g : Amp} (h : f =ᵐ[volume] g) :
    label S.modes (DS.translate y f) = label S.modes (DS.translate y g) := by
  ext i : 1
  exact physicalTrace_translate_pair_congr (S.modes.b i) y h

theorem physicalTrace_translate_projected_congr (S : Stage s j) (y : Space3)
    {f g : Amp} (h : f =ᵐ[volume] g) :
    nativeCollarProjectedLabel S (DS.translate y f) =
      nativeCollarProjectedLabel S (DS.translate y g) := by
  simp only [nativeCollarProjectedLabel, physicalTrace_translate_label_congr S y h]

/-- Recover the integral germ on the amplitude Hilbert space without
requiring its chosen representative to agree pointwise with the high-band
amplitude. Each translated probe and projected label depends only on the
Lebesgue almost-everywhere class. -/
theorem physicalTrace_amplitude_germ (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (hb : 2 ≤ s.band j) (β : NativeCollarEnergySpace S → ℝ) (F : Amp → ℝ)
    (u : Amp) (w : screenSpace) (hHigh : frameRep w =ᵐ[volume] registeredTrace_highBand (s.band j) u)
    (QH : Space3 → screenSpace →L[ℝ] NativeCollarEnergySpace S)
    (hQEq : ∀ y w, QH y w = nativeCollarProjectedLabel S (DS.translate y (frameRep w)))
    {K : ℝ} (hQ : ∀ y, ‖QH y‖ ≤ K) (hCont : Continuous (fun y => QH y w))
    (hInactive : ∀ p, nativeCollarPower S p ≤ S.edge → β p = 0)
    (hIn : ∀ y ∈ closedBall (0 : Space3) (s.band j),
      β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y u))] nativeCollarLiteralQuotient S F)
    (hExt : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2) :
    (fun v : screenSpace => ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep v))) ^ 2 *
        β (nativeCollarProjectedLabel S (DS.translate y (frameRep v)))) =ᶠ[𝓝 w]
    fun v => ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep v))) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
          (S.project (DS.translate y (frameRep v))) := by
  classical
  let rep (v : screenSpace) := Function.update (fun v : screenSpace => frameRep v) w
    (registeredTrace_highBand (s.band j) u) v
  have hre (v : screenSpace) : rep v =ᵐ[volume] frameRep v := by
    by_cases h : v = w
    · simpa only [rep, h, Function.update_self] using hHigh.symm
    · change Function.update (fun v : screenSpace => frameRep v) w
        (registeredTrace_highBand (s.band j) u) v =ᵐ[volume] frameRep v
      rw [Function.update_of_ne h]
  have hPow (v : screenSpace) (y : Space3) :
      regularEnergyProbePower S.probe (DS.translate y (rep v)) =
        regularEnergyProbePower S.probe (DS.translate y (frameRep v)) := by
    simp only [regularEnergyProbePower, physicalTrace_translate_pair_congr _ y (hre v)]
  have hProj (v : screenSpace) (y : Space3) :
      S.project (DS.translate y (rep v)) = S.project (DS.translate y (frameRep v)) := by
    change amplitude S (projectCoefficients S (label S.modes (DS.translate y (rep v)))) =
      amplitude S (projectCoefficients S (label S.modes (DS.translate y (frameRep v))))
    rw [physicalTrace_translate_label_congr S y (hre v)]
  have hEq (v : screenSpace) (y : Space3) :
      QH y v = nativeCollarProjectedLabel S (DS.translate y (rep v)) :=
    (hQEq y v).trans (physicalTrace_translate_projected_congr S y (hre v)).symm
  have hGerm := registeredTrace_native_integral_germ S hModes hb β F u w rep
    (Function.update_self ..) QH hEq hQ hCont hInactive hIn hExt
  simpa only [hPow, hProj, hQEq] using hGerm

end QG.Scalar.Fields
