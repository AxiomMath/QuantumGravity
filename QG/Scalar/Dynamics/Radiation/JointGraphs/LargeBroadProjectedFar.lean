import QG.Scalar.Dynamics.Radiation.Profiles.BroadContractions
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFar
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFarUncut
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadInterior
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadProjection

/-! Far-shell masks and the projected translation identity at the broad energy ceiling. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- At a far dyad the carrier exclusion agrees with the actual mask on both
faces of the full compressed shell. -/
theorem broad_far_full (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j (P : Op completedHilbert), NewtonColourMask c P →
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      ∀ {D : ℝ}, 0 ≤ D → D ≤ 2*l^(201/200 : ℝ) →
      ∀ i, l^(102/100 : ℝ) ≤ r (Z.window.d+i) →
      let S := Z.window.datedShell completedSectors (Y.U D) i
      Y.mask j i * S * Y.mask j i = P * S * P := by
  filter_upwards [broad_far_profile_wave Y hδ ha] with l hProfile
  intro j P hP hWave D hD hDMax i hi S
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q := E.P (Iic D)
  let M := Y.mask j i
  have hShell : Q * S * Q = S := Y.windows.project hD i
  have hQQ : Q * Q = Q := by
    change E.P (Iic D) * E.P (Iic D) = E.P (Iic D)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hRight : M * Q = P * Q := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : boundedEnergy (base c) D (Q v) := DFunLike.congr_fun hQQ v
    change M (Q v) = P (Q v)
    apply completedSectors.ext
    intro n
    filter_upwards [hProfile (boundedEnergy_mono hDMax hv) hi n, hWave n (Q v)]
      with k hMask hCarrier
    exact hMask.trans hCarrier.symm
  have hLeft : Q * M = Q * P :=
    ((Y.masks j i).energy measurableSet_Iic).eq.symm.trans
      (hRight.trans (hP.energy measurableSet_Iic).eq)
  change M * S * M = P * S * P
  calc
    _ = M * (Q * S * Q) * M := by rw [hShell]
    _ = (M * Q) * S * (Q * M) := by simp only [mul_assoc]
    _ = (P * Q) * S * (Q * P) := by rw [hRight, hLeft]
    _ = P * (Q * S * Q) * P := by simp only [mul_assoc]
    _ = _ := by rw [hShell]

/-- Projecting the laboratory output onto the intermediate cap gives the
exact far-shell translation, including the cubic action on the incident column. -/
theorem broad_projected_far (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (i : ℕ), L^(102/100 : ℝ) ≤ r (Z.window.d+i) →
      ∀ {y : Amp}, SmoothEnergy y → ∀ (hf : Amplitude (toAmp c y)) {G Q},
      BroadContractions cube Z.window i hL hf G Q →
      ∀ v : movingEnergyCore (completedSectors.fock c.hbar).energy,
        boundedEnergy (base c) (L^(201/200 : ℝ)) (completedSectors.scaling L v.1) →
      let f := toAmp c y
      let B := L^(201/200 : ℝ)
      let T := Z.window.datedShell completedSectors (Y.U (2*B)) i
      let S := completedSectors.scaling L
      let U := (completedSectors.displacement (L • f)).trans S
      let X := (base c).F.energy.P (Iic ((3/2)*B))
      let F := broadContracted L (newtonCubicScalar cube Z.window i L f/L^2) (newtonCubicLine c L G) Q
      X (T (U v.1)) = X (U (S.symm (T (S v.1))) + U (F v).1) := by
  filter_upwards [broad_far_uncut Y, broad_reference_band cube Z.window] with L hFar hBand
  intro hL i hi y hy hf G Q hContraction v hv f B T S U X F
  have hB : 0 ≤ B := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hD : 0 ≤ 2*B := mul_nonneg (by norm_num) hB
  have hFarEq : T = broadReference cube Z.window hD i := hFar i hi hD le_rfl
  have hGap := (hBand hD (le_refl (2*B)) i).1
  have hMargin : B + 2*Z.window.C₁/idealColourCutRadius Z.window i ≤ 2*B := by
    change (3/2)*B + 2*Z.window.C₁/idealColourCutRadius Z.window i ≤ 2*B at hGap
    linarith only [hGap, hB]
  let vLab := newtonCubicScaled c hL v
  have hIncident : T (S v.1) = newtonCubicShell cube Z.window i vLab := by
    rw [hFarEq]
    exact broad_reference_interior cube Z.window hD i vLab hv hMargin
  obtain ⟨hu, hTranslation⟩ := hContraction.translate (broad_cubic_soft c hL hy hf) v
  have hTranslated : newtonCubicShell cube Z.window i ⟨U v.1, hu⟩ =
      U (S.symm (newtonCubicShell cube Z.window i vLab) + (F v).1) := hTranslation
  calc
    _ = X (broadReference cube Z.window hD i (U v.1)) := by rw [hFarEq]
    _ = X (newtonCubicShell cube Z.window i ⟨U v.1, hu⟩) :=
      broad_reference_output cube Z.window hD i ⟨U v.1, hu⟩ hGap
    _ = _ := by rw [hTranslated, ← hIncident, map_add]

end QG.Scalar.Dynamics.Radiation
