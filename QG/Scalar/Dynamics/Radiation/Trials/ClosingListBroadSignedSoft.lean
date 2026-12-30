import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Fields.Newton.Readings.NewtonReadings

/-! The signed dyad only sees the magnitude below its incoming cutoff. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay Canonical.CellFrame
  QG.Scalar.Laboratory
open Canonical.CellRegion (omega scale trialProfiles)
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem signed_center_mask {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (T : TrialEinsteinCenterOperators η θ θ' A R) {y z : Amp} (hy : X 2 y) (hz : X 2 z)
    (hMask : ∀ k p, (θ k : ℂ) * y k p = (θ k : ℂ) * z k p) (s : Space3) :
    T.wave s (trialStrongPoint hy) = T.wave s (trialStrongPoint hz) ∧
      T.localize s (trialStrongPoint hy) = T.localize s (trialStrongPoint hz) := by
  constructor
  · apply PiLp.ext
    intro p
    rw [T.wave_apply, T.wave_apply]
    simp only [hMask]
  · obtain ⟨hY, hY', _⟩ := T.localize_apply s hy
    obtain ⟨hZ, hZ', _⟩ := T.localize_apply s hz
    have hSame : trialLocalizedWave (fun u => η (A⁻¹ • u)) θ θ' s y =
        trialLocalizedWave (fun u => η (A⁻¹ • u)) θ θ' s z := by
      funext k i
      unfold trialLocalizedWave
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
        dsimp only
        rw [hMask p d])
    rw [← hY', ← hZ']
    exact Subtype.ext (congrArg (coordinates 2) hSame)

private theorem signed_physical_edge_mask (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {y z : Amp} (hy : X 2 y) (hz : X 2 z)
    (hEq : ∀ k, Real.exp (-(j:ℝ)^4) ≤ omega c 1 k → y k = z k) :
    newtonPhysicalEdge c a hj hb hbj hℓ (trialStrongPoint hy) =
      newtonPhysicalEdge c a hj hb hbj hℓ (trialStrongPoint hz) := by
  funext q
  by_cases hq : 1 ≤ q
  · let θ (k : Space3) := trialThetaAtLowerEdge trialProfiles j q (omega c 1 k)
    have hMask (k : Space3) (p : Component) : (θ k : ℂ) * y k p = (θ k : ℂ) * z k p := by
      by_cases ht : θ k = 0
      · simp only [ht, Complex.ofReal_zero, zero_mul]
      · have hSupport := trialThetaAtLowerEdge_support trialProfiles hj hq
          (subset_tsupport (trialThetaAtLowerEdge trialProfiles j q) ht)
        rw [hEq k hSupport.1]
    let T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
    have hCenter (s : Space3) := signed_center_mask T hy hz hMask s
    have hMass : trialEinsteinCenterMass T c (j^4-2) (trialOrderedStageBeta a j) (trialStrongPoint hy) =
        trialEinsteinCenterMass T c (j^4-2) (trialOrderedStageBeta a j) (trialStrongPoint hz) := by
      unfold trialEinsteinCenterMass
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        simp only [trialEinsteinCenterIntegrand, intensity, localDensity,
          (hCenter s).1, (hCenter s).2]
    have hGram {w : Space3 → ℝ} {K : ℝ} (hw : Measurable w) (hwK : ∀ k, |w k| ≤ K) :
        newtonCenterGram T hw hwK (trialStrongPoint hy) =
          newtonCenterGram T hw hwK (trialStrongPoint hz) := by
      unfold newtonCenterGram
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        dsimp only
        rw [(hCenter s).1, (hCenter s).2]
    simp only [newtonPhysicalEdge, dite_eq_left hq]
    exact Prod.ext hMass (Prod.ext (hGram _ _) (hGram _ _))
  · simp only [newtonPhysicalEdge, dite_eq_right hq]

/-- Agreement on the incoming support and equality of all component
magnitudes preserve the complete signed row. -/
theorem broad_signed_soft {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    {L : ℝ} (hL : 0 < L) (i : ℕ) (hWidth : 1 ≤ ℓ (d.windows.stage (scale i)))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hy : X 2 (toEnergy c f)) (hz : X 2 (toEnergy c g))
    (hAbs : ∀ k p, ‖f k p‖ = ‖g k p‖)
    (hEq : ∀ k, Real.exp (-(d.windows.stage (scale i):ℝ)^4) ≤
      scale i / L * c.length * ‖k‖ → f k = g k) :
    newtonSignedValue d P f L i = newtonSignedValue d P g L i := by
  by_cases hi : m ≤ i
  · let j := d.windows.stage (scale i)
    have hj : P.first ≤ j := (P.onset i hi).choose
    have hr : 0 < scale i := by unfold scale; positivity
    have hDil : 0 < L / scale i := div_pos hL hr
    have hNorm : normAmp (toEnergy c f) = normAmp (toEnergy c g) := by
      simp only [normAmp, pairAmp, Complex.conj_mul', toEnergy, weightedAmp, Pi.smul_apply,
        norm_smul, hAbs]
    have hRead (r : ℝ) (w : Space3 → ℝ) : newtonReading f L r w = newtonReading g L r w := by
      simp only [newtonReading, window_weight_pair, ScalarModel.sq, hAbs]
    have hSupport (k : Space3) (hk : Real.exp (-(j:ℝ)^4) ≤ omega c 1 k) :
        dilatedEnergy (L / scale i) (toEnergy c f) k =
          dilatedEnergy (L / scale i) (toEnergy c g) k := by
      have hScale : scale i / L * c.length * ‖(L / scale i) • k‖ = omega c 1 k := by
        rw [norm_smul, Real.norm_of_nonneg hDil.le, omega, one_mul]
        field_simp [hL.ne', hr.ne']
      have hAt := hEq ((L / scale i) • k) (hScale.symm ▸ hk)
      funext p
      simp only [dilatedEnergy, toEnergy, weightedAmp, hAt]
    have hWick : newtonDyadWick d a (fun n => b n) ℓ f L i =
        newtonDyadWick d a (fun n => b n) ℓ g L i := by
      unfold newtonDyadWick
      have hShell {u : Amp} (hu : Amplitude u) (hX : X 2 (toEnergy c u)) :=
        newton_physical_shell c a (P.start.trans hj) (fun n => b n) ℓ
          (P.lower j hj) (P.upper j hj) hWidth hL hr hu hX
      rw [hShell hf hy, hShell hg hz, newtonPhaseDilation_apply, newtonPhaseDilation_apply]
      exact signed_physical_edge_mask c a (P.start.trans hj) (P.lower j hj) (P.upper j hj)
        (zero_lt_one.trans_le hWidth) (dilatedEnergy_X_of_pos hDil hy).1
        (dilatedEnergy_X_of_pos hDil hz).1 hSupport
    simp only [newtonSignedValue, newtonDyadValue, dite_eq_left hi, newtonGramTerm,
      newtonGramValue, hNorm, newtonActivationValue, newtonGramSoftValue,
      newtonOrderedCenter, hRead, hWick]
  · simp only [newtonSignedValue, newtonDyadValue, dite_eq_right hi]

end QG.Scalar.Dynamics.Radiation
