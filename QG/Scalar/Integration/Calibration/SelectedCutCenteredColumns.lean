import QG.Scalar.Integration.Calibration.SelectedCenteredGraph
import QG.Scalar.Integration.Calibration.SelectedCutGate
import QG.Scalar.Geometry.Normalization.RecenterWeighted
import QG.Scalar.Geometry.Normalization.LabelDilation

/-! The literal centered residual on the original count-projected Gaussian. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Witness Boson Recognition QG.Spectral
open Canonical.BH.Calibration
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian

variable {H : Hilbert} {c : Constants}

/-- The physical recentering in the selected residual pulls back to the
original comoving displacement, followed by the exact pulled-back Wick action. -/
theorem selectedCutResidual_comoving (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (g : Amp) {s : Amp} (hs : Amplitude s) (u : H.E) :
    selectedCutResidual E S B L g (dilate L s) (S.scaling L u) =
      ((E.form (shift g)).quadraticPart.pullback (dilationFrame hL)).action S B (-1 / c.hbar)
        (S.displacement s u) := by
  change (S.scaling L).symm (((E.form (shift g)).quadraticPart.action S B (-1 / c.hbar))
    (S.displacement (dilate L s) (S.scaling L u))) = _
  rw [← S.scaling_displacement hL hs, WickForm.action_pullback_dilation S B hL]

/-- At fixed graph order the literal centered residual carries the annular
logarithmic cost and the polynomial cost of the comoving recentering. -/
theorem selectedCutResidual_annular_powerGraph (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {g s : Amp},
      Amplitude g → Amplitude (weightAmp (labelWeight 0) g) →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
      ‖shift g‖ ≤ L * N → Amplitude s → Amplitude (weightAmp (labelWeight (m+2)) s) →
      ∀ {u y : H.E}, Graph ((S.fock c.hbar).energy.power m) u y →
      let W := normAmp (weightAmp (labelWeight (m+2)) s)
      (S.fock c.hbar).energy.graphBound m
        (selectedCutResidual E S B L g (dilate L s) (S.scaling L u))
        (C * rareReturn_annularLog δ L ^ (3*m*(2*m+9)) *
          (1 + D * W + c.hbar * W^2)^m * ‖y‖) := by
  obtain ⟨C, hC, hWick⟩ := selected_annular_quadratic_powerPolynomial E S B hδ hM hN m
  obtain ⟨D, hD, hWeyl⟩ := ordinaryDisplacement_powerPolynomial c.quantum S m
  refine ⟨C, hC, D, hD, ?_⟩
  intro L hL g s hg hgW hAnn hSize hs hsW u y hy W
  rw [selectedCutResidual_comoving E S B hL g hs]
  obtain ⟨a, ha, haN⟩ := hWeyl hs hsW hy
  obtain ⟨b, hb, hbN⟩ := hWick hL hg hgW hAnn hSize ha
  refine ⟨b, hb, hbN.trans ?_⟩
  have hLog : 1 ≤ rareReturn_annularLog δ L := le_max_left _ _
  calc
    _ ≤ (C * rareReturn_annularLog δ L ^ (3*m*(2*m+9))) *
        ((1 + D * W + c.hbar * W^2)^m * ‖y‖) :=
      mul_le_mul_of_nonneg_left haN (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hLog) _))
    _ = _ := by ring

/-- Each selected recentering is admissible at every comoving weight order. -/
theorem selectedCut_recentered_comovingWeighted {x : Realized c}
    {prior : Prior} {n : ℕ} {U : Tangent} (D : Difference prior n U)
    {R : ℝ} (hL : 0 < length c R) {s : Amp} (hs : recentered D x R s) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) s) := by
  have h := labelWeight_dilate_valid m (inv_pos.mpr hL) (dilate_valid hL hs.1)
    (recentered_weighted D hL hs m)
  have he := dilate_inverse (inv_pos.mpr hL) s
  rw [inv_inv] at he
  rwa [he] at h

/-- One square-summable sequence of shifted-energy graph images serves every
positive scale of the original Gaussian and its literal number projection. -/
theorem selectedGaussianCount_powerColumns (S : Sectors H)
    {prior : Prior} {n : ℕ} {U : Tangent} (D : Difference prior n U)
    (κ : Density (fockCarrier (S.fock c.hbar) (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock c.hbar) (carrier D) f) =
        Complex.exp (-(gaussian prior n U f / 2 : ℝ) : ℂ))
    {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    ∃ y : ℕ → H.E, Summable (fun j => ‖y j‖^2) ∧ ∀ j,
      Graph ((S.fock c.hbar).energy.power m) ((S.fock c.hbar).number.P I (κ.vec j : H.E)) (y j) := by
  let A := (S.fock c.hbar)
  obtain ⟨w, hw, hsum⟩ := installedCarrier_power_columns A c.quantum.le D κ hκ
    (L := 1) zero_lt_one m (Nat.cast_nonneg m)
  refine ⟨fun j => A.number.P I (w j), ?_, fun j => ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j =>
      pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral A.number).contract hI (w j)) 2) hsum
  · have h := hw j
    change Graph (A.energy.power m) (S.scaling 1 (κ.vec j : H.E)) (w j) at h
    rw [S.scaling_one] at h
    exact fockNumber_project_energyPowerGraph A hI h

/-- The annular estimate acts on the original physical Gaussian columns
with the occupation projection, physical recentering, and quadratic in their
original order. The dominating graph sequence is fixed before varying scale. -/
theorem selectedCutResidual_annular_GaussianColumns (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {prior : Prior} {n : ℕ} {U : Tangent} (D : Difference prior n U)
    (κ : Density (fockCarrier (S.fock c.hbar) (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock c.hbar) (carrier D) f) =
        Complex.exp (-(gaussian prior n U f / 2 : ℝ) : ℂ))
    {I : Set ℝ} (hI : MeasurableSet I) {δ M N : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ y : ℕ → H.E, Summable (fun j => ‖y j‖^2) ∧
      ∀ {L : ℝ}, 0 < L → ∀ {g s : Amp},
        Amplitude g → Amplitude (weightAmp (labelWeight 0) g) →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
        ‖shift g‖ ≤ L * N → Amplitude s → Amplitude (weightAmp (labelWeight (m+2)) s) →
        ∀ j, let W := normAmp (weightAmp (labelWeight (m+2)) s)
          let v := (S.fock c.hbar).number.P I ((installCarrierDensity (S.fock c.hbar) (carrier D) κ L).vec j)
          (S.fock c.hbar).energy.graphBound m
            (selectedCutResidual E S B L g (dilate L s) v)
            (C * rareReturn_annularLog δ L ^ (3*m*(2*m+9)) *
              (1 + A * W + c.hbar * W^2)^m * ‖y j‖) := by
  obtain ⟨C, hC, A, hA, hBound⟩ := selectedCutResidual_annular_powerGraph E S B hδ hM hN m
  obtain ⟨y, hSum, hy⟩ := selectedGaussianCount_powerColumns S D κ hκ hI m
  refine ⟨C, hC, A, hA, y, hSum, ?_⟩
  intro L hL g s hg hgW hAnn hSize hs hsW j W v
  have hv : v = S.scaling L ((S.fock c.hbar).number.P I (κ.vec j : H.E)) :=
    fock_number_scaling (S.fock c.hbar) hL hI _
  rw [hv]
  exact hBound hL hg hgW hAnn hSize hs hsW (hy j)

end QG.Scalar.Integration
