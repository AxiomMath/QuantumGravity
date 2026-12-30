import QG.Approximation.Symbols.MetricTests
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Geometry.Normalization.LabelDilation
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Paths.PathExportInverse
import QG.Scalar.Dynamics.Radiation.Shares.BroadReach
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactDilate

/-! Energy compactness from the weighted laboratory menus. -/

noncomputable section

open Set
open scoped Pointwise

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation QG.Scalar.Laboratory
open QG.Scalar.Geometry (dilatedEnergy labelWeight_dilate_valid lower_X)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub xNorm_zero_eq_normAmp)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private ampLp_real_smul from QG.Scalar.Fields.Operators.Infrared
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private dilatedEnergy_eq_weighted dilatedEnergy_inv dilatedEnergy_sub
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private pathExport_label_energy from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- Weighted laboratory compactness at a fixed ceiling supplies compactness
of the energies dilated to that common ceiling. -/
theorem orbit_menu_lab_energy (c : Constants) {ι : Type} {L : ι → ℝ} {N : ℝ}
    (hN : 0 < N) (hScale : ∀ i, 1 ≤ L i ∧ L i ≤ N)
    {x : ι → Amp} (hx : ∀ i, Amplitude (x i))
    (hWeight : ∀ i m, Amplitude (weightAmp (labelWeight m) (x i)))
    (hCompact : TotallyBounded (range fun i => broadLabRead (L i) (x i))) :
    TotallyBounded (range fun i => ampLp (dilatedEnergy (L i/N) (toEnergy c (x i)))) := by
  let f (i : ι) := dilate (L i) (L i • x i)
  let e (i : ι) := toEnergy c (f i)
  let g (i : ι) := ampLp (dilatedEnergy N⁻¹ (e i))
  have hL (i : ι) : 0 < L i := zero_lt_one.trans_le (hScale i).1
  have hInv := inv_pos.mpr hN
  have hf (i : ι) : Amplitude (f i) := dilate_valid (hL i) (line_valid (hx i) (L i))
  have hfWeight (i : ι) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (f i)) := by
    apply labelWeight_dilate_valid m (hL i) (line_valid (hx i) (L i))
    rw [weightAmp_real_smul]
    exact line_valid (hWeight i m) (L i)
  have he (i : ι) : X 0 (e i) :=
    (lower_X (by decide : 0 ≤ 1) (newton_energy_label c 1 (hf i) (hfWeight i 2)).1).1
  have hg (i : ι) : Amplitude (dilatedEnergy N⁻¹ (e i)) :=
    (amplitude_norm_of_order (dilatedEnergy_X_of_pos hInv (he i)).1).1
  have hLab (i : ι) : e i = dilatedEnergy (L i) (toEnergy c (x i)) := by
    change toEnergy c (dilate (L i) (L i • x i)) = _
    rw [show L i • x i = (L i : ℂ) • x i from rfl, dilate_smul_amp,
      ← show L i • dilate (L i) (x i) = (L i : ℂ) • dilate (L i) (x i) from rfl,
      dilatedEnergy_eq_weighted (hL i)]
    simpa only [one_mul] using pathExport_label_energy c (x i) (hL i) 1
  have hNormalize (i : ι) : g i = ampLp (dilatedEnergy (L i/N) (toEnergy c (x i))) := by
    change ampLp (dilatedEnergy N⁻¹ (e i)) = _
    rw [hLab i]
    congr 1
    funext k a
    simp only [dilatedEnergy, div_eq_mul_inv, smul_smul, Complex.ofReal_mul]
    ring
  have hBound : TotallyBounded (range g) := by
    rw [← image_univ]
    refine Approximation.tb_lipschitz (f := fun i => broadLabRead (L i) (x i))
      (C := Real.sqrt N⁻¹ * Real.sqrt c.hbar) ?_ ?_ ?_
    · simpa only [image_univ] using hCompact
    · exact mul_pos (Real.sqrt_pos.mpr hInv) (Real.sqrt_pos.mpr c.quantum)
    · intro i _ j _
      have hDiff : Amplitude (weightAmp (labelWeight 2) (f i - f j)) := by
        rw [weightAmp_sub]
        exact amplitude_sub (hfWeight i 2) (hfWeight j 2)
      have hEnergyDiff : toEnergy c (f i - f j) = e i - e j := by
        funext k
        exact smul_sub _ _ _
      have hEnergyLabel := newton_energy_label c 1 (amplitude_sub (hf i) (hf j)) hDiff
      have hRead := (lower_X (by decide : 0 ≤ 1) hEnergyLabel.1).2.trans hEnergyLabel.2
      rw [xNorm_zero_eq_normAmp, hEnergyDiff] at hRead
      have hLabDist : dist (broadLabRead (L i) (x i)) (broadLabRead (L j) (x j)) =
          normAmp (weightAmp (labelWeight 2) (f i - f j)) := by
        change dist (ampLp (weightAmp (labelWeight 2) (f i)))
          (ampLp (weightAmp (labelWeight 2) (f j))) = _
        rw [dist_eq_norm, ← ampLp_sub (hfWeight i 2) (hfWeight j 2), weightAmp_sub,
          ampLp_norm (amplitude_sub (hfWeight i 2) (hfWeight j 2))]
      have hDil := (dilatedEnergy_X_of_pos hInv (x_sub (he i) (he j))).2
      simp only [pow_zero, mul_one, xNorm_zero_eq_normAmp, dilatedEnergy_sub] at hDil
      change dist (ampLp (dilatedEnergy N⁻¹ (e i))) (ampLp (dilatedEnergy N⁻¹ (e j))) ≤ _
      rw [dist_eq_norm, ← ampLp_sub (hg i) (hg j), ampLp_norm (amplitude_sub (hg i) (hg j)),
        hLabDist, mul_assoc]
      exact hDil.trans (mul_le_mul_of_nonneg_left hRead (Real.sqrt_nonneg _))
  rwa [show (fun i => ampLp (dilatedEnergy (L i/N) (toEnergy c (x i)))) = g
    from funext fun i => (hNormalize i).symm]

/-- If the physical ratios stay in the upper half of a fixed ceiling,
their inverse dilations and normalization factors stay in compact intervals. -/
theorem orbit_menu_unscale_energy {ι : Type} {L : ι → ℝ} {N : ℝ}
    (hN : 0 < N) (hScale : ∀ i, N/2 ≤ L i ∧ L i ≤ N)
    {y : ι → Amp} (hy : ∀ i, Amplitude (y i))
    (hCompact : TotallyBounded (range fun i => ampLp (dilatedEnergy (L i/N) (y i)))) :
    TotallyBounded (range fun i => ampLp (y i)) := by
  let r (i : ι) := L i/N
  have hr (i : ι) : 0 < r i := div_pos ((half_pos hN).trans_le (hScale i).1) hN
  have hrInv (i : ι) : (r i)⁻¹ ∈ Icc (1 : ℝ) 2 := by
    have hlo : (1/2 : ℝ) ≤ r i := (le_div_iff₀ hN).mpr
      ((by ring : (1/2 : ℝ) * N = N/2).trans_le (hScale i).1)
    have hhi : r i ≤ 1 := (div_le_iff₀ hN).mpr ((hScale i).2.trans_eq (one_mul N).symm)
    constructor
    · exact (one_le_inv₀ (hr i)).mpr hhi
    · rw [← one_div, div_le_iff₀ (hr i)]
      linarith only [hlo]
  let U : Set RealFrameAmbient := range fun i => ampLp (dilatedEnergy (r i) (y i))
  let D : Set RealFrameAmbient := {u | ∃ l ∈ Icc (1 : ℝ) 2, ∃ f : Amp,
    Amplitude f ∧ ampLp f ∈ U ∧ ampLp (dilate l f) = u}
  have hD : TotallyBounded D := broad_compact_dilate hCompact zero_lt_one
  have hImage : IsCompact (Icc (0 : ℝ) 2 • closure D) :=
    isCompact_Icc.smul_set (Approximation.tb_closure hD)
  apply hImage.totallyBounded.subset
  rintro _ ⟨i, rfl⟩
  let f := dilatedEnergy (r i) (y i)
  have hf : Amplitude f := by
    change Amplitude (dilatedEnergy (r i) (y i))
    rw [dilatedEnergy_eq_weighted (hr i)]
    exact line_valid (dilate_valid (hr i) (hy i)) _
  have hp := inv_pos.mpr (hr i)
  have hRead : ampLp (dilate (r i)⁻¹ f) ∈ D :=
    ⟨(r i)⁻¹, hrInv i, f, hf, mem_range_self i, rfl⟩
  have hCoeff : Real.sqrt (r i)⁻¹ ∈ Icc (0 : ℝ) 2 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left (by norm_num)).mpr
      ((hrInv i).2.trans (by norm_num))⟩
  have hBack := dilatedEnergy_inv hp (y i)
  rw [inv_inv, dilatedEnergy_eq_weighted hp] at hBack
  have hRep : ampLp (y i) = Real.sqrt (r i)⁻¹ • ampLp (dilate (r i)⁻¹ f) := by
    rw [← hBack, ampLp_real_smul _ (dilate_valid hp hf)]
  change ampLp (y i) ∈ Icc (0 : ℝ) 2 • closure D
  rw [hRep]
  exact smul_mem_smul hCoeff (subset_closure hRead)

end QG.Scalar.Dynamics.Einstein
