import QG.Scalar.Laboratory.Resets.CylinderRemoval
import QG.Scalar.Laboratory.Resets.FockEnergyExact
import QG.Scalar.Laboratory.Resets.CylinderWeightedGram

/-! Weighted removal on the physical cubic phase vacuum retains all
cross entries of the white modes' one-body energy Gram matrix. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Boson Boson.Removal Recognition Spectral

open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private schwartzLower from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private cylinderVacuumEmbedding cylinderVacuumEmbedding_phase from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private cubicSchwartz from QG.Scalar.Laboratory.Resets.CubicPhaseNumber

open private weighted_row_mass from QG.Scalar.Laboratory.Resets.CylinderWeightedGram

variable {n : ℕ} {H : Hilbert}

private theorem weightedCylinderEnergy (S : Sectors H) (b : WhiteBasis) {hbar : ℝ}
    (hh : 0 ≤ hbar) (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (dm 1))
    (f : SchwartzMap (Coord n) ℂ) :
    let V := cylinderVacuumEmbedding S b n
    let u (i : Fin n) := V (Complex.I • normalizedLower i f)
    (S.fock hbar).energy.form (V (coordL2 f)) (V (coordL2 f))
      (∑ i, ∑ j, cylinderEnergyGram b hbar i j * ⟪u i, u j⟫_ℂ) := by
  let V := cylinderVacuumEmbedding S b n
  let u (i : Fin n) := V (Complex.I • normalizedLower i f)
  let F (k : ℕ) (p : Modes 1 × Modes k) :=
    ∑ i, energyMode b hbar i p.1 * S.wave k (u i) p.2.1 p.2.2
  let M (k : ℕ) := (dm 1).prod (dm k)
  let m (k : ℕ) := ∫ p, ‖F k p‖ ^ 2 ∂M k
  let G := cylinderEnergyGram b hbar (n := n)
  have hrow (k : ℕ) := weighted_row_mass he S k u
  have hmass (k : ℕ) : (m k : ℂ) =
      ∑ i, ∑ j, G i j * sectorInner (S.wave k (u i)) (S.wave k (u j)) := (hrow k).2
  have hs : HasSum (fun k => (m k : ℂ)) (∑ i, ∑ j, G i j * ⟪u i, u j⟫_ℂ) := by
    refine (hasSum_sum (s := Finset.univ) (fun i _ => hasSum_sum (s := Finset.univ) (fun j _ =>
      (S.inner (u i) (u j)).mul_left (G i j)))).congr_fun ?_
    exact hmass
  let C : ℝ := (∑ i, ∑ j, G i j * ⟪u i, u j⟫_ℂ).re
  have hsre : HasSum m C := by simpa only [Complex.ofReal_re] using Complex.hasSum_re hs
  have hnonneg (k : ℕ) : 0 ≤ m k := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := hsre.tsum_eq ▸ tsum_nonneg hnonneg
  have hCre : (C : ℂ) = ∑ i, ∑ j, G i j * ⟪u i, u j⟫_ℂ := by
    rw [← hsre.tsum_eq, Complex.ofReal_tsum, hs.tsum_eq]
  have hint (k : ℕ) :
      (∫⁻ p : Modes 1 × Modes k, ENNReal.ofReal (hbar * ‖p.1.1 0‖) *
        ENNReal.ofReal (‖raw (S.wave (1 + k) (V (coordL2 f))) p.1 p.2‖ ^ 2) ∂M k) =
        ENNReal.ofReal (m k) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hrow k).1 (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [cylinderRemoval_schwartz S b hbar k f] with p hp
    change raw (S.wave (1 + k) (V (coordL2 f))) p.1 p.2 = _ at hp
    have hF : F k p = (Real.sqrt (hbar * ‖p.1.1 0‖) : ℂ) *
        raw (S.wave (1 + k) (V (coordL2 f))) p.1 p.2 := by
      rw [hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    change ENNReal.ofReal (hbar * ‖p.1.1 0‖) *
      ENNReal.ofReal (‖Removal.raw (S.wave (1 + k) (V (coordL2 f))) p.1 p.2‖ ^ 2) =
        ENNReal.ofReal (‖F k p‖ ^ 2)
    rw [hF, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg hh (norm_nonneg _)), ENNReal.ofReal_mul (mul_nonneg hh (norm_nonneg _))]
  change (S.fock hbar).energy.form (V (coordL2 f)) (V (coordL2 f))
    (∑ i, ∑ j, G i j * ⟪u i, u j⟫_ℂ)
  rw [← hCre]
  apply fockEnergy_form_of_row_sum S hh _ hC
  calc
    _ = ∑' k, ENNReal.ofReal (m k) := tsum_congr hint
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsre.summable, hsre.tsum_eq]

private theorem normalized_covariance (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) (t : ℝ) (i j : Fin n) :
    ⟪Complex.I • normalizedLower i (cubicSchwartz B t),
      Complex.I • normalizedLower j (cubicSchwartz B t)⟫_ℂ =
      ((18 * t ^ 2 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ) := by
  let x : Osc n := coordL2 (schwartzLower i (cubicSchwartz B t))
  let y : Osc n := coordL2 (schwartzLower j (cubicSchwartz B t))
  have hscale : conj (Complex.I * (scale 1 : ℂ)) * (Complex.I * (scale 1 : ℂ)) = 1 / 2 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc
      _ = -(Complex.I ^ 2) * (scale 1 : ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq, scale_sq one_pos]; norm_num
  change ⟪Complex.I • ((scale 1 : ℂ) • x), Complex.I • ((scale 1 : ℂ) • y)⟫_ℂ = _
  rw [smul_smul, smul_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hscale]
  have h := cubicPhase_lower_covariance B hs t i j
  change ⟪x, y⟫_ℂ = _ at h
  rw [h]
  push_cast
  ring

/-- The finite phase vacuum's physical free-energy form, with the untruncated
one-body Gram and its full contraction against the normalized derivative covariance. -/
theorem fockCubicPhase_energy_form (S : Sectors H) (b : WhiteBasis) {hbar : ℝ}
    (hh : 0 ≤ hbar) (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (dm 1))
    (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B) (t : ℝ) :
    let v := S.cylinder b (wickCubic_measurable B) t S.vac
    (S.fock hbar).energy.form v v
      (∑ i, ∑ j, cylinderEnergyGram b hbar i j *
        ((18 * t ^ 2 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ)) := by
  rw [← cylinderVacuumEmbedding_phase S b B t]
  change (S.fock hbar).energy.form
    (cylinderVacuumEmbedding S b n (coordL2 (cubicSchwartz B t)))
    (cylinderVacuumEmbedding S b n (coordL2 (cubicSchwartz B t))) _
  let V := cylinderVacuumEmbedding S b n
  let L (i : Fin n) : Osc n := Complex.I • normalizedLower i (cubicSchwartz B t)
  have hp (i j : Fin n) : ⟪V (L i), V (L j)⟫_ℂ =
      ((18 * t ^ 2 * ∑ a, ∑ b, B i a b * B j a b : ℝ) : ℂ) :=
    (V.inner_map_map (L i) (L j)).trans (normalized_covariance B hs t i j)
  have h := weightedCylinderEnergy S b hh he (cubicSchwartz B t)
  change (S.fock hbar).energy.form (V (coordL2 (cubicSchwartz B t)))
    (V (coordL2 (cubicSchwartz B t)))
    (∑ i, ∑ j, cylinderEnergyGram b hbar i j * ⟪V (L i), V (L j)⟫_ℂ) at h
  simp_rw [hp] at h
  exact h

end QG.Scalar.Laboratory
