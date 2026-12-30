import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationChord

/-! The X₀ Lipschitz estimate on the small X₂ ball holds with
the same price for the two physical banks. At fixed bank there
is also continuity in the singular label moment. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (x_smul x_add xNorm_smul xNorm_add_le xNorm_nonneg)
open private amplitude_of_ae_eq normAmp_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

theorem field_lipschitz (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x y : Amp} (hx : Amplitude x) (hy : Amplitude y),
      X 2 x → X 2 y → ∀ {r : ℝ}, xNorm 2 x ≤ r → xNorm 2 y ≤ r →
      normAmp (S.field c (orbitPoint hx) - S.field c (orbitPoint hy)) ≤
        C * r * normAmp (x-y) := by
  obtain ⟨C,hC,h⟩ := hessian c
  refine ⟨C,hC,?_⟩
  intro S x y hx hy hx₂ hy₂ r hxr hyr
  have hr := (xNorm_nonneg _ _).trans hxr
  have hD : 0 ≤ normAmp (x-y) := Real.sqrt_nonneg _
  refine orbit_velocity_gap _ _ (by positivity) ?_
  intro z hz hv
  obtain ⟨t,ht,he⟩ := S.chord c hx hy (orbitPoint hv)
  rw [he]
  have ht' := sub_nonneg.mpr ht.2.le
  have hx' := x_smul t hx₂
  have hy' := x_smul (1-t) hy₂
  have hN : xNorm 2 (t • x + (1-t) • y) ≤ r := by
    refine (xNorm_add_le hx' hy').trans ?_
    rw [xNorm_smul _ hx₂,xNorm_smul _ hy₂,abs_of_pos ht.1,abs_of_nonneg ht']
    exact (add_le_add (mul_le_mul_of_nonneg_left hxr ht.1.le)
      (mul_le_mul_of_nonneg_left hyr ht')).trans_eq (by ring)
  exact (h S _ (x_add hx' hy') _ hz hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC) hD) (Real.sqrt_nonneg _))

private theorem weighted_chord (W : Space3 → ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {x y : Amp} (hx : Amplitude (weightAmp W x)) (hy : Amplitude (weightAmp W y)) :
    Amplitude (weightAmp W (t • x + (1-t) • y)) ∧
    normAmp (weightAmp W (t • x + (1-t) • y)) ≤
      normAmp (weightAmp W x) + normAmp (weightAmp W y) := by
  have he : weightAmp W (t • x + (1-t) • y) =
      t • weightAmp W x + (1-t) • weightAmp W y := by
    rw [← weightAmp_real_smul,← weightAmp_real_smul]
    funext k
    exact smul_add (W k : ℂ) _ _
  rw [he]
  have hxt := Fields.line_valid hx t
  have hyt := Fields.line_valid hy (1-t)
  refine ⟨amplitude_add hxt hyt, (normAmp_add_le hxt hyt).trans ?_⟩
  rw [normAmp_real_smul _ hx,normAmp_real_smul _ hy,abs_of_pos ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
  exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2.le)
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (sub_le_self _ ht.1.le))

theorem field_infrared_gap (c : Constants) (S : OrbitBank) :
    ∃ C ≥ (0:ℝ), ∀ {x y : Amp} (hx : Amplitude x) (hy : Amplitude y),
      Amplitude (weightAmp orbitInfraWeight x) → Amplitude (weightAmp orbitInfraWeight y) →
      normAmp (weightAmp orbitInfraWeight (S.field c (orbitPoint hx) - S.field c (orbitPoint hy))) ≤
        C * (normAmp x + normAmp y + (normAmp (weightAmp orbitInfraWeight x) +
          normAmp (weightAmp orbitInfraWeight y))) *
          (normAmp (x-y) + normAmp (weightAmp orbitInfraWeight (x-y))) := by
  obtain ⟨C,hC,h⟩ := hessian_infrared c S
  refine ⟨C,hC,?_⟩
  intro x y hx hy hix hiy
  let F := fderiv ℝ (S.energy c) (orbitPoint hx)
  let G := fderiv ℝ (S.energy c) (orbitPoint hy)
  have he : weightAmp orbitInfraWeight (orbitVelocity (F - G)) =ᵐ[volume]
      weightAmp orbitInfraWeight (S.field c (orbitPoint hx) - S.field c (orbitPoint hy)) :=
    (orbit_velocity_sub F G).mono fun k hk => congrArg (fun v => (orbitInfraWeight k : ℂ) • v) hk
  rw [← normAmp_ae_eq he]
  have hW : Amplitude (weightAmp orbitInfraWeight (x-y)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hix hiy
  have hD := add_nonneg (show 0 ≤ normAmp (x-y) from Real.sqrt_nonneg _)
    (show 0 ≤ normAmp (weightAmp orbitInfraWeight (x-y)) from Real.sqrt_nonneg _)
  refine (orbit_weighted_velocity _ orbit_infra_measurable
    (mul_nonneg (mul_nonneg hC (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) hD) ?_).2
  intro z hz hv
  obtain ⟨t,ht,hEq⟩ := S.chord c hx hy (orbitPoint hv)
  dsimp only [F,G]
  rw [hEq]
  obtain ⟨hi,hN⟩ := weighted_chord _ ht hix hiy
  have hxy : normAmp (t • x + (1-t) • y) ≤ normAmp x + normAmp y := by
    refine (normAmp_add_le (Fields.line_valid hx t) (Fields.line_valid hy (1-t))).trans ?_
    rw [normAmp_real_smul _ hx,normAmp_real_smul _ hy,abs_of_pos ht.1,
      abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
    exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2.le)
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (sub_le_self _ ht.1.le))
  exact (h _ _ hi hW hz hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hxy hN) hC) hD)
      (Real.sqrt_nonneg _))

end OrbitBank

end QG.Scalar.Dynamics.Einstein
