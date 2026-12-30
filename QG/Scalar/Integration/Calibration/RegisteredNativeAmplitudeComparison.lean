import QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierAverage
import QG.Scalar.Geometry.Flow.AmplitudeEvolution

/-! Phase-independent comparison on the two actual native coherent columns. -/

noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson
open Canonical.BH
open QG.Scalar.Geometry
open private fockSectors fock_weyl_eq fock_expVec_eq
  from QG.Scalar.Geometry.Normalization.PriorGaussianCarrierAverage
open private stageAmp stageAmp_valid stageAmp_norm stageAmp_apply
  from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution

private theorem displacement_vacuum_sub_le {H : Hilbert} (S : Sectors H) {g : Amp}
    (hg : Amplitude g) : ‖S.displacement g S.vac - S.vac‖ ≤ normAmp g := by
  have h := S.displacement_expect hg
  change ⟪S.vac, S.displacement g S.vac⟫_ℂ = _ at h
  have hre : (⟪S.vac, S.displacement g S.vac⟫_ℂ).re = Real.exp (-(normAmp g)^2/2) := by
    rw [h, pair_norm_sq hg]
    have harg : -((normAmp g : ℝ) : ℂ)^2 / 2 = ((-(normAmp g)^2/2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (S.displacement g).norm_map, S.vac_norm,
    RCLike.re_to_complex, hre]
  change 1 ^ 2 - 2 * Real.exp (-(normAmp g)^2/2) + 1 ^ 2 ≤ (normAmp g)^2
  linarith [Real.add_one_le_exp (-(normAmp g)^2/2)]

private theorem coherent_expectation_sub_le {H : Hilbert} (S : Sectors H) (Z : Op H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    |(ev (S.displacement f S.vac) Z).re - (ev (S.displacement g S.vac) Z).re| ≤
      2 * ‖Z‖ * normAmp (f - g) := by
  let w := S.displacement f S.vac
  let v := S.displacement g S.vac
  let u := S.displacement g (S.displacement (f - g) S.vac)
  let χ := ordinaryPhase g (f - g)
  have hχ : ‖χ‖ = 1 := by
    change ‖Complex.exp (-Complex.I * ((pairAmp g (f - g)).im : ℂ))‖ = 1
    rw [Complex.norm_exp]
    simp
  have hPhase : u = χ • w := by
    dsimp only [u, χ, w]
    rw [S.displacement_mul hg (amplitude_sub hf hg), add_sub_cancel]
  have hEq : ev u Z = ev w Z := by
    rw [hPhase, ev, Z.map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', hχ]
    simp [ev]
  have hu : ‖u‖ = 1 := by rw [hPhase, norm_smul, hχ, (S.displacement f).norm_map, S.vac_norm, one_mul]
  have hv : ‖v‖ = 1 := by rw [show v = S.displacement g S.vac from rfl, (S.displacement g).norm_map, S.vac_norm]
  have hu_v : ‖u - v‖ ≤ normAmp (f - g) := by
    change ‖S.displacement g (S.displacement (f - g) S.vac) - S.displacement g S.vac‖ ≤ _
    rw [← map_sub, (S.displacement g).norm_map]
    exact displacement_vacuum_sub_le S (amplitude_sub hf hg)
  have hSplit : ev u Z - ev v Z = ⟪u - v, Z u⟫_ℂ + ⟪v, Z (u - v)⟫_ℂ := by
    simp only [ev, inner_sub_left, map_sub, inner_sub_right]
    abel
  change |(ev w Z).re - (ev v Z).re| ≤ _
  rw [← hEq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hSplit]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖⟪u - v, Z u⟫_ℂ‖ ≤ normAmp (f - g) * ‖Z‖ := by
    have hZ := Z.le_opNorm u
    rw [hu, mul_one] at hZ
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hu_v hZ (norm_nonneg _) (Real.sqrt_nonneg _))
  have h₂ : ‖⟪v, Z (u - v)⟫_ℂ‖ ≤ ‖Z‖ * normAmp (f - g) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hv, one_mul]
    exact (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu_v (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The installed raw fraction reading is stable in the amplitude norm.
The phase cancels inside the expectation, so the physical factor is exactly
the scale of the native coherent column times twice the operator norm. -/
theorem registeredNativeRead_amplitude_le {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} (d : Canonical.BH.HighClock x f J) {R : ℝ} (hR : 0 < R) (j : ℕ) {y y' : Amp}
    (hy : Amplitude (toAmp units y)) (hy' : Amplitude (toAmp units y')) :
    |nativeRead d j true (native R j y) - nativeRead d j true (native R j y')| ≤
      2 * ‖d.data.windows.Z j‖ * (R * normAmp (toAmp units (y - y'))) := by
  let S := fockSectors x.F
  let u := stageAmp c R j y
  let v := stageAmp c R j y'
  have hu : Amplitude u := stageAmp_valid c hR j hy
  have hv : Amplitude v := stageAmp_valid c hR j hy'
  have ho : x.F.o = S.vac := fock_expVec_eq x.F zero_amplitude
  have hNorm : normAmp (u - v) = R * normAmp (toAmp units (y - y')) := by
    rw [show u - v = stageAmp c R j (y - y') from (map_sub (stageAmp c R j) y y').symm]
    apply stageAmp_norm c hR j
    rw [toAmp_sub_eq]
    exact amplitude_sub hy hy'
  have h := coherent_expectation_sub_le S (d.data.windows.Z j) hu hv
  change |(ev (x.F.D u x.F.o) (d.data.windows.Z j)).re -
    (ev (x.F.D v x.F.o) (d.data.windows.Z j)).re| ≤ _
  rw [fock_weyl_eq x.F hu, fock_weyl_eq x.F hv, ho, ← hNorm]
  exact h

end QG.Scalar.Integration
