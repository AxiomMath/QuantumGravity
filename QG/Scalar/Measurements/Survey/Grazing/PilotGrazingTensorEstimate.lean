import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectError
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

/-! Screen projection and removal of the scalar slot contract the energy error. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.TensorTests QG.Scalar.Laboratory QG.Scalar.Geometry MeasureTheory
open scoped SchwartzMap

set_option autoImplicit false

open private spectrumRepair_norm_sq spectrumRepair_mate_memLp spectrumRepair_energy_add_mate
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open private physical_weighted_memLp from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

private theorem grazingTensorEstimate_energy_memLp (c : Constants) (g : 𝓢(Space3, ℂ)) :
    MemLp (fun k => Real.sqrt (c.hbar * ‖k‖) • g k) 2 volume := by
  have hg : MemLp (fun k => bracket k • g k) 2 volume := by
    simpa only [pow_one] using physical_weighted_memLp g 1
  refine (hg.const_smul (Real.sqrt c.hbar)).norm.mono' ?_ (.of_forall fun k => ?_)
  · exact ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).smul
      g.continuous).aestronglyMeasurable
  · change ‖Real.sqrt (c.hbar * ‖k‖) • g k‖ ≤ ‖Real.sqrt c.hbar • (bracket k • g k)‖
    unfold bracket
    rw [norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg (c.hbar * ‖k‖)),
      Real.norm_of_nonneg (Real.sqrt_nonneg c.hbar),
      Real.norm_of_nonneg (Real.sqrt_nonneg (1+‖k‖^2)),
      Real.sqrt_mul c.quantum.le, ← mul_assoc]
    have hRadius : ‖k‖ ≤ 1+‖k‖^2 := by nlinarith [sq_nonneg (‖k‖ - 1), norm_nonneg k]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRadius) (Real.sqrt_nonneg _)) (norm_nonneg _)

theorem pilotGrazingTensorEstimate (c : Constants) {v : Amp} (hv : Amplitude v)
    (zero : ∀ᵐ k ∂volume, toAmp c v k sc = 0)
    (D : Bool → Component → 𝓢(Space3, ℂ))
    (N : ℕ) (K : ℝ) (y p : Space3)
    (H : Bool → Axis → Axis → 𝓢(Space3, ℂ))
    (eq : ∀ s k i j, faceFlatComplexFourier (D s (tt i j)) k =
      pilotGrazingSpectrum N 4 K y p (H s) k (tt i j)) :
    let a := fun s k d => faceFlatComplexFourier (D s d) k
    let b := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    let A := toEnergy c (a false + realMate (a true))
    let B := toEnergy c (b false + realMate (b true))
    let P := fun u : Amp => fun k => Geometry.radialMeshFibreProjection k (u k)
    normAmp (v-P B) ≤ normAmp (v-P A) ∧ normAmp (v-P A) ≤ normAmp (v-A) := by
  intro a b A B P
  have hEnergy (s : Bool) (d : Component) :
      MemLp (fun k => toEnergy c (a s) k d) 2 volume :=
    grazingTensorEstimate_energy_memLp c (faceFlatComplexFourier (D s d))
  have hA (d : Component) : MemLp (fun k => A k d) 2 volume := by
    dsimp only [A]
    rw [spectrumRepair_energy_add_mate]
    exact (hEnergy false d).add (spectrumRepair_mate_memLp (hEnergy true d))
  have hTensor (k : Space3) (i j : Axis) : B k (tt i j) = A k (tt i j) := by
    have hEq (s : Bool) (z : Space3) : a s z (tt i j) = b s z (tt i j) := eq s z i j
    simp only [A, B, toEnergy, weightedAmp, Pi.smul_apply, Pi.add_apply, realMate, hEq]
  have hScalar (k : Space3) : B k sc = 0 := by
    have hZero (s : Bool) (z : Space3) : b s z sc = 0 := rfl
    simp only [B, toEnergy, weightedAmp, Pi.smul_apply, Pi.add_apply, realMate,
      hZero, map_zero, add_zero, smul_zero]
  have hvScalar : ∀ᵐ k ∂volume, v k sc = 0 := by
    filter_upwards [zero, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hne
    have hs : 0 < Real.sqrt (c.hbar * ‖k‖) :=
      Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hne))
    have h := congrArg (fun z : ℂ => Real.sqrt (c.hbar * ‖k‖) • z) hk
    simpa only [toAmp, weightedAmp, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul, smul_zero] using h
  have hB (d : Component) : MemLp (fun k => B k d) 2 volume := by
    rcases d with ⟨i,j⟩ | u
    · change MemLp (fun k => B k (tt i j)) 2 volume
      simp_rw [hTensor]
      exact hA _
    · cases u
      change MemLp (fun k => B k sc) 2 volume
      simp_rw [hScalar]
      exact MemLp.zero
  obtain ⟨hPA,contract⟩ := pilotGrazingScreenError hv A hA
  have hPB := (pilotGrazingScreenError hv B hB).1
  have hTensorProject (k : Space3) (i j : Axis) : P B k (tt i j) = P A k (tt i j) := by
    apply Finset.sum_congr rfl
    rintro (⟨i',j'⟩ | u) _
    · change B k (tt i' j') * _ = A k (tt i' j') * _
      rw [hTensor]
    · rw [show screenCoordinate (.inr u) k (tt i j) = 0 from rfl, mul_zero, mul_zero]
  have hInt {u : Amp} (hu : ∀ d, MemLp (fun k => u k d) 2 volume) : Integrable (ScalarModel.sq (v-u)) :=
    integrable_finsetSum _ fun d _ => ((hv.1 d).sub (hu d)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine ⟨?_,contract⟩
  apply le_of_sq_le_sq _ (show 0 ≤ normAmp (v-P A) from Real.sqrt_nonneg _)
  rw [spectrumRepair_norm_sq (v-P B), spectrumRepair_norm_sq (v-P A)]
  refine integral_mono_ae (hInt hPB.1) (hInt hPA.1) ?_
  filter_upwards [hvScalar] with k hk
  refine Finset.sum_le_sum fun d _ => ?_
  rcases d with ⟨i,j⟩ | ⟨⟩
  · change ‖v k (tt i j) - P B k (tt i j)‖^2 ≤ ‖v k (tt i j) - P A k (tt i j)‖^2
    rw [hTensorProject]
  · change ‖v k sc - radialMeshFibreProjection k (B k) sc‖^2 ≤ ‖v k sc - P A k sc‖^2
    rw [hk, radialMeshFibreProjection_scalar, hScalar, sub_zero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

end QG.Scalar.Measurements.Stations
