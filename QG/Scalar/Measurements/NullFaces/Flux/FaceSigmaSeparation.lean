import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Smooth tests in a single mode separate the zero-extended affine profiles. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null
open private smoothList_finite from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

set_option autoImplicit false

variable {B : ℝ} {positive : Bool} {F G H : Profile}

private theorem faceSigma_test (hF : energyDomain positive B F)
    (j : ModeIndex) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    faceSigma B F (fun i => if i = j then g else 0) =
      2 * ∫ t in 0..B, g t * deriv (F j) t := by
  have ha := hF.2.1 j
  have hg' : AbsolutelyContinuousOnInterval g 0 B :=
    (hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  have h0 := (hF.1.1 j).2 0 (by simp)
  have hB := (hF.1.1 j).2 B (by simp)
  unfold faceSigma
  rw [tsum_eq_single j]
  · simp only [ite_true]
    rw [intervalIntegral.integral_sub
      (hg'.intervalIntegrable_deriv.continuousOn_mul ha.continuousOn)
      (ha.intervalIntegrable_deriv.mul_continuousOn hg'.continuousOn),
      ha.integral_mul_deriv_eq_deriv_mul hg', h0, hB]
    simp_rw [mul_comm (g _)]
    ring
  · intro i hi
    simp [hi]

private theorem faceSigma_test_energy (hb : 0 < B) (j : ModeIndex)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo 0 B) :
    energyDomain positive B (fun i => if i = j then g else 0) := by
  apply faceEnergyDomain_smooth hb
  apply smoothList_finite {j}
  · intro i hi
    simp [show i ≠ j by simpa using hi]
  · intro i
    split
    · exact hg
    · exact contDiff_const
  · intro i
    split
    · exact hs
    · simp

private theorem faceSigma_deriv_eq (hb : 0 < B)
    (hF : energyDomain positive B F) (hG : energyDomain positive B G)
    (hH : energyDomain positive B H) (a : ℝ)
    (h : ∀ T, energyDomain positive B T →
      faceSigma B H T = a * faceSigma B F T + faceSigma B G T)
    (j : ModeIndex) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 B →
      deriv (H j) t = a * deriv (F j) t + deriv (G j) t := by
  let d (t : ℝ) := deriv (H j) t - (a * deriv (F j) t + deriv (G j) t)
  have hi := (hH.2.1 j).intervalIntegrable_deriv.sub
    (((hF.2.1 j).intervalIntegrable_deriv.const_mul a).add (hG.2.1 j).intervalIntegrable_deriv)
  have hae : ∀ᵐ t : ℝ, t ∈ Ioo 0 B → d t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.1.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
    intro g hg _ hs
    have he := h _ (faceSigma_test_energy hb j hg hs)
    rw [faceSigma_test hH _ hg,faceSigma_test hF _ hg,faceSigma_test hG _ hg] at he
    have hm {Y : Profile} (hY : energyDomain positive B Y) :
        IntervalIntegrable (fun t => g t * deriv (Y j) t) volume 0 B :=
      (hY.2.1 j).intervalIntegrable_deriv.continuousOn_mul hg.continuous.continuousOn
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 B)
      (fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport (fun ht' => ht (hs ht')),zero_smul]),
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb.le]
    simp only [smul_eq_mul,mul_sub,mul_add,mul_left_comm (g _) a]
    rw [intervalIntegral.integral_sub (hm hH) (((hm hF).const_mul a).add (hm hG)),
      intervalIntegral.integral_add ((hm hF).const_mul a) (hm hG),
      intervalIntegral.integral_const_mul]
    linarith
  exact hae.mono fun _ ht hmem => sub_eq_zero.mp (ht hmem)

/-- The equality holds everywhere, including both endpoints. The energy only
enters through absolute continuity and approximation of the testing traces. -/
theorem faceSigma_separates (hb : 0 < B)
    (hF : energyDomain positive B F) (hG : energyDomain positive B G)
    (hH : energyDomain positive B H) (a : ℝ)
    (h : ∀ T, energyDomain positive B T →
      faceSigma B H T = a * faceSigma B F T + faceSigma B G T) : H = a • F + G := by
  funext j t
  change H j t = a * F j t + G j t
  by_cases ht : t ∈ Ioo 0 B
  · have hac {Y : Profile} (hY : energyDomain positive B Y) :
        AbsolutelyContinuousOnInterval (Y j) 0 t :=
      (hY.2.1 j).mono (by
        rw [uIcc_of_le ht.1.le,uIcc_of_le hb.le]
        exact Icc_subset_Icc_right ht.2.le)
    have hftc {Y : Profile} (hY : energyDomain positive B Y) :
        (∫ s in 0..t, deriv (Y j) s) = Y j t := by
      rw [(hac hY).integral_deriv_eq_sub,(hY.1.1 j).2 0 (by simp),sub_zero]
    rw [← hftc hH,← hftc hF,← hftc hG,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hac hF).intervalIntegrable_deriv.const_mul a)
        (hac hG).intervalIntegrable_deriv]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht.1.le]
    exact (faceSigma_deriv_eq hb hF hG hH a h j).mono fun _ hs hst =>
      hs ⟨hst.1,hst.2.trans_lt ht.2⟩
  · rw [(hH.1.1 j).2 t ht,(hF.1.1 j).2 t ht,(hG.1.1 j).2 t ht,mul_zero,zero_add]

end QG.Scalar.Measurements.Stations
