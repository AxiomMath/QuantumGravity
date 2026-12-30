import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Analytic Fourier substitution with a small unweighted L¹ ball
and a linear high rescaled L² bound. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

set_option maxHeartbeats 1500000 in
theorem exists_analyticMode_rescaled_high_readout {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : (ι → ℝ) → ℝ} (hg : AnalyticAt ℝ g 0) (hg₀ : g 0 = 0) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
      ∀ (ε : ℝ) (f : ι → ModeDensity) {h H : ℝ≥0∞}, h ≤ δ → H < ∞ →
        (∀ i l, Measurable (f i l)) →
        (∀ i, modeSourceNorm 0 1 (f i) ≤ h) →
        (∀ i, carrierRescaledNorm ε m (f i) ≤ H) →
        ∃ F : ModeDensity, (∀ l, Measurable (F l)) ∧ modeSourceNorm 0 1 F < ∞ ∧
          carrierRescaledNorm ε m F ≤ K * H ∧
          ∀ (Q t : ℝ) (x : Space3) (z : ι → ℝ),
            (∀ i, evalMode Q (f i) t x = (z i : ℂ)) → evalMode Q F t x = (g z : ℂ) := by
  classical
  obtain ⟨p,R,hp⟩ := hg
  obtain ⟨r,hr₀,hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : 0 < r := by exact_mod_cast hr₀
  have hrp := hrR.trans_le hp.r_le
  let N : ℝ≥0∞ := Fintype.card ι
  let L := ‖(auxFourierNormalization : ℂ)‖ₑ
  let W := ENNReal.ofReal ((4 : ℝ)^m)
  let A := 2 * (L * W) * N
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.natCast_lt_top _).ne
  let K := N * ∑' n : ℕ, ‖p (n+1)‖ₑ * (r : ℝ≥0∞)^n
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top p hr hrp)
  let d : ℝ := (r : ℝ) / (A.toReal + 1)
  have hd : 0 < d := div_pos (by exact_mod_cast hr) (by positivity)
  have hfitD : A * ENNReal.ofReal d ≤ (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc
      A.toReal * d ≤ (A.toReal + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = r := by dsimp [d]; field_simp
  refine ⟨ENNReal.ofReal d,K,ENNReal.ofReal_pos.mpr hd,hK,?_⟩
  intro ε f h H hh hH hf hLow hHigh
  have hh' : h < ∞ := hh.trans_lt ENNReal.ofReal_lt_top
  have hfit : 2 * (L * W) * (N * h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_right hh A).trans hfitD
  have hW : 1 ≤ W := ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
  have hN : 1 ≤ N := by
    change (1 : ℝ≥0∞) ≤ (Fintype.card ι : ℕ)
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
    exact_mod_cast hcard
  have hLW : L ≤ L * W := le_mul_of_one_le_right' hW
  have hL2 : L * W ≤ 2 * (L * W) := le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hOne : L * (N * h) ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' (hLW.trans hL2) le_rfl).trans hfit
  have hLh : L * h ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' le_rfl (le_mul_of_one_le_left' hN)).trans hOne
  let F := modeTaylorSeries (coordinateTaylorCoefficient p) f
  have hMajor := coordinateTaylorMajorant_lt_top 0 p hLow hh'
    (by simpa only [pow_zero,ENNReal.ofReal_one,mul_one,L,N] using hOne) hr hrp
  refine ⟨F,modeTaylorSeries_measurable _ hf,(modeTaylorSeries_L1 0 _ hf).trans_lt hMajor,?_,?_⟩
  · exact carrierRescaledNorm_modeTaylorSeries_le p hr hrp ε m hh' hH hf hLow hHigh hfit
  · intro Q t x z hz
    have hz' (i : ι) : ‖z i‖ ≤ (r : ℝ) := by
      apply ENNReal.ofReal_le_coe.mp
      rw [← Complex.norm_real, ofReal_norm, ← hz i]
      exact (evalMode_enorm_le (s := 0) Q t x (fun l => (hf i l).aestronglyMeasurable)).trans
        ((mul_le_mul_right (hLow i) _).trans hLh)
    have hzBall : z ∈ eball (0 : ι → ℝ) R := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr ((pi_norm_le_iff_of_nonneg r.coe_nonneg).mpr hz')).trans_lt hrR
    simpa only [hg₀,Complex.ofReal_zero,zero_add,F] using
      (evalMode_formalTaylor 0 hp hzBall Q t x hf (fun i => (hLow i).trans_lt hh') hz hMajor)

private def gradientArgument (i : Bool) :
    ((Bool × ReducedComponent) → ℝ) →L[ℝ] (ReducedComponent → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i,j)

def carrierMassDirectional (w : (Bool × ReducedComponent) → ℝ) : ℝ :=
  fderiv ℝ reducedMassPerturbation (gradientArgument false w) (gradientArgument true w)

theorem analyticAt_carrierMassDirectional : AnalyticAt ℝ carrierMassDirectional 0 := by
  let X := gradientArgument false
  let V := gradientArgument true
  have hAt : AnalyticAt ℝ (fderiv ℝ reducedMassPerturbation) (X 0) := by
    simpa only [map_zero] using analyticAt_reducedMassPerturbation.fderiv
  have hX : AnalyticAt ℝ (fun z => fderiv ℝ reducedMassPerturbation (X z)) 0 :=
    hAt.comp (X.analyticAt 0)
  have hPair := (V.analyticAt 0).prod hX
  have hApply := (ContinuousLinearMap.apply ℝ (E := ReducedComponent → ℝ) ℝ).analyticAt_bilinear
    (V 0, fderiv ℝ reducedMassPerturbation (X 0))
  exact hApply.comp (f := fun z => (V z, fderiv ℝ reducedMassPerturbation (X z))) hPair

theorem carrierMassDirectional_zero : carrierMassDirectional 0 = 0 := by
  unfold carrierMassDirectional
  simp only [map_zero]

end QG.Scalar.Geometry.AuxiliaryPrice
