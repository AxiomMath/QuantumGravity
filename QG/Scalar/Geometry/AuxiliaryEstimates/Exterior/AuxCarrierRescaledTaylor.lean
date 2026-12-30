import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! The actual analytic coefficient has high rescaled Fourier L² cost
linear in the configuration's high norm. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

private local instance carrierRescaledTaylorLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem carrierRescaledNorm_tsum_le {ι : Type*} [Countable ι] (ε : ℝ) (m : ℕ)
    (f : ι → ModeDensity)
    (hs : (∑' i, carrierRescaledNorm ε m (f i)) < ∞) :
    carrierRescaledNorm ε m (fun l k => ∑' i, f i l k) ≤ ∑' i, carrierRescaledNorm ε m (f i) := by
  let X i := cylinderRescaledMode ε m (f i)
  have hX (i : ι) : MemLp (X i) 2 phaseFrequencyMeasure :=
    (ENNReal.le_tsum (f := fun i => carrierRescaledNorm ε m (f i)) i).trans_lt hs
  let Y (i : ι) : CylinderL2 := (hX i).toLp (X i)
  have hy (i : ι) : ‖Y i‖ₑ = carrierRescaledNorm ε m (f i) := Lp.enorm_toLp (hX i)
  have he := Lp.coeFn_tsum (f := Y) (by simpa only [hy] using hs.ne)
  have hY : ∀ᵐ p ∂phaseFrequencyMeasure, ∀ i, Y i p = X i p :=
    ae_all_iff.mpr (fun i => (hX i).coeFn_toLp)
  have he' : cylinderRescaledMode ε m (fun l k => ∑' i, f i l k) =ᵐ[phaseFrequencyMeasure]
      ⇑(∑' i, Y i) := by
    filter_upwards [hY, he] with p hp hsum
    rw [hsum]
    simp only [hp, X, cylinderRescaledMode, tsum_mul_left]
  change eLpNorm (cylinderRescaledMode ε m (fun l k => ∑' i, f i l k)) 2 phaseFrequencyMeasure ≤ _
  rw [eLpNorm_congr_ae he', ← Lp.enorm_def]
  simpa only [hy] using enorm_tsum_le_tsum_enorm (f := Y)

set_option maxHeartbeats 1400000 in
/-- The positive Taylor tail inherits a rescaled L² bound with one high
endpoint and a small unweighted Fourier L¹ radius. The bound has no
inverse power of the spatial rescaling. -/
theorem carrierRescaledNorm_modeTaylorSeries_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    {r : ℝ≥0} (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius)
    (ε : ℝ) (m : ℕ) {f : ι → ModeDensity} {h H : ℝ≥0∞}
    (hh : h < ∞) (hH : H < ∞) (hf : ∀ i l, Measurable (f i l))
    (h₁ : ∀ i, modeSourceNorm 0 1 (f i) ≤ h) (h₂ : ∀ i, carrierRescaledNorm ε m (f i) ≤ H)
    (hfit : 2 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)) *
      ((Fintype.card ι : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) :
    carrierRescaledNorm ε m (modeTaylorSeries (coordinateTaylorCoefficient P) f) ≤
      ((Fintype.card ι : ℝ≥0∞) * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n) * H := by
  let C := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)
  let N := (Fintype.card ι : ℝ≥0∞)
  let a := coordinateTaylorCoefficient P
  let T := ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n
  have hT : T < ∞ := formalTaylorTail_lt_top P hr hP
  have hterm (n : ℕ) (w : Fin (n+1) → ι) :
      carrierRescaledNorm ε m (modeTaylorTerm a f ⟨n,w⟩) ≤
        ‖P (n+1)‖ₑ * ((2*C)^n * h^n * H) := by
    change carrierRescaledNorm ε m (fun l k => (a ⟨n,w⟩ : ℂ) *
      modeMonomial n (fun i => f (w i)) l k) ≤ _
    rw [carrierRescaledNorm_const_mul]
    refine mul_le_mul' (coordinateTaylorCoefficient_bound P ⟨n,w⟩)
      ((carrierRescaledNorm_modeMonomial_le ε m hh hH (fun i => hf (w i))
        (fun i => h₁ (w i)) (fun i => h₂ (w i))).trans ?_)
    have hn : ((n+1 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^n := by
      have hnNat : n < 2^n := Nat.lt_two_pow_self
      exact_mod_cast (Nat.succ_le_of_lt hnNat)
    refine (mul_le_mul' hn le_rfl).trans_eq ?_
    change (2 : ℝ≥0∞)^n * (C^n * h^n * H) = (2*C)^n * h^n * H
    rw [show (2*C)^n = (2 : ℝ≥0∞)^n * C^n from mul_pow ..,
      ← mul_assoc ((2 : ℝ≥0∞)^n) (C^n * h^n) H,
      ← mul_assoc ((2 : ℝ≥0∞)^n) (C^n) (h^n)]
  have hsum : (∑' w : TaylorWord ι, carrierRescaledNorm ε m (modeTaylorTerm a f w)) ≤ (N*T)*H := by
    rw [ENNReal.tsum_sigma', mul_comm (N*T), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    have hX := ENNReal.tsum_le_tsum (fun w => hterm n w)
    refine hX.trans ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    change N^(n+1) * (‖P (n+1)‖ₑ * ((2*C)^n * h^n * H)) ≤ H * (N * (‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n))
    rw [pow_succ N]
    have hp : (2*C)^n * (N^n * h^n) ≤ (r : ℝ≥0∞)^n := by
      rw [← mul_pow N h, ← mul_pow]
      exact pow_le_pow_left' hfit _
    calc
      _ = H * (N * (‖P (n+1)‖ₑ * ((2*C)^n * (N^n * h^n)))) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp))
  exact (carrierRescaledNorm_tsum_le ε m _ (hsum.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp [N]) hT) hH))).trans hsum

set_option maxHeartbeats 1400000 in
/-- The same analytic coefficient that multiplies the projected equations
has the linear high-norm price. The original harmonic fit identifies the
coefficient, while unweighted Fourier L¹ pays the rescaled Taylor series. -/
theorem eLpNorm_carrierTaylorCoefficient_rescaled_le
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius)
    (s : ℕ) (A : ReducedComponent → HarmonicLp 1)
    (hA : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖A‖ₑ) < r)
    (ε : ℝ) (m : ℕ) {h H : ℝ≥0∞} (hh : h < ∞) (hH : H < ∞)
    (h₁ : ∀ j, modeSourceNorm 0 1 (sourceDensity s (A j)) ≤ h)
    (h₂ : ∀ j, carrierRescaledNorm ε m (sourceDensity s (A j)) ≤ H)
    (hfit : 2 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) :
    let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum A
    carrierRescaledNorm ε m (fun l k => normalizedCylinderCoefficient s B (l,k)) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ *
        ((Fintype.card ReducedComponent : ℝ≥0∞) * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n)) * H := by
  intro B
  let f (j : ReducedComponent) := sourceDensity s (A j)
  let T := modeTaylorSeries (coordinateTaylorCoefficient P) f
  let C := (auxFourierNormalization : ℂ)
  have hf (j l) : Measurable (f j l) := sourceDensity_measurable s (A j) l
  have hTail := (sourceTaylorSum_smooth_and_density s P A hr hP hA).2
  have he := cylinder_ae_of_mode (sourceDensity_measurable s B)
    (modeTaylorSeries_measurable (coordinateTaylorCoefficient P) hf) hTail
  have hn : (fun p : PhaseFrequency => normalizedCylinderCoefficient s B (p.1,p.2))
      =ᵐ[phaseFrequencyMeasure] fun p => C * T p.1 p.2 := by
    filter_upwards [normalizedCylinderCoefficient_ae s B, he] with p hp h
    change normalizedCylinderCoefficient s B p = _
    rw [hp, h]
  have hn' :
      carrierRescaledNorm ε m (fun l k => normalizedCylinderCoefficient s B (l,k)) =
        carrierRescaledNorm ε m (fun l k => C * T l k) :=
    eLpNorm_congr_ae (hn.mono fun p hp => by simp only [cylinderRescaledMode, hp])
  rw [hn', carrierRescaledNorm_const_mul, mul_assoc]
  exact mul_le_mul' le_rfl (carrierRescaledNorm_modeTaylorSeries_le P hr hP ε m hh hH hf h₁ h₂ hfit)

end QG.Scalar.Geometry.AuxiliaryPrice
