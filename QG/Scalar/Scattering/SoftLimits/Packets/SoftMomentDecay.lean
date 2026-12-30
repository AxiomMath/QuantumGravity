import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentCommute
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentFinite

/-! Vanishing fixed angular moments survive the principal value, at
arbitrary moving conjugation times. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private momentFinite_norm_sq from QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentFinite

abbrev SoftMomentL2 := RadialProductL2 ((volume : Measure Space3).prod phaseTwo)

def SoftMomentDecay (f : ℕ → SoftMomentL2) : Prop :=
  (∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) ∧
  ∀ g : Angle → ℂ, Measurable g → (∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) →
    Tendsto (fun n => ∫ z, ‖∫ θ, g θ * f n ((z.1, θ), z.2) ∂phaseTwo‖ ^ 2
      ∂((volume : Measure Space3).prod (volume : Measure ℝ))) atTop (𝓝 0)

theorem softMoment_conjugate_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ϑ : Cutoff) {v : X → Space3} (hv : Measurable v)
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (t : ℝ) (f : RadialProductL2 μ) :
    ‖productRadialConjugate ϑ hv T t f‖ ≤ ‖T‖ * ‖f‖ := by
  rw [productRadialConjugate,LinearIsometry.norm_map]
  exact ((radialProductOperator μ T).le_opNorm _).trans
    (mul_le_mul (norm_radialProductOperator_le T) (LinearIsometry.norm_map _ _).le
      (norm_nonneg _) (norm_nonneg _))

theorem SoftMomentDecay.conjugate {f : ℕ → SoftMomentL2} (h : SoftMomentDecay f)
    (ϑ : Cutoff) (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (s : ℕ → ℝ) :
    SoftMomentDecay (fun n => productRadialConjugate ϑ measurable_fst T (s n) (f n)) := by
  obtain ⟨⟨M,hM⟩,hlim⟩ := h
  refine ⟨⟨‖T‖ * M,fun n => (softMoment_conjugate_norm ϑ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))⟩,?_⟩
  rintro g hg ⟨C,hC⟩
  choose G hG hP using fun n => softMoment_commute ϑ T (s n) (f n) hg hC
  have ht : Tendsto (fun n => ‖G n‖ ^ 2) atTop (𝓝 0) := by
    refine (hlim g hg ⟨C,hC⟩).congr fun n => ?_
    rw [momentFinite_norm_sq]
    exact integral_congr_ae ((hG n).mono fun _ he => by dsimp only; rw [he])
  have hs := ht.const_mul (‖T‖ ^ 2)
  rw [mul_zero] at hs
  have hz : Tendsto (fun n =>
      ‖productRadialConjugate ϑ measurable_id T (s n) (G n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hs
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (softMoment_conjugate_norm ϑ _ _ _ _) _
  refine hz.congr fun n => ?_
  rw [momentFinite_norm_sq]
  exact integral_congr_ae ((hP n).mono fun _ he => by dsimp only; rw [he])

end QG.Scalar.Scattering
