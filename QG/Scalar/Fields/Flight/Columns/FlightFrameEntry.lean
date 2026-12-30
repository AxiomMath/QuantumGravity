import QG.Scalar.Fields.Flight.Columns.FlightFramePlancherel
import QG.Scalar.Fields.Flight.Columns.FlightFrameFourier
import QG.Scalar.Fields.Flight.Columns.FlightFrameModulus

/-! Freeze a single reflected multiplication before projection. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- On either Fourier representative of a tensor entry the same truncated
spatial moment prices the coefficient change. -/
theorem flight_frame_entry {y : Space3} {r H K : ℝ} {d f : Space3 → ℂ}
    (hd : Measurable d) (hi : Integrable d)
    (hc : ∀ x, ‖radialAngularInverse d x - (r:ℂ)‖ ≤ K * min 1 ‖x-y‖)
    (g : 𝓢(Space3, ℂ))
    (hf : (∀ k, f k = faceFlatComplexFourier g k) ∨
      (∀ k, f k = conj (faceFlatComplexFourier g (-k))))
    (h : (∫ x, (min 1 ‖x-y‖ * ‖g x‖)^2) ≤ H^2) :
    let q := fun k => radialAngularProductSpectrum d f k - (r:ℂ) * f k
    MemLp q 2 volume ∧ (∫ k, ‖q k‖^2) ≤ (K*H)^2 := by
  have hf' : Measurable f ∧ Integrable f ∧ MemLp f 2 volume ∧
      ∀ x, ‖radialAngularInverse f x‖ = ‖g x‖ := by
    let F := faceFlatComplexFourier g
    rcases hf with he|he
    · have e : f = F := funext he
      rw [e]
      exact ⟨F.continuous.measurable,F.integrable,F.memLp 2 volume,
        fun x => congrArg norm (flight_frame_fourier g x).1⟩
    have e : f = fun k => conj (F (-k)) := funext he
    rw [e]
    have hneg := Measure.measurePreserving_neg (volume : Measure Space3)
    have hm : Measurable (fun k => conj (F (-k))) :=
      (continuous_star.comp (F.continuous.comp continuous_neg)).measurable
    have hnorm (k : Space3) : ‖conj (F (-k))‖ = ‖F (-k)‖ := Complex.norm_conj _
    refine ⟨hm,?_,?_,fun x => ?_⟩
    · exact (hneg.integrable_comp_of_integrable F.integrable).mono hm.aestronglyMeasurable
        (.of_forall fun k => (hnorm k).le)
    · exact ((F.memLp 2 volume).comp_measurePreserving hneg).mono hm.aestronglyMeasurable
        (.of_forall fun k => (hnorm k).le)
    · exact (congrArg norm (flight_frame_fourier g x).2).trans (Complex.norm_conj _)
  have hclip : Integrable (fun x => (min 1 ‖x-y‖ * ‖g x‖)^2) := by
    have hg := (g.memLp 2 volume).integrable_norm_pow (by decide : 2 ≠ 0)
    refine hg.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)) 2
  obtain ⟨hq,he⟩ := flight_frame_plancherel hd hi hf'.1 hf'.2.1 hf'.2.2.1 r
  refine ⟨hq,he.trans_le ?_⟩
  calc
    _ ≤ ∫ x, K^2 * (min 1 ‖x-y‖ * ‖g x‖)^2 := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        (hclip.const_mul _) (.of_forall fun x => ?_)
      dsimp only
      rw [norm_mul,hf'.2.2.2,← mul_pow,← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)) 2
    _ ≤ _ := by
      rw [integral_const_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end QG.Scalar.Fields
