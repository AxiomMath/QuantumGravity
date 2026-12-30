import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigPrincipal
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellCrossBound

/-! Integration of the lower-order terms in the configuration Hessian. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Set Metric Filter MeasureTheory
open scoped ENNReal

open private RimJet from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private rimConfigLocal from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private rimRatePrincipal from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigCoefficient
open private holder_three_six from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private rimPair from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private rimShell_lpNorm_ballConstant from QG.Scalar.Measurements.Survey.Rim.PilotRimShellSupport

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- On a closed ball, an undifferentiated auxiliary value gains the
radius when converting from spatial L⁶ to L². -/
theorem rimShell_restrict_value {y : Space3} {r : ℝ} (hr : 0 ≤ r)
    {f : Function3} (hf : MemLp f 6 volume) :
    let g := (closedBall y r).indicator f
    MemLp g 2 volume ∧ lpNorm g 2 volume ≤
      ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r) * lpNorm f 6 volume := by
  intro g
  let b : Function3 := (closedBall y r).indicator (fun _ => 1)
  have hb : MemLp b 3 volume :=
    memLp_indicator_const 3 measurableSet_closedBall.nullMeasurableSet 1
      (.inr measure_closedBall_lt_top.ne)
  have he : b * f = g := by
    funext x
    by_cases hx : x ∈ closedBall y r
    · simp [b,g,hx]
    · simp [b,g,hx]
  have hNorm : lpNorm b 3 volume = (Real.pi * 4 / 3) ^ (1/3 : ℝ) * r := by
    simpa only [one_mul] using rimShell_lpNorm_ballConstant (y := y) hr zero_le_one
  have : ENNReal.HolderTriple 3 6 2 := holder_three_six
  rw [← he, ← hNorm]
  exact ⟨hb.mul hf, spatial_lpNorm_mul hb hf⟩

private theorem rimShell_integral_pointwise {F a b d e : Function3}
    (hF : AEStronglyMeasurable F volume) {C : ℝ} (hC : 0 ≤ C)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hd : MemLp d 2 volume) (he : MemLp e 2 volume)
    (hDom : ∀ᵐ x ∂volume, ‖F x‖ ≤ C * (‖a x‖*‖d x‖ + ‖a x‖*‖e x‖ + ‖b x‖*‖d x‖)) :
    Integrable F ∧ |∫ x, F x| ≤ C * (lpNorm a 2 volume * lpNorm d 2 volume +
      lpNorm a 2 volume * lpNorm e 2 volume + lpNorm b 2 volume * lpNorm d 2 volume) := by
  let A : Function3 := fun x => ‖a x‖ * ‖d x‖
  let B : Function3 := fun x => ‖a x‖ * ‖e x‖
  let D : Function3 := fun x => ‖b x‖ * ‖d x‖
  obtain ⟨hAi,hAb⟩ := spatial_holder_pair ha.norm hd.norm
  obtain ⟨hBi,hBb⟩ := spatial_holder_pair ha.norm he.norm
  obtain ⟨hDi,hDb⟩ := spatial_holder_pair hb.norm hd.norm
  change Integrable A volume at hAi
  change Integrable B volume at hBi
  change Integrable D volume at hDi
  have hMajor : Integrable (fun x => C * (A x + B x + D x)) :=
    ((hAi.add hBi).add hDi).const_mul C
  refine ⟨hMajor.mono' hF hDom,?_⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x, F x‖ ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * (A x + B x + D x) :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hMajor hDom
    _ ≤ _ := by
      rw [integral_const_mul]
      change C * (∫ x, (A+B) x + D x) ≤ _
      rw [integral_add (hAi.add hBi) hDi]
      change C * ((∫ x, A x+B x) + ∫ x, D x) ≤ _
      rw [integral_add hAi hBi]
      apply mul_le_mul_of_nonneg_left _ hC
      simp only [lpNorm_norm ha.aestronglyMeasurable,lpNorm_norm hb.aestronglyMeasurable,
        lpNorm_norm hd.aestronglyMeasurable,lpNorm_norm he.aestronglyMeasurable] at hAb hBb hDb
      exact add_le_add (add_le_add (le_abs_self _ |>.trans hAb) (le_abs_self _ |>.trans hBb))
        (le_abs_self _ |>.trans hDb)

/-- The exact lower-order integral on a ball is controlled by the L²
value and rate norms. The first slot can be restricted to the ball. -/
theorem rimShell_configuration_integral (c : Constants) {S : Set ValueCoordinates}
    (hS : IsCompact S) (hP : ∀ z ∈ S, 0 < (DensityValues.ofCoords z).metric.det)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ {K : Set Space3} (hK : MeasurableSet K) (p u v : Space3 → RimJet)
      (hBase : ∀ x ∈ K, (p x).1 ∈ S ∧ ‖(p x).2‖ ≤ M)
      (hOff : ∀ x ∉ K, v x = 0),
      let F := fun x => rimConfigLocal c (p x) (u x) (v x) - rimRatePrincipal c (p x) (u x) (v x)
      let a := K.indicator fun x => ‖(u x).1‖
      let b := fun x => ‖(u x).2‖
      let d := fun x => ‖(v x).1‖
      let e := fun x => ‖(v x).2‖
      AEStronglyMeasurable F volume → MemLp a 2 volume → MemLp b 2 volume →
      MemLp d 2 volume → MemLp e 2 volume →
      Integrable F ∧ |∫ x, F x| ≤ C*(lpNorm a 2 volume * lpNorm d 2 volume +
        lpNorm a 2 volume * lpNorm e 2 volume + lpNorm b 2 volume * lpNorm d 2 volume) := by
  obtain ⟨C,hC,hBound⟩ := rimShell_configurationCoefficient c hS hP hM
  refine ⟨C,hC,?_⟩
  intro K _ p u v hBase hOff F a b d e hF ha hb hd he
  refine rimShell_integral_pointwise hF hC ha hb hd he (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · have h := hBound (p x) (hBase x hx).1 (hBase x hx).2 (u x) (v x)
    simpa [F,a,b,d,e,indicator_of_mem hx,Real.norm_eq_abs,norm_nonneg] using h
  · simp [F,a,b,d,e,hOff x hx,rimConfigLocal,rimRatePrincipal,rimPair]


end QG.Scalar.Geometry.Dirichlet
