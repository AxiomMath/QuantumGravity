import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularEnvelopes

/-! Centered angular powers for the actual smooth scalar bump in each
signed carrier of the reciprocal TT construction. -/

noncomputable section
open Set
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel
open private complexify from QG.Boson.Labels.Fourier

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Every centered angular power on a signed input to the literal
compact TT operator has a compact envelope with uniform seminorms.
The angular gap scale is K² ε⁴ and the factor paid by each power
is K² ε⁶. The same compact parameter set may bound both signs. -/
theorem grazingLiteralModulatedBump_angularEnvelopes
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {A : Set GrazingAngularParameters} (hA : IsCompact A) (m : ℕ) :
    ∃ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) ∧
      ∀ (z v q : Space3) {δ ε κ : ℝ}, 0 < δ → 0 < ε → 0 < κ →
      (z, v, q, δ, ε, (κ * δ)⁻¹) ∈ A →
      (∀ i, grazingCross z q i = ε^2 * v i) →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let ξ := K • q
      let centerValue := (K * ε^2)^2 * ‖v‖^2
      let wave := fun x => grazingCarrierPhase ξ x * (b (d⁻¹ • (x - z)) : ℂ)
      ∃ e : 𝓢(Space3, ℂ), (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i e ≤ S i) ∧
        ∀ y, (grazingAngularCentered centerValue)^[m] wave (z + d • y) =
          grazingCarrierPhase ξ (z + d • y) * ((K^2 * ε^6 : ℝ) : ℂ)^m * e y := by
  have hbC (y : Space3) (hy : y ∉ H) : complexify b y = 0 := by
    change (b y : ℂ) = 0
    rw [hb y hy, Complex.ofReal_zero]
  obtain ⟨S, hS, bound⟩ :=
    grazingAngularScaledResidual_iterate_envelopes (complexify b) hH hbC hA m
  refine ⟨S, hS, ?_⟩
  intro z v q δ ε κ hδ hε hκ hp center d K ξ centerValue wave
  obtain ⟨e, he, hProfile⟩ := bound (z, v, q, δ, ε, (κ * δ)⁻¹) hp
  refine ⟨e, he, fun y => ?_⟩
  let f := fun x : Space3 => (b (d⁻¹ • (x - z)) : ℂ)
  have hChart : ContDiff ℝ ∞ (fun x : Space3 => d⁻¹ • (x - z)) := by fun_prop
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp (b.smooth ⊤)).comp hChart
  have hd : 0 < d := by dsimp only [d]; positivity
  have hLiteral : (fun x => f (z + d • x)) = complexify b := by
    funext x
    change (b (d⁻¹ • ((z + d • x) - z)) : ℂ) = (b x : ℂ)
    rw [add_comm z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  have hPhysical := grazingAngularCentered_iterate_grazingChart hf z v q hδ hε hκ center m y
  change (grazingAngularCentered centerValue)^[m] wave (z + d • y) =
    grazingCarrierPhase ξ (z + d • y) * ((K^2 * ε^6 : ℝ) : ℂ)^m *
      (grazingAngularScaledResidual z v q δ ε (κ * δ)⁻¹)^[m] (fun x => f (z + d • x)) y at hPhysical
  rw [hPhysical, hLiteral, hProfile]

end QG.Scalar.Laboratory.NativePilotAdmission
