import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeInterpolate
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier

/-! Compactness of the amplified radial contraction of a localized tensor. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

set_option autoImplicit false

private abbrev Envelope := 𝓢(Space3, ℂ)

private def radialCoordinate (i : Axis) (y : Space3) (z : ℝ) (f : Envelope) : Envelope :=
  (y i : ℂ) • f + (z : ℂ) • grazingSchwartzX i f

private theorem radialCoordinate_apply (i : Axis) (y : Space3) (z : ℝ)
    (f : Envelope) (X : Space3) :
    radialCoordinate i y z f X = ((y + z • X) i : ℂ) * f X := by
  simp only [radialCoordinate, add_apply, smul_apply, smul_eq_mul, grazingSchwartzX_apply,
    grazingCoordinate, PiLp.add_apply, PiLp.smul_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem radialCoordinate_continuous {A : Type*} [TopologicalSpace A]
    {y : A → Space3} {z : A → ℝ} {f : A → Envelope}
    (hy : Continuous y) (hz : Continuous z) (hf : Continuous f) (i : Axis) :
    Continuous (fun a => radialCoordinate i (y a) (z a) (f a)) :=
  (((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).continuous.comp hy).smul hf).add
    ((Complex.continuous_ofReal.comp hz).smul ((grazingSchwartzX i).continuous.comp hf))

private theorem radialEnvelope {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R : ℝ) :
    ∃ E : Set 𝓢(Space3, ℂ), IsCompact E ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ y : Space3, ‖y‖ ≤ R → ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let e := fun X : Space3 => let x := y + l⁻¹ • X
      ∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X
    ∃ f ∈ E, ∀ X, f X = e X := by
  let S : Set (Axis → Envelope) := univ.pi (fun _ => U)
  let T : Set (Axis → Axis → Envelope) := univ.pi (fun _ => S)
  let K := closedBall (0 : Space3) R ×ˢ (Icc (0:ℝ) 1 ×ˢ T)
  have hT : IsCompact T := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hU
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_Icc.prod hT)
  let F (a : Space3 × ℝ × (Axis → Axis → Envelope)) : Envelope :=
    ∑ i : Axis, ∑ j : Axis,
      radialCoordinate i a.1 a.2.1 (radialCoordinate j a.1 a.2.1 (a.2.2 i j))
  have hF : Continuous F := by
    dsimp only [F]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hEntry : Continuous (fun a : Space3 × ℝ × (Axis → Axis → Envelope) => a.2.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd.snd)
    exact radialCoordinate_continuous continuous_fst continuous_snd.fst
      (radialCoordinate_continuous continuous_fst continuous_snd.fst hEntry j) i
  refine ⟨F '' K, hK.image hF, ?_⟩
  intro l hl y hy H hH e
  have hMem : (y, l⁻¹, H) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr hy,
      ⟨⟨inv_nonneg.mpr (zero_le_one.trans hl), inv_le_one_of_one_le₀ hl⟩, fun i _ j _ => hH i j⟩⟩
  let f := F (y, l⁻¹, H)
  have hf : f ∈ F '' K := ⟨(y, l⁻¹, H), hMem, rfl⟩
  have hEval (X : Space3) : f X = e X := by
    simp only [f, F, e, sum_apply, radialCoordinate_apply, mul_assoc]
  exact ⟨f,hf,hEval⟩

/-- Small squared L² radial error allows amplification by the requested power
of the localization scale within a single compact family. -/
theorem pilotGrazingRadialCompact {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R : ℝ) (n : ℕ) :
    ∃ E : Set 𝓢(Space3, ℂ), IsCompact E ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ y : Space3, ‖y‖ ≤ R → ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let e := fun X : Space3 => let x := y + l⁻¹ • X
      ∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X
    (l^n)^8 * (∫ X, ‖e X‖^2) ≤ 1 →
    ∃ h ∈ E, ∀ X, (l:ℂ)^n * e X = h X := by
  obtain ⟨A,hA,realize⟩ := radialEnvelope hU R
  obtain ⟨E, hE, hInterpolate⟩ := pilotGrazingEnvelopeInterpolate hA
  refine ⟨E, hE, ?_⟩
  intro l hl y hy H hH e hSmall
  obtain ⟨f,hf,hEval⟩ := realize l hl y hy H hH
  change ∀ X, f X = e X at hEval
  have hSmallF : (l^n)^8 * (∫ X, ‖f X‖^2) ≤ 1 := by
    simpa only [hEval] using hSmall
  refine ⟨((l^n : ℝ) : ℂ) • f, hInterpolate (l^n) (one_le_pow₀ hl) f hf hSmallF, fun X => ?_⟩
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_pow, hEval]

end QG.Scalar.Measurements.Stations
