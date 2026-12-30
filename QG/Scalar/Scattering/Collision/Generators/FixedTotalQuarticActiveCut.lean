import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticRowTransport
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticMassCut

/-! Low-scale rows on the actual pulled-back two-particle phase measure. -/

noncomputable section
open Filter MeasureTheory Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private measurable_trialPairBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

/-- The active parameter of the canonical pair prescription. -/
def quarticActiveScale (c : Constants) (p : Shell 2) : ℝ :=
  c.G * invariantMass (total p) ^ 2 / c.hbar

theorem measurable_quarticActiveScale (c : Constants) : Measurable (quarticActiveScale c) := by
  unfold quarticActiveScale invariantMass minkowski total nullVec
  fun_prop

/-- A cut on the invariant active scale is a cut on the fixed input shape,
rescaled by the same full mass squared for every spectator configuration. -/
theorem quarticActiveScale_shellAt (c : Constants) (p : Shell 2) {P : Four} (hP : P ∈ futureCone) :
    quarticActiveScale c (shellAt p (invariantMass P) P) =
      invariantMass P ^ 2 * quarticActiveScale c p := by
  unfold quarticActiveScale
  rw [quartic_shellAt_total_scale p hP]
  ring

private def quarticSmallBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (δ : ℝ)
    (p q : Shell 2) (i j : Spins 2) : ℂ :=
  if quarticActiveScale c p ≤ δ then trialPrescribedBlock A c β 2 2 p q i j else 0

private theorem measurable_quarticSmallBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) (δ : ℝ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => quarticSmallBlock A c β δ z.1 z.2 i j) := by
  exact Measurable.ite (measurableSet_le ((measurable_quarticActiveScale c).comp measurable_fst) measurable_const)
    (measurable_trialPairBlock A c β hβ i j) measurable_const

private theorem angular_rows_to_occupation_rows {Q : Four} {K : Shell 2 × Shell 2 → ℝ≥0∞}
    (hK : Measurable K) (C : ℝ≥0∞)
    (h : ∀ _hQ : Q ∈ futureCone, ∀ a : Angle,
      (∫⁻ b, K (boostedRestPair Q a,boostedRestPair Q b) ∂phaseTwo) ≤ C ∧
      (∫⁻ b, K (boostedRestPair Q b,boostedRestPair Q a) ∂phaseTwo) ≤ C) :
    (∀ᵐ p ∂occupationFibreMeasure 0 Q, (∫⁻ q, K (p,q) ∂occupationFibreMeasure 0 Q) ≤ C) ∧
    (∀ᵐ q ∂occupationFibreMeasure 0 Q, (∫⁻ p, K (p,q) ∂occupationFibreMeasure 0 Q) ≤ C) := by
  by_cases hQ : Q ∈ futureCone
  · have he : Measurable (boostedRestPair Q) := measurable_boostedRestPair.of_uncurry_left
    let μ := Measure.map (boostedRestPair Q) phaseTwo
    have hμ : occupationFibreMeasure 0 Q = μ := by simp only [occupationFibreMeasure,hQ,ite_true,μ]
    let : IsFiniteMeasure μ := hμ ▸ occupationFibreMeasure_finite 0 Q
    rw [hμ]
    constructor
    · apply (ae_map_iff he.aemeasurable (measurableSet_le (hK.lintegral_prod_right' (ν := μ)) measurable_const)).mpr
      exact Eventually.of_forall fun a => by
        have hrow : Measurable (fun q => K (boostedRestPair Q a,q)) :=
          hK.comp (measurable_const.prodMk measurable_id)
        rw [show μ = Measure.map (boostedRestPair Q) phaseTwo from rfl, lintegral_map hrow he]
        exact (h hQ a).1
    · apply (ae_map_iff he.aemeasurable (measurableSet_le (hK.lintegral_prod_left' (μ := μ)) measurable_const)).mpr
      exact Eventually.of_forall fun a => by
        have hrow : Measurable (fun p => K (p,boostedRestPair Q a)) :=
          hK.comp (measurable_id.prodMk measurable_const)
        rw [show μ = Measure.map (boostedRestPair Q) phaseTwo from rfl, lintegral_map hrow he]
        exact (h hQ a).2
  · simp [occupationFibreMeasure, hQ]

/-- The quartic part removed by the small active mass cut has Schur loss at
most a constant times the square root of the cutoff. The same bound holds
for both rows on the common active occupation measure. -/
theorem quarticSmallBlock_rows_shellAt (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (i j : Spins 2) :
    ∃ D ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (Q : Four) {P : Four} (_hP : P ∈ futureCone),
      let e (p : Shell 2) := shellAt p (invariantMass P) P
      let J (p q : Shell 2) := if invariantMass P ^ 2 * quarticActiveScale c p ≤ δ then
        ‖trialPrescribedBlock A c β 2 2 (e p) (e q) i j‖ₑ else 0
      (∀ᵐ p ∂occupationFibreMeasure 0 Q, (∫⁻ q, J p q ∂occupationFibreMeasure 0 Q) ≤
        ENNReal.ofReal (D * Real.sqrt δ)) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q, (∫⁻ p, J p q ∂occupationFibreMeasure 0 Q) ≤
        ENNReal.ofReal (D * Real.sqrt δ)) := by
  obtain ⟨D, hD, hrows⟩ := trialQuartic_angular_rows_small_scale A c β hB i j
  refine ⟨D, hD, ?_⟩
  intro δ hδ Q P hP
  let R := (pairBoost P hP).L (invariantMass P • Q)
  let K (z : Shell 2 × Shell 2) := ‖quarticSmallBlock A c β δ z.1 z.2 i j‖ₑ
  have hKR := (measurable_quarticSmallBlock A c β hβ δ i j).enorm
  have hrowsR := angular_rows_to_occupation_rows (Q := R) hKR (ENNReal.ofReal (D*Real.sqrt δ))
    (fun hR a => ?_)
  · have h := quartic_schur_rows_shellAt Q hP hKR _ hrowsR.1 hrowsR.2
    simpa only [K, quarticSmallBlock, apply_ite (fun z : ℂ => ‖z‖ₑ),
      enorm_zero, quarticActiveScale_shellAt _ _ hP] using h
  · have he (b : Angle) : quarticActiveScale c (boostedRestPair R b) =
        c.G * invariantMass R ^ 2 / c.hbar := by
      unfold quarticActiveScale
      rw [total_boostedRestPair R hR b]
    by_cases ht : c.G * invariantMass R ^ 2 / c.hbar ≤ δ
    · simpa only [K, quarticSmallBlock, he, ite_eq_left ht] using hrows δ hδ R hR ht a
    · simp only [quarticSmallBlock, he, ite_eq_right ht, enorm_zero, lintegral_zero, zero_le, and_self]

end QG.Scalar.Scattering
