import QG.Canonical.RadialForms
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPairDisintegrate
import QG.Scalar.Scattering.Radial.OccupationLogMassProduct
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea

/-! Exact log-mass and rest-angle coordinates for a conserving pair entry. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

open private softPairChart measurable_softPairChart pairRestConservingMeasure_eq_softPairChart
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftPairDisintegrate
open private unitRestPairShape unitRestPairShape_preserving restShellAt_unitRestPairShape
  from QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The outgoing ordered pair at the specified laboratory momentum, angle and log mass. -/
def softMomentPair (ϑ : Cutoff) (z : (Space3 × Angle) × ℝ) : Shell 2 :=
  boostedRestPair (momentumAt ϑ z.1.1 z.2) z.1.2

/-- The square root of the pair measure density in log-mass coordinates. -/
def softMomentDensity (ϑ : Cutoff) (z : (Space3 × Angle) × ℝ) : ℂ :=
  (halfDensity 2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ)

private def softMomentEntryFrame (z : (Space3 × Angle) × ℝ) : OccupationLogMassSpace 0 :=
  ((z.1.1, (unitRestPairShape z.1.2).val), z.2)

private theorem softMomentEntryFrame_preserving :
    MeasurePreserving softMomentEntryFrame
      (((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ))
      (occupationLogMassProduct 0) := by
  let : SFinite ((volume : Measure Space3).prod phaseTwo) := Measure.prod.instSFinite
  let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure 0)) :=
    Measure.prod.instSFinite
  have h : MeasurePreserving (Subtype.val : RestShapes 0 → Shell 2)
      (restShapeVolume 0) (occupationRestMeasure 0) :=
    ⟨measurable_subtype_coe, map_restShapeVolume 0⟩
  exact ((MeasurePreserving.id (volume : Measure Space3)).prod
    (h.comp unitRestPairShape_preserving)).prod (MeasurePreserving.id (volume : Measure ℝ))

private theorem softMomentEntryFrame_shell (ϑ : Cutoff) (z : (Space3 × Angle) × ℝ) :
    occupationLogMassShell ϑ (softMomentEntryFrame z) = softMomentPair ϑ z := by
  have h := restShellAt_unitRestPairShape (momentumAt ϑ z.1.1 z.2) z.1.2
  change shellAt (unitRestPairShape z.1.2).val (invariantMass (momentumAt ϑ z.1.1 z.2))
    (momentumAt ϑ z.1.1 z.2) = softMomentPair ϑ z at h
  rw [invariantMass_momentumAt] at h
  exact h

private theorem softMomentEntry_timelike :
    (volume : Measure (Shell 2)).restrict pairTimelike = volume := by
  simpa only [occupationFirstPairTimelike_zero] using restrict_occupationFirstPairTimelike 0

private theorem softMomentEntry_pairMeasure {c : Constants} {x : Realized c} (p : Packets x) :
    p.measure 2 2 =
      Measure.map softPairChart ((occupationPacketMeasure 0).prod phaseTwo) := by
  rw [show p.measure 2 2 = pairRestConservingMeasure from
    conservation_unique (p.coarea 2 2 (by decide) (by decide)) pairRestConservingMeasure_spec,
    pairRestConservingMeasure_eq_softPairChart]
  change Measure.map softPairChart
    ((((volume : Measure (Shell 2)).restrict pairTimelike).withDensity
      (fun q => ENNReal.ofReal (onShell q))).prod phaseTwo) = _
  rw [softMomentEntry_timelike, occupationPacketMeasure]

/-- The conserving entry in the outgoing log-mass chart has one half
density on each packet and the incoming rest-angle measure on the same total. -/
theorem softMoment_entry {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {B : KernelRS 2 2} {u v : Sector 2}
    (hi : Canonical.RadialForms.readable p B u v) :
    Canonical.RadialForms.entry p B u v =
      ∫ z, ∫ θ, ∑ i, ∑ j,
        conj (softMomentDensity ϑ z * v (softMomentPair ϑ z) j) *
          B (boostedRestPair (momentumAt ϑ z.1.1 z.2) θ) (softMomentPair ϑ z) i j *
          (softMomentDensity ϑ z * u (boostedRestPair (momentumAt ϑ z.1.1 z.2) θ) i)
        ∂phaseTwo ∂(((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)) := by
  let F := contraction B u v
  let G (q : Shell 2) := ∫ θ, F (boostedRestPair (total q) θ, q) ∂phaseTwo
  let ν := occupationLogMassProduct 0
  let μ := ((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)
  let T := occupationLogMassShell ϑ (n := 0)
  let ρ := occupationLogMassWeight ϑ (n := 0)
  let H (z : OccupationLogMassSpace 0) := (ρ z).toReal • G (T z)
  have hiF : Integrable F (p.measure 2 2) := hi
  have hMapInt : Integrable F (Measure.map softPairChart ((occupationPacketMeasure 0).prod phaseTwo)) := by
    rw [← softMomentEntry_pairMeasure p]
    exact hiF
  have hProd : Integrable (F ∘ softPairChart) ((occupationPacketMeasure 0).prod phaseTwo) :=
    hMapInt.comp_measurable measurable_softPairChart
  have hG : Integrable G (occupationPacketMeasure 0) := hProd.integral_prod_left
  have hOnShell : Measurable (fun q : Shell 2 => ENNReal.ofReal (onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  have hOnShell₀ : ∀ q : Shell 2, 0 ≤ onShell q := by
    intro q
    unfold onShell legMeasure
    positivity
  have hOuter : (∫ q in pairTimelike, (onShell q : ℂ) * G q) =
      ∫ q, G q ∂occupationPacketMeasure 0 := by
    rw [softMomentEntry_timelike, occupationPacketMeasure,
      integral_withDensity_eq_integral_toReal_smul hOnShell (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hOnShell₀ _), Complex.real_smul]
  have hT : MeasurePreserving T (ν.withDensity ρ) (occupationPacketMeasure 0) :=
    measurePreserving_occupationLogMassShell ϑ 0
  have hρ : Measurable ρ := measurable_occupationLogMassWeight ϑ 0
  have hρFinite : ∀ᵐ z ∂ν, ρ z < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hH : AEStronglyMeasurable H ν :=
    hρ.ennreal_toReal.aestronglyMeasurable.smul
      (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_occupationLogMassShell ϑ 0))
  have hFrame : MeasurePreserving softMomentEntryFrame μ ν := softMomentEntryFrame_preserving
  calc
    _ = ∫ q in pairTimelike, (onShell q : ℂ) * G q := softPair_integral p hiF
    _ = ∫ q, G q ∂occupationPacketMeasure 0 := hOuter
    _ = ∫ z, G (T z) ∂ν.withDensity ρ := by
      rw [← hT.map_eq]
      exact integral_map hT.measurable.aemeasurable
        (hT.map_eq.symm ▸ hG.aestronglyMeasurable)
    _ = ∫ z, H z ∂ν :=
      integral_withDensity_eq_integral_toReal_smul hρ hρFinite (G ∘ T)
    _ = ∫ z, H (softMomentEntryFrame z) ∂μ := by
      rw [← hFrame.map_eq]
      exact integral_map hFrame.measurable.aemeasurable (hFrame.map_eq.symm ▸ hH)
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      have hTotal : total (softMomentPair ϑ z) = momentumAt ϑ z.1.1 z.2 :=
        total_boostedRestPair _ (momentumAt_future ϑ _ _) _
      have hWeight : ((ρ (softMomentEntryFrame z)).toReal : ℂ) = softMomentDensity ϑ z ^ 2 := by
        simp only [ρ, occupationLogMassWeight, ENNReal.toReal_ofReal (sq_nonneg _),
          Complex.ofReal_pow, softMomentEntryFrame, softMomentDensity]
      change (ρ (softMomentEntryFrame z)).toReal • G (occupationLogMassShell ϑ (softMomentEntryFrame z)) = _
      rw [softMomentEntryFrame_shell, Complex.real_smul, hWeight]
      unfold G
      rw [hTotal, ← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro θ
      unfold F contraction
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [softMomentDensity, map_mul, Complex.conj_ofReal]
      ring

end QG.Scalar.Scattering
