import QG.Scalar.Scattering.Collision.Mixed.MixedPacketExit
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketPower

/-! The signed endpoint formula for an incident or detected packet.
All iterates stay in the original narrow energy and invariant-mass cuts.
Pass the absolute power series to the rest sections only after this step. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel AnnularFrame Canonical.LogMass Canonical.CellFrame BoundedFibreKernel

open private narrowBand narrowSection narrowBand_bounds narrowBand_zero measurable_narrowSection
  bounded_narrowSection from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
    {x : Realized c} {p : Packets x} (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    {m δ : ℝ} {u : Angular}

private theorem diagonal_powers (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4) (hu : AngularTest u)
    (n : ℕ) :
    let f := (mixedChartAction_of_prescription c (adjusted A D.adjustment) true)^[n]
      (narrowSection m δ u)
    (h.mixedBandDiagonal (m+δ) ^ n) (p.inject 2 (mixedTest m δ u)) =
      p.inject 2 (mixedChartLabel f) ∧ Ordered (cartesian c (mixedChartLabel f)) ∧
    (∀ P, m + δ < P.1 → f P = 0) ∧
    ∀ P ∈ futureCone, P ∉ massEvent (c := c) (m/2/c.mass) → f P = 0 := by
  intro f
  let e := c.G * (m ^ 2 / 4) / c.hbar
  have he : 0 < e := div_pos (mul_pos c.gravity (div_pos (pow_pos hm 2) (by norm_num))) c.quantum
  have hFu : mixedChartLabel (narrowSection m δ u) = mixedTest m δ u :=
    mixedChartLabel_mixedTest (by linarith) u
  have hOrdered : Ordered (cartesian c (mixedChartLabel (narrowSection m δ u))) := by
    rw [hFu]
    exact mixedTest_ordered c hm hδ hδm hu
  have hMass : ∀ P ∈ narrowBand m δ, e ≤ c.G * invariantMass P ^ 2 / c.hbar := by
    intro P hP
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (narrowBand_bounds hm hδm hP).2.2 c.gravity.le) c.quantum.le
  obtain ⟨_,hU,hb⟩ := bounded_narrowSection hm hδm hu.1
  have hzero : ∀ P ∉ narrowBand m δ, narrowSection m δ u P = 0 := by
    intro P hP
    funext a j
    simp [narrowSection, narrowBand_zero hP]
  obtain ⟨hn,hfn⟩ := boundedCompression_pow_mixedChart p (adjusted A D.adjustment) true
    (h.mixedBandDiagonal (m+δ)) (D := m+δ)
    (fun h₁ h₂ h₃ h₄ h₅ => h.mixedBandDiagonal_chartAction h₁ h₂ h₃ h₄ h₅)
    (S := narrowBand m δ) (isCompact_closedBall _ _) (fun _ hP => (narrowBand_bounds hm hδm hP).1)
    (fun _ hP => (narrowBand_bounds hm hδm hP).2.1) he hMass
    (measurable_narrowSection hm hδm hu.1) hU hb hzero hOrdered n
  rw [hFu] at hn
  have hz (P : Four) (hP : P ∉ narrowBand m δ) : f P = 0 := by
    unfold f
    clear hn hfn
    induction n with
    | zero => exact hzero P hP
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      funext b j
      exact mixedChartAction_eq_zero_of_prescription _ _ _ (fun a i => by rw [ih]; rfl) b j
  refine ⟨hn,hfn,fun P hP => hz P (fun hmem =>
    hP.not_ge (narrowBand_bounds hm hδm hmem).2.1),?_⟩
  intro P hP hp
  apply hz
  intro hmem
  apply hp
  apply div_le_div_of_nonneg_right _ (planck_pos c).le
  exact le_of_sq_le_sq (by nlinarith only [(narrowBand_bounds hm hδm hmem).2.2])
    (invariantMass_pos_of_future P hP).le

private theorem exit_power (ϑ : Cutoff) (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    (hu : AngularTest u) (n : ℕ) :
    let floor := m/2/c.mass
    let hFloor : 0 < floor := div_pos (by positivity) (planck_pos c)
    let B := h.mixedBandDiagonal (m+δ)
    let y := h.mixedBandCrossing (m+δ) ((B^n) (p.inject 2 (mixedTest m δ u)))
    let J := (massCutRestSections x ϑ hFloor).toContinuousLinearMap.comp (massCutInput x floor)
    boundedEnergy x (m+δ) y ∧ massCut x floor y = y ∧
      ∀ᵐ t ∂velocityMassBaseMeasure,
        let P : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
        let K := trialMixedRestFibreKernel A c D.adjustment.β (D.adjustment.smooth 0).continuousOn P
        J y t = columnSynthesis angularPhase (fixedTotalPhysicalMixedColumnLp A c P)
          ((K.operator angularPhase ^ n)
            (((velocityMassScale ϑ 0 t.1 * restWeight m δ P : ℝ) : ℂ) • mixedChartSpinLp u hu.1 P)) := by
  intro floor hFloor B y J
  obtain ⟨hn,hf,he,hmass⟩ := D.diagonal_powers h hm hδ hδm hu n
  let K (P : futureCone) :=
    trialMixedRestFibreKernel A c D.adjustment.β (D.adjustment.smooth 0).continuousOn P
  let g (P : futureCone) := (restWeight m δ P : ℂ) • mixedChartSpinLp u hu.1 P
  have hg (P : futureCone) : ⇑(g P) =ᵐ[angularPhase] fun a => narrowSection m δ u P a.1 a.2 := by
    filter_upwards [Lp.coeFn_smul (restWeight m δ P : ℂ) (mixedChartSpinLp u hu.1 P),
      mixedChartSpinLp_ae u hu.1 P] with a h₁ h₂
    change ((restWeight m δ P : ℂ) • mixedChartSpinLp u hu.1 P) a = _
    rw [h₁,Pi.smul_apply,h₂]
    rfl
  have hy := D.ae_exit h ϑ hFloor hf he hmass
    (fun P => ((K P).operator angularPhase ^ n) (g P))
    (fun P => mixedChartAction_ae_power c A D.adjustment P _ _ (hg P) n)
  unfold y B
  rw [hn]
  refine ⟨hy.1,hy.2.1,?_⟩
  filter_upwards [hy.2.2] with t ht
  dsimp only
  rw [Complex.ofReal_mul,← smul_smul,map_smul]
  exact ht

set_option maxHeartbeats 1200000 in
/-- The original number-changing column evaluated after either signed
diagonal evolution is precisely the dressed physical column, on the same
positive-mass space used to disintegrate the middle evolution. -/
theorem ae_endpoint (ϑ : Cutoff) (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    (hu : AngularTest u) (s : ℝ) :
    let floor := m/2/c.mass
    let hFloor : 0 < floor := div_pos (by positivity) (planck_pos c)
    let B := h.mixedBandDiagonal (m+δ)
    let y := h.mixedBandCrossing (m+δ)
      (exp (s • (Complex.I • B)) (p.inject 2 (mixedTest m δ u)))
    let J := (massCutRestSections x ϑ hFloor).toContinuousLinearMap.comp (massCutInput x floor)
    boundedEnergy x (m+δ) y ∧ massCut x floor y = y ∧
      ∀ᵐ t ∂velocityMassBaseMeasure,
        let P : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
        J y t = ((velocityMassScale ϑ 0 t.1 * restWeight m δ P : ℝ) : ℂ) •
          columnPair angularPhase
            (fixedTotalDressedPhysicalMixedColumn A c D.adjustment.β
              (D.adjustment.smooth 0).continuousOn P s)
            (mixedChartSpinLp u hu.1 P) := by
  intro floor hFloor B y J
  let V := h.mixedBandCrossing (m+δ)
  let v := p.inject 2 (mixedTest m δ u)
  have hp := D.exit_power h ϑ hm hδ hδm hu
  refine ⟨packet_exp_fixed B (x.F.energy.P (Iic (m+δ))) V v s (fun n => (hp n).1),
    packet_exp_fixed B (massCut x floor) V v s (fun n => (hp n).2.1),?_⟩
  let P (t : VelocityMassBase) : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
  let K (t) := trialMixedRestFibreKernel A c D.adjustment.β (D.adjustment.smooth 0).continuousOn (P t)
  let R (t) := columnSynthesis angularPhase (fixedTotalPhysicalMixedColumnLp A c (P t))
  let w (t) := ((velocityMassScale ϑ 0 t.1 * restWeight m δ (P t) : ℝ) : ℂ)
  let g (t) := mixedChartSpinLp u hu.1 (P t)
  have he := ae_packet_exp B (J.comp V) v (fun t => (K t).operator angularPhase)
    R (fun t => w t • g t) (fun n => (hp n).2.2) s
  filter_upwards [he] with t ht
  change J y t = R t (exp (s • (Complex.I • (K t).operator angularPhase)) (w t • g t)) at ht
  dsimp only
  rw [ht,map_smul,map_smul]
  exact congrArg (w t • ·) (columnPair_exp_columnOperator angularPhase (K t) s
    (fixedTotalPhysicalMixedColumnLp A c (P t)) (g t)).symm

end SmoothMixedCollision
end QG.Scalar.Scattering
