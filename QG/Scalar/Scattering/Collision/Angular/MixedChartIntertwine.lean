import QG.Scalar.Scattering.Collision.Angular.MixedChartAction
import QG.Scalar.Scattering.Collision.Angular.MixedChartCompression
import QG.Scalar.Scattering.Collision.Angular.MixedChartInner

/-! The auxiliary lift and the physical angular action intertwine on bounded sections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

local instance mixedChartIntertwinePhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Bounded screened sections of finite chart support give physical packets. -/
theorem mixedChartLabel_ordered_of_bounded (c : Constants)
    {S : Set Four} (hS : MeasurableSet S)
    (hμ : mixedChartMeasure (Prod.fst ⁻¹' S) < ⊤) {f : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hzero : ∀ P ∉ S, f P = 0) {B : ℝ}
    (hb : ∀ P a i, ‖f P a i‖ ≤ B)
    (hs : ∀ P ∈ futureCone, ∀ a, Screen (boostedRestPair P a 1) (Sum.elim (f P a) 0)) :
    Ordered (cartesian c (mixedChartLabel f)) := by
  apply mixedChartLabel_ordered c hf _ hs
  let T : Set (Four × Angle) := Prod.fst ⁻¹' S
  let C : ℝ≥0∞ := ENNReal.ofReal (9 * B ^ 2)
  calc
    _ ≤ ∫⁻ z, T.indicator (fun _ => C) z ∂mixedChartMeasure := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ T
      · rw [Set.indicator_of_mem hz]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ∑ _i : Hel, B ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hb z.1 z.2 j) _
          _ = _ := by simp [Hel, Axis, Fintype.card_prod]
      · simp [Set.indicator_of_notMem hz, hzero z.1 hz]
    _ < ⊤ := by
      rw [lintegral_indicator (measurable_fst hS), lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ

theorem angularPair_eq_action_integral_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {f v : Four → Angular} (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {B : ℝ}
    (hb : ∀ a i, ‖f P a i‖ ≤ B) :
    angularPair (boostedOrderedSG c A full P) (f P) (v P) =
      ∫ b, ∑ j, conj (v P b j) * mixedChartAction_of_prescription c A full f P b j ∂phaseTwo := by
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t := div_pos (mul_pos c.gravity
    (pow_pos (invariantMass_pos_of_future P hP) _)) c.quantum
  obtain ⟨C, hC, hker⟩ := boostedOrderedSG_prescription_bound_away_zero c A full t ht
  unfold angularPair
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  let F (j : Hel) (a : Angle) := ∑ i, boostedOrderedSG c A full P b a j i * f P a i
  have hi (j : Hel) : Integrable (F j) phaseTwo := by
    apply integrable_finsetSum
    intro i _
    have hm := (measurable_boostedOrderedSG c A full j i).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable (fun a : Angle => (P, (b, a))))
    exact Integrable.of_bound (hm.mul ((hf i).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable (C * B)
      (Eventually.of_forall fun a => by
        rw [norm_mul]
        exact mul_le_mul (hker P hP le_rfl b a j i) (hb a i) (norm_nonneg _) hC)
  change (∫ a, ∑ j, ∑ i, conj (v P b j) *
    boostedOrderedSG c A full P b a j i * f P a i ∂phaseTwo) =
    ∑ j, conj (v P b j) * ∫ a, F j a ∂phaseTwo
  have he (a : Angle) : (∑ j, ∑ i, conj (v P b j) *
      boostedOrderedSG c A full P b a j i * f P a i) =
      ∑ j, conj (v P b j) * F j a := by
    simp only [F, Finset.mul_sum, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
  simp_rw [integral_const_mul]

/-- Action on a mixed packet is the physical injection of the fibrewise
angular integral. The bounded section and its image are tested through
the exact common-total measure and its two-particle normalization. -/
theorem pairCompression_mixedChartAction (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) {D : ℝ} {f : Four → Angular}
    (hm : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {B : ℝ} (hb : ∀ P a i, ‖f P a i‖ ≤ B)
    (hD : ∀ P, D < P.1 → f P = 0)
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hT : Ordered (cartesian c (mixedChartLabel (mixedChartAction c A f)))) :
    pairCompression p A hA D 3 (p.inject 2 (mixedChartLabel f)) =
      p.inject 2 (mixedChartLabel (mixedChartAction c A f)) := by
  let U := p.inject 2 (mixedChartLabel f)
  let T := mixedChartAction c A f
  let Y := pairCompression p A hA D 3 U
  let Z := p.inject 2 (mixedChartLabel T)
  have hcut : ∀ P, D < P.1 → T P = 0 := by
    intro P hP
    funext b j
    exact mixedChartAction_eq_zero c A (fun a i => congrFun (congrFun (hD P hP) a) i) b j
  obtain ⟨huP, huD⟩ := mixedChartLabel_inject_support p hf hD
  have hy : mixedPairProjection x Y = Y := pairCompression_mixed_fixed p A g hA huD huP
  have hz : mixedPairProjection x Z = Z := (mixedChartLabel_inject_support p hT hcut).1
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro w
  obtain ⟨N, E, hE, hN⟩ := w.property
  let v := mixedPairProjection x w
  have hvE : boundedEnergy x E v := mixedPairProjection_energy x hE
  obtain ⟨k, hkm, hk, he⟩ := exists_mixedChartLabel_inject p (mixedPairProjection_idempotent x w)
  have hmT := measurable_mixedChartAction c A hm
  have hV : ⟪v, Y⟫_ℂ = ⟪v, Z⟫_ℂ := by
    have hEq : p.inject 2 (mixedChartLabel k) = v := he
    rw [← hEq]
    have hvE' := hEq.symm ▸ hvE
    have hi := integrable_mixedChart_inner c hkm hmT hk hT
    change ⟪p.inject 2 (mixedChartLabel k), pairCompression p A hA D 3
      (p.inject 2 (mixedChartLabel f))⟫_ℂ = ⟪p.inject 2 (mixedChartLabel k),
        p.inject 2 (mixedChartLabel (mixedChartAction c A f))⟫_ℂ
    rw [pairCompression_mixedChart_inner p A g hA hf hk hD hvE',
      inject_mixedChartLabel_inner p hkm hmT hk hT, mixedChartMeasure, integral_smul_measure]
    have hπ : 0 < (((2 * Real.pi)^4)⁻¹ : ℝ) := by positivity
    have hi' := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hπ).ne'
      ENNReal.ofReal_ne_top).mp hi
    rw [ENNReal.toReal_ofReal hπ.le, integral_prod _ hi']
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
    exact angularPair_eq_action_integral_of_prescription c A false hm hP (hb P)
  change ⟪(w : x.H.E), Y⟫_ℂ = ⟪(w : x.H.E), Z⟫_ℂ
  calc
    ⟪(w : x.H.E), Y⟫_ℂ = ⟪v, Y⟫_ℂ := by
      simpa only [v, hy] using (mixedPairProjection_inner x w Y).symm
    _ = ⟪v, Z⟫_ℂ := hV
    _ = ⟪(w : x.H.E), Z⟫_ℂ := by
      simpa only [v, hz] using mixedPairProjection_inner x w Z

end QG.Scalar.Scattering
