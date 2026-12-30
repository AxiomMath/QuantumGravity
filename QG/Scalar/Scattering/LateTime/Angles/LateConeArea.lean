import QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMeasure
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkRelabel
import QG.Scalar.Scattering.Collision.Angular.MixedChartPackets
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! The area of the two singular angular caps on the physical unit-rest shapes. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel AnnularFrame

open private direction_opposite_first from QG.Scalar.Scattering.PhaseSpace.Rest
open private tripleLastLegDomain_iff from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMeasure
open private occupationLegMeasure_unitEnergyLegs_lt_top
  from QG.Scalar.Scattering.Radial.OccupationRestMeasure

def lateConeBad (η : ℝ) (a : Fin 3) : Set (Shell 2 × Shell 3) :=
  {z | let k := z.2 a
       let l := unitDirection k
       let n := unitDirection (z.1 0)
       let v := unitDirection (rest (((1 : ℝ), 0) - nullVec k) (nullVec (z.2 (a + 1)))).2
       1 - ⟪n, l⟫_ℝ ^ 2 < 2 * η ∨ 1 - ⟪v, l⟫_ℝ ^ 2 < 2 * η}

theorem measurableSet_lateConeBad (η : ℝ) (a : Fin 3) : MeasurableSet (lateConeBad η a) := by
  unfold lateConeBad
  dsimp only
  have hn : Measurable (fun z : Shell 2 × Shell 3 =>
      1 - ⟪unitDirection (z.1 0), unitDirection (z.2 a)⟫_ℝ ^ 2) := by
    unfold unitDirection
    fun_prop
  have hv : Measurable (fun z : Shell 2 × Shell 3 =>
      1 - ⟪unitDirection (rest (((1 : ℝ), 0) - nullVec (z.2 a))
        (nullVec (z.2 (a + 1)))).2, unitDirection (z.2 a)⟫_ℝ ^ 2) := by
    unfold unitDirection rest boostTo invariantMass minkowski nullVec
    fun_prop
  exact (measurableSet_lt hn measurable_const).union (measurableSet_lt hv measurable_const)

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private def lateConeCap (η : ℝ) (k : Space3) : Set Angle :=
  {u | 1 - ⟪u.val, unitDirection k⟫_ℝ ^ 2 < 2 * η}

private theorem lateConeCap_le {η : ℝ} (hη : 0 < η) (k : Space3) :
    phaseTwo (lateConeCap η k) ≤ ENNReal.ofReal (144 * η) * phaseTwo univ := by
  by_cases hk : k = 0
  · subst k
    by_cases h : (1 : ℝ) < 2 * η
    · calc
        _ ≤ phaseTwo univ := measure_mono (subset_univ _)
        _ = 1 * phaseTwo univ := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    · have he : lateConeCap η 0 = ∅ := by
        ext u
        simp [lateConeCap, unitDirection, h]
      simp [he]
  let w : Angle := ⟨unitDirection k, mem_sphere_zero_iff_norm.mpr (by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)])⟩
  let S : Set Angle := {u | let r := (1 - ⟪w.val, u.val⟫_ℝ) / 2; r * (1 - r) ≤ η / 2}
  have hS : lateConeCap η k ⊆ S := by
    intro u hu
    change 1 - ⟪u.val, unitDirection k⟫_ℝ ^ 2 < 2 * η at hu
    change ((1 - ⟪w.val, u.val⟫_ℝ) / 2) * (1 - (1 - ⟪w.val, u.val⟫_ℝ) / 2) ≤ η / 2
    rw [real_inner_comm]
    change ((1 - ⟪u.val, unitDirection k⟫_ℝ) / 2) *
      (1 - (1 - ⟪u.val, unitDirection k⟫_ℝ) / 2) ≤ η / 2
    nlinarith only [hu]
  have h := ENNReal.ofReal_le_ofReal (phaseTwo_pair_caps_le w (half_pos hη))
  change ENNReal.ofReal (phaseTwo.real S) ≤ ENNReal.ofReal (288 * (η / 2) * phaseTwo.real univ) at h
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    show 288 * (η / 2) = 144 * η by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 144 * η),
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact (measure_mono hS).trans h

private theorem lateConeBad_perm (η : ℝ) (a : Fin 3) :
    ((occupationRestMeasure 0).prod (occupationRestMeasure 1)) (lateConeBad η a) =
      ((occupationRestMeasure 0).prod (occupationRestMeasure 1)) (lateConeBad η 2) := by
  let σ := markedOutputPermutation a
  let T := fun q : Shell 3 => q ∘ σ
  have hm : Measurable T := (Boson.shell_perm_preserving σ).measurable
  have hT : MeasurePreserving T (occupationRestMeasure 1) (occupationRestMeasure 1) := by
    refine ⟨hm, ?_⟩
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF hm]
    exact lintegral_occupationRestMeasure_comp_perm σ hF
  let _ : IsFiniteMeasure (occupationRestMeasure 1) := finite_occupationRestMeasure 1
  have hMap : MeasurePreserving (Prod.map id T)
      ((occupationRestMeasure 0).prod (occupationRestMeasure 1))
      ((occupationRestMeasure 0).prod (occupationRestMeasure 1)) :=
    (MeasurePreserving.id (occupationRestMeasure 0)).prod hT
  have he : lateConeBad η a = Prod.map id T ⁻¹' lateConeBad η 2 := by
    ext z
    change z ∈ lateConeBad η a ↔ (z.1, T z.2) ∈ lateConeBad η 2
    simp only [lateConeBad, mem_ofPred_eq, T, σ, Function.comp_apply,
      markedOutputPermutation_two, markedOutputPermutation_zero,
      show (2 : Fin 3) + 1 = 0 by decide]
  rw [he, ← Measure.map_apply hMap.measurable (measurableSet_lateConeBad η 2), hMap.map_eq]

private abbrev lateConeLegMeasure : Measure Space3 :=
  occupationLegMeasure.restrict tripleLastLegDomain

private def lateConeCoordinates (z : Space3 × (Angle × Angle)) : Shell 2 × Shell 3 :=
  (boostedRestPair (1, 0) z.2.1, triplePairCoordinates (z.1, z.2.2))

private theorem lateConeCoordinates_preserving :
    MeasurePreserving lateConeCoordinates (lateConeLegMeasure.prod (phaseTwo.prod phaseTwo))
      ((occupationRestMeasure 0).prod (occupationRestMeasure 1)) := by
  have hPair : MeasurePreserving (boostedRestPair (1, 0)) phaseTwo (occupationRestMeasure 0) := by
    refine ⟨measurable_boostedRestPair.of_uncurry_left, ?_⟩
    have h : ((1 : ℝ), (0 : Space3)) ∈ futureCone := by
      change ‖(0 : Space3)‖ < 1
      simp
    simp only [occupationRestMeasure, occupationFibreMeasure, h, ite_true]
  have hProd : MeasurePreserving (Prod.map (boostedRestPair (1, 0)) triplePairCoordinates)
      (phaseTwo.prod (lateConeLegMeasure.prod phaseTwo))
      ((occupationRestMeasure 0).prod (occupationRestMeasure 1)) :=
    hPair.prod measurePreserving_triplePairCoordinates
  let reorder (z : Space3 × (Angle × Angle)) : Angle × (Space3 × Angle) :=
    (z.2.1, z.1, z.2.2)
  have hReorder : MeasurePreserving reorder (lateConeLegMeasure.prod (phaseTwo.prod phaseTwo))
      (phaseTwo.prod (lateConeLegMeasure.prod phaseTwo)) := by
    have hAssoc := (measurePreserving_prodAssoc lateConeLegMeasure phaseTwo phaseTwo).symm
      MeasurableEquiv.prodAssoc
    have hSwap := (Measure.measurePreserving_swap (μ := lateConeLegMeasure) (ν := phaseTwo)).prod
      (MeasurePreserving.id phaseTwo)
    have h := (measurePreserving_prodAssoc phaseTwo lateConeLegMeasure phaseTwo).comp
      (hSwap.comp hAssoc)
    exact h
  change MeasurePreserving (Prod.map (boostedRestPair (1, 0)) triplePairCoordinates ∘ reorder) _ _
  exact hProd.comp hReorder

private theorem lateConePair_direction (u : Angle) :
    unitDirection (boostedRestPair (1, 0) u 0) = u.val := by
  rw [boostedRestPair_at_rest zero_lt_one]
  exact direction_opposite_first 1 zero_lt_one u

private theorem lateConeTriple_last (k : Space3) (u : Angle) :
    triplePairCoordinates (k, u) 2 = k := by
  change (Fin.snoc (boostedRestPair ((1, 0) - nullVec k) u) k : Shell 3) (Fin.last 2) = k
  rw [Fin.snoc_last]

private theorem lateConeTriple_direction {k : Space3} (hk : k ∈ tripleLastLegDomain) (u : Angle) :
    unitDirection (rest (((1 : ℝ), 0) - nullVec k) (nullVec (triplePairCoordinates (k, u) 0))).2 =
      u.val := by
  let P : Four := (1, 0) - nullVec k
  have hP := (tripleLastLegDomain_iff k).mpr hk
  change unitDirection (rest P (nullVec (boostedRestPair P u 0))).2 = u.val
  have he : nullVec (boostedRestPair P u 0) =
      boostTo P (nullVec (opposite (invariantMass P) u.val 0)) :=
    Prod.ext (boostTo_null_energy P hP (opposite (invariantMass P) u.val 0)).symm rfl
  rw [he, rest_boostTo P hP]
  exact direction_opposite_first _ (invariantMass_pos_of_future P hP) u

/-- The two caps have uniformly linear area on the product of the physical
unit-rest pair and triple measures, in every soft slot. -/
theorem late_cone_area : ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1, ∀ a,
    ((occupationRestMeasure 0).prod (occupationRestMeasure 1)) (lateConeBad η a) ≤
      ENNReal.ofReal (C * η) := by
  let T := phaseTwo univ
  let B := phaseTwo.real univ
  let K := lateConeLegMeasure.real univ
  have hK : lateConeLegMeasure univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact ((measure_mono (show tripleLastLegDomain ⊆ {k : Space3 | ‖k‖ ≤ 1} by
      intro k hk
      exact (show ‖k‖ < 1 / 2 from hk).le.trans (by norm_num))).trans_lt
      occupationLegMeasure_unitEnergyLegs_lt_top).ne
  have hTrep : ENNReal.ofReal B = T := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hKrep : ENNReal.ofReal K = lateConeLegMeasure univ := ENNReal.ofReal_toReal hK
  refine ⟨288 * B ^ 2 * K, by positivity, ?_⟩
  intro η hη a
  have hη₀ : 0 ≤ η := hη.1.le
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  rw [lateConeBad_perm η a]
  let S := lateConeCoordinates ⁻¹' lateConeBad η 2
  have hS : MeasurableSet S :=
    lateConeCoordinates_preserving.measurable (measurableSet_lateConeBad η 2)
  rw [← lateConeCoordinates_preserving.map_eq, Measure.map_apply
    lateConeCoordinates_preserving.measurable (measurableSet_lateConeBad η 2),
    Measure.prod_apply hS]
  let D := ENNReal.ofReal (144 * η)
  calc
    _ ≤ ∫⁻ _ : Space3, (D + D) * T ^ 2 ∂lateConeLegMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem isOpen_tripleLastLegDomain.measurableSet] with k hk
      have he : Prod.mk k ⁻¹' S =
          lateConeCap η k ×ˢ (univ : Set Angle) ∪ (univ : Set Angle) ×ˢ lateConeCap η k := by
        ext u
        change _ ↔ _ ∨ _
        simp only [S, mem_preimage, lateConeBad, mem_ofPred_eq, lateConeCoordinates,
          show (2 : Fin 3) + 1 = 0 by decide, lateConePair_direction, lateConeTriple_last,
          lateConeTriple_direction hk, mem_prod, lateConeCap, mem_univ, and_true, true_and]
      change (phaseTwo.prod phaseTwo) (Prod.mk k ⁻¹' S) ≤ (D + D) * T ^ 2
      rw [he]
      calc
        _ ≤ phaseTwo (lateConeCap η k) * T + T * phaseTwo (lateConeCap η k) := by
          refine (measure_union_le _ _).trans_eq ?_
          rw [Measure.prod_prod, Measure.prod_prod]
        _ ≤ (D * T) * T + T * (D * T) := by
          gcongr <;> exact lateConeCap_le hη.1 k
        _ = (D + D) * T ^ 2 := by ring
    _ = (D + D) * T ^ 2 * lateConeLegMeasure univ := lintegral_const _
    _ = _ := by
      have hD : D + D = ENNReal.ofReal (288 * η) := by
        dsimp only [D]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      rw [hD, ← hTrep, ← hKrep, ← ENNReal.ofReal_pow hB,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 288 * η),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 288 * η * B ^ 2)]
      congr 1
      ring

end QG.Scalar.Scattering
