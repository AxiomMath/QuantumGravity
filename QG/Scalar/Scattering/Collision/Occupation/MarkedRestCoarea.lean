import QG.Scalar.Scattering.Collision.Occupation.MarkedRestKernel
import QG.Scalar.Scattering.Collision.Generators.OrdinaryConservation
import QG.Scalar.Scattering.PhaseSpace.PairTripleConservation
import QG.Scalar.Scattering.Clustering.NoSpectators

/-! The conserving 2→3 pairing in the ordered pair and rest-shape charts. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem unitRest_future : ((1 : ℝ), (0 : Space3)) ∈ futureCone := by
  change ‖(0 : Space3)‖ < 1
  simp

private def unitRestPairShape (n : Angle) : RestShapes 0 :=
  ⟨boostedRestPair (1, 0) n, total_boostedRestPair _ unitRest_future n⟩

private theorem measurable_unitRestPairShape : Measurable unitRestPairShape := by
  have h : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
  have h' : Measurable (boostedRestPair (1, 0)) := h.of_uncurry_left
  exact h'.subtype_mk (h := fun n => total_boostedRestPair _ unitRest_future n)

private theorem unitRestPairShape_preserving :
    MeasurePreserving unitRestPairShape phaseTwo (restShapeVolume 0) := by
  refine ⟨measurable_unitRestPairShape, ?_⟩
  have he : MeasurableEmbedding (Subtype.val : RestShapes 0 → Shell 2) := by
    apply MeasurableEmbedding.subtype_coe
    exact measurableSet_singleton (1, 0) |>.preimage (by unfold total nullVec; fun_prop)
  apply he.map_injective
  rw [map_restShapeVolume, Measure.map_map he.measurable measurable_unitRestPairShape]
  change Measure.map (boostedRestPair (1, 0)) phaseTwo = occupationRestMeasure 0
  simp only [occupationRestMeasure, occupationFibreMeasure, unitRest_future, ite_true]

private theorem restShellAt_unitRestPairShape (P : Four) (n : Angle) :
    restShellAt (P, unitRestPairShape n) = boostedRestPair P n := by
  let m := invariantMass P
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  funext j
  change (boostTo P (m • nullVec (boostedRestPair (1, 0) n j))).2 =
    (boostTo P (nullVec (opposite m n.val j))).2
  rw [boostedRestPair_at_rest (by norm_num : (0 : ℝ) < 1)]
  have hscale : opposite m n.val j = m • opposite 1 n.val j := by
    fin_cases j <;> simp [opposite, smul_smul] <;> ring_nf
  rw [hscale, show nullVec (m • opposite 1 n.val j) = m • nullVec (opposite 1 n.val j) from
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm]) rfl]

/-- The common-total marked row, with the incoming direction and the
outgoing unit-rest shape. -/
def markedRestPairTripleMap (z : Four × (Angle × RestShapes 1)) : Shell 2 × Shell 3 :=
  (boostedRestPair z.1 z.2.1, restShellAt (z.1, z.2.2))

theorem measurable_markedRestPairTripleMap : Measurable markedRestPairTripleMap :=
  (measurable_boostedRestPair.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_restShellAt 1).comp (measurable_fst.prodMk measurable_snd.snd))

/-- The conserving 2→3 row has the common Fourier factor and the outgoing
mass-squared factor in the rest total measure. -/
theorem conservingMeasure_eq_markedRestPairTripleMap :
    conservingMeasure 2 3 = conservingNormalization •
      Measure.map markedRestPairTripleMap ((restTotalMeasure 1).prod (phaseTwo.prod (restShapeVolume 1))) := by
  have hE := (MeasurePreserving.id (restTotalMeasure 1)).prod
    (unitRestPairShape_preserving.prod (MeasurePreserving.id (restShapeVolume 1)))
  rw [show conservingMeasure 2 3 = ordinaryDiagonalMeasure 0 1 from
    conservation_unique (conservingMeasure_spec 2 3) (ordinaryDiagonalMeasure_spec 0 1)]
  change conservingNormalization • Measure.map (ordinaryDiagonalMap (a := 0) (b := 1))
    (((volume.restrict futureCone).withDensity (fun P => restFibreWeight 0 P * restFibreWeight 1 P)).prod
      ((restShapeVolume 0).prod (restShapeVolume 1))) = _
  have hw : (fun P => restFibreWeight 0 P * restFibreWeight 1 P) = restFibreWeight 1 := by
    funext P
    simp [restFibreWeight]
  rw [hw]
  change conservingNormalization • Measure.map (ordinaryDiagonalMap (a := 0) (b := 1))
    ((restTotalMeasure 1).prod ((restShapeVolume 0).prod (restShapeVolume 1))) = _
  rw [← hE.map_eq, Measure.map_map measurable_ordinaryDiagonalMap hE.measurable]
  congr 2
  funext z
  change (restShellAt (z.1, unitRestPairShape z.2.1), restShellAt (z.1, z.2.2)) =
    markedRestPairTripleMap z
  simp only [markedRestPairTripleMap, restShellAt_unitRestPairShape]

theorem packets_measure_eq_markedRestPairTripleMap {c : Constants} {x : Realized c}
    (p : Packets x) :
    p.measure 2 3 = conservingNormalization •
      Measure.map markedRestPairTripleMap ((restTotalMeasure 1).prod (phaseTwo.prod (restShapeVolume 1))) := by
  rw [show p.measure 2 3 = conservingMeasure 2 3 from
    conservation_unique (p.coarea 2 3 (by decide) (by decide)) (conservingMeasure_spec 2 3),
    conservingMeasure_eq_markedRestPairTripleMap]

/-- The conserving pairing of an integrable test is the total integral of
its exact pair-to-triple rest-chart integral. -/
theorem integral_markedRestPairTripleMap {c : Constants} {x : Realized c}
    (p : Packets x) {f : Shell 2 × Shell 3 → ℂ} (hf : Integrable f (p.measure 2 3)) :
    (∫ z, f z ∂p.measure 2 3) = (((2 * Real.pi)^4)⁻¹ : ℝ) •
      ∫ P, ∫ u, ∫ v, f (boostedRestPair P u, restShellAt (P, v)) ∂restShapeVolume 1
        ∂phaseTwo ∂restTotalMeasure 1 := by
  let ν := (restTotalMeasure 1).prod (phaseTwo.prod (restShapeVolume 1))
  let k : ℝ := ((2 * Real.pi)^4)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hμ : p.measure 2 3 = ENNReal.ofReal k • Measure.map markedRestPairTripleMap ν :=
    packets_measure_eq_markedRestPairTripleMap p
  have hmap : Integrable f (Measure.map markedRestPairTripleMap ν) := by
    rw [hμ] at hf
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top).mp hf
  have hcomp : Integrable (f ∘ markedRestPairTripleMap) ν :=
    hmap.comp_measurable measurable_markedRestPairTripleMap
  rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal hk.le,
    integral_map measurable_markedRestPairTripleMap.aemeasurable hmap.aestronglyMeasurable]
  change k • (∫ z, (f ∘ markedRestPairTripleMap) z ∂ν) = _
  rw [integral_prod _ hcomp]
  congr 1
  apply integral_congr_ae
  filter_upwards [hcomp.prod_right_ae] with P hP
  exact integral_prod _ hP

/-- A zero-spectator block on ordered injected labels is exactly its
rest-chart contraction, with the physical coarea normalization. -/
theorem lifted_markedRest_zero_spectator {c : Constants} {x : Realized c}
    (p : Packets x) (M : BlockLaw) {u : Sector 2} {v : Sector 3}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hi : Integrable (contraction (M 2 3) (symmetrize u) (symmetrize v)) (p.measure 2 3)) :
    lifted p M 2 3 0 (p.inject 2 u) (p.inject 3 v) = (((2 * Real.pi)^4)⁻¹ : ℝ) •
      ∫ P, ∫ a, ∫ b,
        contraction (M 2 3) (symmetrize u) (symmetrize v)
          (boostedRestPair P a, restShellAt (P, b)) ∂restShapeVolume 1
        ∂phaseTwo ∂restTotalMeasure 1 := by
  rw [lifted_no_spectators p M (by decide) (by decide) hu hv, integral_markedRestPairTripleMap p hi]

end QG.Scalar.Scattering
