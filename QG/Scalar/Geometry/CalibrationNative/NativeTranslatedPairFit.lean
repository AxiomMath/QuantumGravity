import QG.Scalar.Fields.Energy.Traces.RegularCoherentFit
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial

/-! The same translated pair form moves the middle and both probe legs. -/

noncomputable section
set_option maxHeartbeats 1500000

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.NativeTranslatedPairFit

open ScalarModel BH Boson Recognition QG.Scalar.Fields
open private translatedPairFit translatedPairFit_entry translatedPairFit_comp
  translatedPairFit_selfAdjoint from QG.Scalar.Fields.Energy.Traces.RegularCoherentFit
open private countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

variable {H : Hilbert}
abbrev SpatialL2 (H : Hilbert) := Lp H.E 2 (volume : Measure Space3)

private theorem unitary_memLp (U : Space3 → Unitary H H)
    (hU : ∀ v, Continuous fun y => U y v) (f : SpatialL2 H) :
    MemLp (fun y => U y (f y)) 2 volume := by
  have hEval : Continuous (fun p : Space3 × H.E => U p.1 p.2) :=
    countUnitary_continuous_apply (fun v => (hU v).comp continuous_fst) continuous_snd
  have hm := hEval.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp f).aestronglyMeasurable)
  exact (Lp.memLp f).congr_norm hm (ae_of_all _ fun y => ((U y).norm_map (f y)).symm)

/-- Moving each surviving fibre by its own unitary preserves its spatial L² norm. -/
def transportSpatial (U : Space3 → Unitary H H) (hU : ∀ v, Continuous fun y => U y v) :
    SpatialL2 H →ₗᵢ[ℂ] SpatialL2 H where
  toFun f := (unitary_memLp U hU f).toLp (fun y => U y (f y))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(unitary_memLp U hU (f + g)).coeFn_toLp,
      (unitary_memLp U hU f).coeFn_toLp, (unitary_memLp U hU g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((unitary_memLp U hU f).toLp (fun y => U y (f y)))
        ((unitary_memLp U hU g).toLp (fun y => U y (g y)))] with y hfg hf hg ha hb
    rw [hfg, hb, ha, Pi.add_apply, Pi.add_apply, hf, hg, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(unitary_memLp U hU (c • f)).coeFn_toLp,
      (unitary_memLp U hU f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((unitary_memLp U hU f).toLp (fun y => U y (f y)))]
      with y hcf hf ha hb
    rw [hcf, RingHom.id_apply, hb, ha, Pi.smul_apply, Pi.smul_apply, hf, map_smul]
  norm_map' f := by
    change ‖(unitary_memLp U hU f).toLp (fun y => U y (f y))‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (unitary_memLp U hU f).aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable
      (ae_of_all _ fun y => (U y).norm_map (f y)))

theorem transportSpatial_ae (U : Space3 → Unitary H H) (hU : ∀ v, Continuous fun y => U y v)
    (f : SpatialL2 H) :
    transportSpatial U hU f =ᵐ[volume] fun y => U y (f y) :=
  (unitary_memLp U hU f).coeFn_toLp

variable {ι : Type*} [Fintype ι]

/-- The bounded translated fraction, with the two probe removals and no free-energy term. -/
def fractionPairOperator (M : Op H) (U : Space3 → Unitary H H)
    (hU : ∀ v, Continuous fun y => U y v) (A : RegularCutPairAnalysis H ι) : Op H :=
  ∑ i, ∑ k, translatedPairFit M ((transportSpatial U hU).toContinuousLinearMap.comp (A i k))

theorem fractionPairOperator_entry (M : Op H) (U : Space3 → Unitary H H)
    (hU : ∀ v, Continuous fun y => U y v) (A : RegularCutPairAnalysis H ι) (u v : H.E) :
    ⟪u, fractionPairOperator M U hU A v⟫_ℂ =
      ∑ i, ∑ k, ∫ y : Space3, ⟪U y (A i k u y), M (U y (A i k v y))⟫_ℂ := by
  simp only [fractionPairOperator, sum_apply, inner_sum, translatedPairFit_entry,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards [transportSpatial_ae U hU (A i k u),
    transportSpatial_ae U hU (A i k v)] with y hu hv
  rw [hu, hv]

theorem fractionPairOperator_selfAdjoint (M : Op H) (hM : IsSelfAdjoint M)
    (U : Space3 → Unitary H H) (hU : ∀ v, Continuous fun y => U y v)
    (A : RegularCutPairAnalysis H ι) :
    IsSelfAdjoint (fractionPairOperator M U hU A) := by
  apply isSelfAdjoint_sum
  intro i _
  apply isSelfAdjoint_sum
  intro k _
  exact translatedPairFit_selfAdjoint M hM _

theorem fractionPairOperator_sandwich (M : Op H) (U : Space3 → Unitary H H)
    (hU : ∀ v, Continuous fun y => U y v) (A : RegularCutPairAnalysis H ι)
    (T : Op H) (hT : IsSelfAdjoint T) :
    T * fractionPairOperator M U hU A * T =
      fractionPairOperator M U hU (fun i k => (A i k).comp T) := by
  simp only [fractionPairOperator, Finset.mul_sum, Finset.sum_mul,
    ← translatedPairFit_comp M _ T hT, ContinuousLinearMap.comp_assoc]

theorem fractionPairOperator_norm_le (M : Op H) (U : Space3 → Unitary H H)
    (hU : ∀ v, Continuous fun y => U y v) (A : RegularCutPairAnalysis H ι) :
    ‖fractionPairOperator M U hU A‖ ≤ ∑ i, ∑ k, ‖M‖ * ‖A i k‖ ^ 2 := by
  let L := (transportSpatial U hU).toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun f => ?_
    change ‖transportSpatial U hU f‖ ≤ 1 * ‖f‖
    rw [(transportSpatial U hU).norm_map, one_mul]
  unfold fractionPairOperator
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  let B := L.comp (A i k)
  have hB : ‖B‖ ≤ ‖A i k‖ :=
    (L.opNorm_comp_le (A i k)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  change ‖B.adjoint.comp ((M.compLpL 2 volume).comp B)‖ ≤ _
  calc
    _ ≤ ‖B.adjoint‖ * (‖M.compLpL 2 volume‖ * ‖B‖) :=
      (B.adjoint.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        ((M.compLpL 2 volume).opNorm_comp_le B) (norm_nonneg _))
    _ = ‖M.compLpL 2 volume‖ * ‖B‖ ^ 2 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      ring
    _ ≤ ‖M‖ * ‖A i k‖ ^ 2 :=
      mul_le_mul (M.norm_compLpL_le (p := 2) (μ := volume))
        (pow_le_pow_left₀ (norm_nonneg B) hB 2) (sq_nonneg ‖B‖) (norm_nonneg M)

end QG.Scalar.Geometry.NativeTranslatedPairFit
