import QG.Scalar.BlackHoles.Records.Outgoing.PostdrivePhysicalSpill
import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveContactResidual
import Mathlib.Analysis.Convex.Integral

/-! The moving laboratory graph under the exact finite Fourier compression. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open scoped ENNReal

open private bare_pair_of_kit_derivative
  from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveContactResidual
open private clockBandAdjoint_slice physicalClock_cis_norm physicalClock_cis_continuous
  from QG.Scalar.BlackHoles.Records.Outgoing.PostdrivePhysicalSpill

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- Graph membership at almost every physical offset suffices to compress
the bare generator. The proof integrates pairs in its closed graph and
sums the actual finite clock slices. This includes moving rows whose
ranges have infinite-dimensional linear span. -/
theorem clockGraph_of_pointwise_kit_derivative (Y : Engine E)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (φ ψ : (ClockL2 E.kit.H).E)
    (h : ∀ᵐ q ∂volume, HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) (φ q))
      (-Complex.I • ψ q) 0) :
    Graph Y.base.operator (U.toContinuousLinearMap.adjoint φ) (U.toContinuousLinearMap.adjoint ψ) := by
  let T := Y.dial.T
  let S := Ioc 0 T
  let μ := (volume : Measure ℝ).restrict S
  let A := U.toContinuousLinearMap.adjoint
  have hvol : volume S = ENNReal.ofReal T := by
    change volume (Ioc 0 T) = _
    rw [Real.volume_Ioc, sub_zero]
  have hvolμ : μ.real univ = T := by
    rw [measureReal_def, show μ Set.univ = volume S from Measure.restrict_apply_univ S, hvol,
      ENNReal.toReal_ofReal Y.dial.pos.le]
  have hS : volume S ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure μ := ⟨by
    rwa [show μ Set.univ = volume S from Measure.restrict_apply_univ S, lt_top_iff_ne_top]⟩
  let v (i : Fin (dimension R T)) := schmidtSlice (swapLegs Y.parts) (A φ) (ket i)
  let w (i : Fin (dimension R T)) := schmidtSlice (swapLegs Y.parts) (A ψ) (ket i)
  have hφ : A φ = ∑ i, Y.parts.pair (v i) (ket i) :=
    schmidtSlice_reconstruct (swapLegs Y.parts) (EuclideanSpace.basisFun _ ℂ) (A φ)
  have hψ : A ψ = ∑ i, Y.parts.pair (w i) (ket i) :=
    schmidtSlice_reconstruct (swapLegs Y.parts) (EuclideanSpace.basisFun _ ℂ) (A ψ)
  change Graph Y.base.operator (A φ) (A ψ)
  rw [hφ, hψ]
  apply graphMem.mpr
  rw [show ((∑ i, Y.parts.pair (v i) (ket i)), (∑ i, Y.parts.pair (w i) (ket i))) =
    ∑ i : Fin (dimension R T), (Y.parts.pair (v i) (ket i), Y.parts.pair (w i) (ket i)) by
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum]]
  apply Y.base.operator.graph.sum_mem
  intro i _
  let Q := pairWith Y.parts (ket i)
  let χ q := cis (-modePrice T i.val * q)
  have hχ : Continuous χ :=
    physicalClock_cis_continuous.comp (continuous_const.mul continuous_id)
  have hi (u : (ClockL2 E.kit.H).E) : Integrable (fun q => χ q • u q) μ := by
    let m : MemLp (u : ℝ → E.kit.H.E) 2 volume := Lp.memLp u
    exact ((m.restrict S).integrable (by norm_num)).bdd_smul 1 hχ.aestronglyMeasurable
      (ae_of_all _ fun q => (physicalClock_cis_norm _).le)
  let p (q : ℝ) := (Q (χ q • φ q), Q (χ q • ψ q))
  have hp : Integrable p μ := (Q.integrable_comp (hi φ)).prodMk (Q.integrable_comp (hi ψ))
  have hgraph : ∀ᵐ q ∂μ, p q ∈ Y.base.operator.graph := by
    filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self)] with q hq
    change (Q (χ q • φ q), Q (χ q • ψ q)) ∈ Y.base.operator.graph
    rw [map_smul, map_smul]
    change (χ q • Y.parts.pair (φ q) (ket i), χ q • Y.parts.pair (ψ q) (ket i)) ∈
      Y.base.operator.graph
    simpa only [Prod.smul_mk] using
      Y.base.operator.graph.smul_mem (χ q) (graphMem.mp (bare_pair_of_kit_derivative Y hq (ket i)))
  have hclosed : IsClosed (Y.base.operator.graph : Set (Y.H.E × Y.H.E)) :=
    (show IsSelfAdjoint Y.base.operator from Y.base.real id measurable_id).isClosed
  have havg := (Y.base.operator.graph.restrictScalars ℝ).convex.set_average_mem
    (μ := volume) (t := S) hclosed (by rw [hvol, ENNReal.ofReal_ne_zero_iff]; exact Y.dial.pos) hS hgraph hp
  rw [average_eq] at havg
  have hscale := (Y.base.operator.graph.restrictScalars ℝ).smul_mem T havg
  change T • (μ.real univ)⁻¹ • (∫ q, p q ∂μ) ∈ Y.base.operator.graph at hscale
  rw [hvolμ, smul_smul, mul_inv_cancel₀ Y.dial.pos.ne', one_smul] at hscale
  have he : (∫ q, p q ∂μ) = (Q (∫ q, χ q • φ q ∂μ), Q (∫ q, χ q • ψ q ∂μ)) := by
    apply Prod.ext
    · rw [fst_integral hp]; exact Q.integral_comp_comm (hi φ)
    · rw [snd_integral hp]; exact Q.integral_comp_comm (hi ψ)
  rw [he] at hscale
  have hslice (u : (ClockL2 E.kit.H).E) :
      schmidtSlice (swapLegs Y.parts) (A u) (ket i) =
        (Real.sqrt T)⁻¹ • (∫ q, χ q • u q ∂μ) := by
    have hh := clockBandAdjoint_slice Y U hF u (fun q => u q) (Filter.EventuallyEq.rfl) i
    rw [intervalIntegral.integral_of_le Y.dial.pos.le] at hh
    exact hh
  change (Q (v i), Q (w i)) ∈ Y.base.operator.graph
  dsimp only [v, w]
  rw [hslice φ, hslice ψ]
  change ((Q.restrictScalars ℝ) ((Real.sqrt T)⁻¹ • _),
    (Q.restrictScalars ℝ) ((Real.sqrt T)⁻¹ • _)) ∈ Y.base.operator.graph
  rw [map_smul, map_smul]
  exact (Y.base.operator.graph.restrictScalars ℝ).smul_mem (Real.sqrt T)⁻¹ hscale

end QG.Scalar.Records
