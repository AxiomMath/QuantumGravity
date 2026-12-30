import QG.Scalar.Scattering.DatedPackets.FastTensorGap
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

/-! Factor the scheduled plane coefficients against the parent screen. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields

open private orderedPlaneCoefficient from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private screenCoordinate_positiveScale from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane
open private rareSplitGap_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private tensorScalarVertex_measurable from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock

/-- The uncut energy vertex divided by the physical splitting gap and
contracted against the parent screen. -/
def fastTreeGap (c : Constants) (x y d : Component) (z : Space3 × Space3) : ℂ :=
  (c.hbar : ℂ)⁻¹ * ∑ t : Component,
    (relativeEntry_wickShell_physicalVertex c x y t (wickVertexPlane z) /
      (rareSplitGap z : ℂ)) * screenCoordinate d (z.1 + z.2) t

private theorem fastTreeGap_plane_coefficient (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (x y t : Component) (z : Space3 × Space3)
    (hx : z.1 ≠ 0) (hp : z.1 + z.2 ≠ 0) (hg : 0 < rareSplitGap z) :
    orderedPlaneCoefficient c cut D n z x y t =
      (rareReturn_gapShell cut D n z : ℂ) *
        ((c.hbar : ℂ)⁻¹ * (relativeEntry_wickShell_physicalVertex c x y t (wickVertexPlane z) /
          (rareSplitGap z : ℂ))) := by
  have hbar : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  rcases x with ⟨u,v⟩ | x <;> rcases y with ⟨w,b⟩ | y <;> rcases t with ⟨i,j⟩ | t
  all_goals try cases x
  all_goals try cases y
  all_goals try cases t
  all_goals try solve
    | simp only [orderedPlaneCoefficient, relativeEntry_wickShell_physicalVertex,
        relativeEntry_wickShell_vertex, wickVertexPhysicalNumerator, smul_zero, zero_div, mul_zero]
  · have hvertex := relativeEntry_wickShell_physicalTensor_plane c z i j u v w b
    simp only [tt] at hvertex
    rw [orderedPlaneCoefficient, hvertex, rareReturn_gapVertexCoefficient, Complex.ofReal_div]
    field_simp [hbar]
    rfl
  · have hopen := rareReturn_gapDyadPrimitive_opening c cut D n (fun _ _ => 1) z u v
    have hvertex := relativeEntry_wickShell_physicalScalarIncident_plane c z u v hx
    simp only [tt, sc] at hvertex
    rw [orderedPlaneCoefficient, rareReturn_gapMixedCoefficient, ← hopen, hvertex]
    simp only [rareReturn_gapDyadPrimitive, Complex.ofReal_mul, mul_one]
    field_simp [hbar, Complex.ofReal_ne_zero.mpr hg.ne']
    ring_nf
    simp only [Complex.I_sq]
    ring
  · have hvertex := relativeEntry_wickShell_physicalTensorIncident_plane c z i j hp
    simp only [tt, sc] at hvertex
    rw [orderedPlaneCoefficient, hvertex, rareReturn_gapVertexCoefficient, Complex.ofReal_div]
    field_simp [hbar]

theorem fastTreeGap_plane (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (x y d : Component) (z : Space3 × Space3)
    (hx : z.1 ≠ 0) (hp : z.1 + z.2 ≠ 0) (hg : 0 < rareSplitGap z) :
    (∑ t : Component, orderedPlaneCoefficient c cut D n z x y t * screenCoordinate d (z.1 + z.2) t) =
      (rareReturn_gapShell cut D n z : ℂ) * fastTreeGap c x y d z := by
  simp only [fastTreeGap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [fastTreeGap_plane_coefficient c cut D n x y t z hx hp hg]
  ring

theorem fastTreeGap_scale (c : Constants) (x y d : Component) {a : ℝ} (ha : 0 < a)
    (z : Space3 × Space3) :
    (Real.sqrt a : ℂ) * fastTreeGap c x y d (a • z) = fastTreeGap c x y d z := by
  unfold fastTreeGap
  rw [mul_left_comm (↑(Real.sqrt a) : ℂ) (↑c.hbar : ℂ)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Prod.smul_fst, Prod.smul_snd, ← smul_add, screenCoordinate_positiveScale _ _ ha,
    ← mul_assoc, fastCubic_divided_scale c ha]

private theorem fastTreeGap_scalarVertex_measurable (c : Constants) (i j : Axis) :
    Measurable (fun z : Space3 × Space3 => rareReturn_scalarSplitVertex c z i j) := by
  have hTT := tt_component_measurable i j
  have hPref : Measurable (fun z : Space3 × Space3 => rarePairPrefactor c z i j) := by
    unfold rarePairPrefactor
    dsimp only
    fun_prop
  unfold rareReturn_scalarSplitVertex
  dsimp only
  fun_prop

private theorem fastTreeGap_vertex_aemeasurable (c : Constants) (x y t : Component) :
    AEMeasurable (fun z : Space3 × Space3 =>
      relativeEntry_wickShell_physicalVertex c x y t (wickVertexPlane z)) volume := by
  have hx : ∀ᵐ z : Space3 × Space3 ∂volume, z.1 ≠ 0 :=
    (plane_leg_quasiMeasurePreserving 0).ae (Measure.ae_ne volume 0)
  have hp : ∀ᵐ z : Space3 × Space3 ∂volume, z.1 + z.2 ≠ 0 := by
    have hz := (plane_leg_quasiMeasurePreserving 2).ae (Measure.ae_ne volume 0)
    filter_upwards [hz] with z hz
    change -z.1 - z.2 ≠ 0 at hz
    rwa [show -z.1 - z.2 = -(z.1 + z.2) by abel, neg_ne_zero] at hz
  rcases x with ⟨u,v⟩ | x <;> rcases y with ⟨w,b⟩ | y <;> rcases t with ⟨i,j⟩ | t
  all_goals try cases x
  all_goals try cases y
  all_goals try cases t
  all_goals try solve
    | simpa only [relativeEntry_wickShell_physicalVertex, relativeEntry_wickShell_vertex,
        wickVertexPhysicalNumerator, smul_zero] using
        (aemeasurable_const : AEMeasurable (fun _ : Space3 × Space3 => (0 : ℂ)) volume)
  · have hvertex (z : Space3 × Space3) := relativeEntry_wickShell_physicalTensor_plane c z i j u v w b
    simp only [tt] at hvertex
    simp_rw [hvertex]
    exact (measurable_const.mul (rareReturn_tensorTensorScreened_measurable c _ _ _ _)).aemeasurable
  · apply (fastTreeGap_scalarVertex_measurable c u v).aemeasurable.congr
    filter_upwards [hx] with z hz
    exact (relativeEntry_wickShell_physicalScalarIncident_plane c z u v hz).symm
  · apply (measurable_const.mul (tensorScalarVertex_measurable c i j)).aemeasurable.congr
    filter_upwards [hp] with z hz
    exact (relativeEntry_wickShell_physicalTensorIncident_plane c z i j hz).symm

theorem fastTreeGap_measurable (c : Constants) (x y d : Component) :
    AEMeasurable (fastTreeGap c x y d) volume := by
  have hsum : Measurable (fun z : Space3 × Space3 => z.1 + z.2) := by fun_prop
  unfold fastTreeGap
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun t _ => ?_)
  exact ((fastTreeGap_vertex_aemeasurable c x y t).div
    rareSplitGap_continuous.measurable.complex_ofReal.aemeasurable).mul
      (((measurable_screenCoordinate d t).comp hsum).aemeasurable)

end QG.Scalar.Scattering
