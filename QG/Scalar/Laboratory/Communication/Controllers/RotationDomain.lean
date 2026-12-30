import QG.Scalar.Laboratory.Communication.Apertures.PacketRotation

/-! Plane-rotation domains of finite-rank dials and their physical dilations. -/

noncomputable section
open scoped NNReal BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open QG.Scalar.Laboratory.LabTriangle.RotationPlanes
open private sectors expVec_eq boost_eq from QG.Scalar.Laboratory.Dials.LabTriangleMoved

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Finite rank gives one bound for the sum of all three generator norms
on the image of the unit ball under a finite-packet dial. -/
theorem dial_rotation_graphs_of_finitePacket_range {d : Op x.H}
    (hFinite : Module.Finite ℂ (LinearMap.range d.toLinearMap))
    (hPacket : ∀ v, finitePacket x (d v)) :
    ∃ G : ℝ≥0, ∀ v : x.H.E, ‖v‖ ≤ 1 →
      ∃ w : Axis → x.H.E, (∀ i, Graph (rotationSpectrum x i).operator (d v) (w i)) ∧
        ∑ i, ‖w i‖ ≤ G := by
  let P := LinearMap.range d.toLinearMap
  let : Module.Finite ℂ P := hFinite
  let A (i : Axis) := (rotationSpectrum x i).operator
  have hdom (i : Axis) : P ≤ (A i).domain := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := finitePacket_rotation_graphs (hPacket v)
    exact (hw i).choose
  let B (i : Axis) : P →L[ℂ] x.H.E :=
    ((A i).toFun.comp (Submodule.inclusion (hdom i))).toContinuousLinearMap
  let G := ∑ i : Axis, ‖B i‖₊ * ‖d‖₊
  refine ⟨G, fun v hv => ?_⟩
  let u : P := ⟨d v, ⟨v, rfl⟩⟩
  let w (i : Axis) := B i u
  refine ⟨w, fun i => ⟨hdom i u.property, rfl⟩, ?_⟩
  have hu : ‖u‖ ≤ ‖d‖ := (d.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  change (∑ i : Axis, ‖B i u‖) ≤ (G : ℝ)
  simp only [G, NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm]
  exact Finset.sum_le_sum fun i _ => ((B i).le_opNorm u).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

private theorem scaling_eq_sectors {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {L : ℝ} (hL : 0 < L) : F.scaling L = (sectors F).scaling L := by
  apply unitaryOnTotal (sectors F).total
  rintro ⟨f, hf⟩
  calc
    F.scaling L ((sectors F).expVec f) = F.scaling L (F.expVec f) :=
      congrArg (F.scaling L) (expVec_eq F hf).symm
    _ = F.expVec (dilate L f) := F.scalingLaw L hL f hf
    _ = (sectors F).expVec (dilate L f) := expVec_eq F (dilate_valid hL hf)
    _ = (sectors F).scaling L ((sectors F).expVec f) :=
      ((sectors F).scalingLaw L hL f hf).symm

private theorem planeRotation_scaling (i : Axis) {L : ℝ} (hL : 0 < L) (t : ℝ) (v : x.H.E) :
    planeRotation x i t (x.F.scaling L v) = x.F.scaling L (planeRotation x i t v) := by
  simp only [planeRotation, boost_eq, scaling_eq_sectors x.F hL]
  exact (sectors x.F).boost_scaling (planePose i t) hL v

/-- Physical scaling transports each rotation graph value isometrically. -/
theorem rotation_graph_scaling (i : Axis) {L : ℝ} (hL : 0 < L) {v w : x.H.E}
    (hw : Graph (rotationSpectrum x i).operator v w) :
    Graph (rotationSpectrum x i).operator (x.F.scaling L v) (x.F.scaling L w) := by
  rw [rotationGraph_iff_derivative] at hw ⊢
  let U := (x.F.scaling L).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have h := U.hasFDerivAt.comp_hasDerivAt 0 hw
  change HasDerivAt (fun t => x.F.scaling L (planeRotation x i t v))
    (x.F.scaling L (Complex.I • w)) 0 at h
  simpa only [← planeRotation_scaling i hL, map_smul] using h

/-- The same three-generator bound holds after conjugating the dial by
physical dilation, with no dependence on the dilation scale. -/
theorem dial_rotation_graphs_scaling {d : Op x.H} {G : ℝ≥0}
    (hGraph : ∀ v : x.H.E, ‖v‖ ≤ 1 →
      ∃ w : Axis → x.H.E, (∀ i, Graph (rotationSpectrum x i).operator (d v) (w i)) ∧
        ∑ i, ‖w i‖ ≤ G)
    {L : ℝ} (hL : 0 < L) (v : x.H.E) (hv : ‖v‖ ≤ 1) :
    ∃ w : Axis → x.H.E,
      (∀ i, Graph (rotationSpectrum x i).operator (pullOp (x.F.scaling L).symm d v) (w i)) ∧
        ∑ i, ‖w i‖ ≤ G := by
  let U := x.F.scaling L
  have hu : ‖U.symm v‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨w, hw, hSum⟩ := hGraph (U.symm v) hu
  refine ⟨fun i => U (w i), fun i => ?_, ?_⟩
  · exact rotation_graph_scaling i hL (hw i)
  · simpa only [LinearIsometryEquiv.norm_map] using hSum

end QG.Scalar.Measurements.Laboratory
