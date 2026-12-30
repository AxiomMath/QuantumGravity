import QG.Scalar.Fields.Flight.Columns.FlightFrameOrbit
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Dirichlet.PositionOrbit

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily

private theorem local_data_partialD
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E} (hI : IsOpen I)
    {F : E × Space3 → ℝ} (hF : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Space3)))
    (i : Axis) :
    ContDiffOn ℝ ∞ (fun p : E × Space3 => partialD (fun x => F (p.1, x)) i p.2)
      (I ×ˢ (univ : Set Space3)) := by
  have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  have hD := (hF.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    (g := fun _ => (0, axis i)) contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ hp
  have hSlice : HasFDerivAt (fun z : Space3 => (t, z))
      ((0 : Space3 →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Space3)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hAt := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have he := congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i))
    (hAt.hasFDerivAt.comp x hSlice).fderiv
  simpa only [partialD, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using he

theorem flight_frame_local_data {c : Constants} (B : StationaryEnergy c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E} (hI : IsOpen I)
    {f : E → Amp} (hf : ∀ t ∈ I, inBall B.radius (f t) ∧ SmoothEnergy (f t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I) :
    ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      ((baseDensityValues c (f p.1) (B.lift (f p.1)) p.2).coords,
       (baseDensityRates c (f p.1) (B.lift (f p.1)) p.2).entry)) (I ×ˢ univ) := by
  let U : Set (E × Space3) := I ×ˢ univ
  let C (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (f p.1))
  let A (t : E) := B.lift (f t)
  let V (p : E × Space3) := baseDensityValues c (f p.1) (A p.1) p.2
  let D (p : E × Space3) := baseDensityRates c (f p.1) (A p.1) p.2
  have hC : ContDiffOn ℝ ∞ C U :=
    translated_family_coordinates (fun t ht => (hf t ht).2) hcoords 2
  have hCB : MapsTo C U (Metric.ball 0 B.radius) := by
    intro p hp
    apply reading_coordinates_ball B
    exact ⟨X_translate (hf p.1 hp.1).1.1 _, by
      rw [xNorm_translate]
      exact (hf p.1 hp.1).1.2⟩
  have hW : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).contDiffAt.contDiffWithinAt
  have hAux (q : AuxiliarySlot) : ContDiffOn ℝ ∞
      (fun p : E × Space3 => auxiliarySlot (A p.1) q p.2) U := by
    refine ((scalarValue 0 ∘L slot q).contDiff.comp_contDiffOn (hW.comp hC hCB)).congr ?_
    intro p hp
    change auxiliarySlot (A p.1) q p.2 = scalarValue 0
      (slot q (B.w (coordinates 2 (DS.translate (-p.2) (f p.1)))))
    rw [B.graph_translate (hf p.1 hp.1).1 p.2]
    have he := auxiliarySlot_realizeAux_shift p.2 0 (B.w (coordinates 2 (f p.1))) q
    rw [zero_add] at he
    change auxiliarySlot (realizeAux (B.w (coordinates 2 (f p.1)))) q p.2 = _
    rw [← he, auxiliarySlot_realizeAux]
    rfl
  have hPos (i : Component) :
      ContDiffOn ℝ ∞ (fun p : E × Space3 => position (f p.1) i p.2) U := by
    refine ((positionEvaluation 2 i 0).contDiff.comp_contDiffOn hC).congr ?_
    intro p hp
    change position (f p.1) i p.2 =
      positionEvaluation 2 i 0 (coordinates 2 (DS.translate (-p.2) (f p.1)))
    rw [positionEvaluation_eq le_rfl (X_translate ((hf p.1 hp.1).2 2) _),
      position_translate_neg, zero_add]
  have hVel (i : Component) :
      ContDiffOn ℝ ∞ (fun p : E × Space3 => velocity (f p.1) i p.2) U := by
    refine ((velocityEvaluation 2 i 0).contDiff.comp_contDiffOn hC).congr ?_
    intro p hp
    change velocity (f p.1) i p.2 =
      velocityEvaluation 2 i 0 (coordinates 2 (DS.translate (-p.2) (f p.1)))
    rw [velocityEvaluation_eq le_rfl (X_translate ((hf p.1 hp.1).2 2) _),
      velocity_translate_neg, zero_add]
  have hMetric (i j : Axis) : ContDiffOn ℝ ∞ (fun p => (V p).metric i j) U := by
    change ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      (1 + auxiliarySlot (A p.1) (false, none) p.2) * kr i j +
        c.kappa * position (f p.1) (tt i j) p.2) U
    exact ((contDiffOn_const.add (hAux (false, none))).mul contDiffOn_const).add
      (contDiffOn_const.mul (hPos (tt i j)))
  have hAuxGrad (q : AuxiliarySlot) (k : Axis) : ContDiffOn ℝ ∞
      (fun p : E × Space3 => partialD (auxiliarySlot (A p.1) q) k p.2) U :=
    local_data_partialD hI (hAux q) k
  have hDiv : ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      ∑ k : Axis, partialD (auxiliarySlot (A p.1) (false, some k)) k p.2) U :=
    ContDiffOn.sum fun k _ => hAuxGrad (false, some k) k
  have hMomentum (i j : Axis) : ContDiffOn ℝ ∞ (fun p => (D p).momentum i j) U := by
    change ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      velocity (f p.1) (tt i j) p.2 / c.kappa +
        partialD (auxiliarySlot (A p.1) (false, some j)) i p.2 +
        partialD (auxiliarySlot (A p.1) (false, some i)) j p.2 -
        2 / 3 * kr i j *
          ∑ k : Axis, partialD (auxiliarySlot (A p.1) (false, some k)) k p.2) U
    exact ((((hVel (tt i j)).div_const c.kappa).add (hAuxGrad (false, some j) i)).add
      (hAuxGrad (false, some i) j)).sub (contDiffOn_const.mul hDiv)
  have hValues : ContDiffOn ℝ ∞ (fun p => (V p).coords) U := by
    exact (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hMetric i)).prodMk
      ((hAux (true, none)).prodMk (contDiffOn_pi.mpr fun j => hAux (true, some j)))
  have hRates : ContDiffOn ℝ ∞ (fun p => (D p).entry) U := by
    apply contDiffOn_pi.mpr
    rintro (⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩)
    · exact local_data_partialD hI (hMetric i j) k
    · exact hMomentum i j
    · exact hVel sc
    · exact local_data_partialD hI (hPos sc) i
    · exact hAuxGrad (true, none) i
    · exact hAuxGrad (true, some j) i
  exact hValues.prodMk hRates

end QG.Scalar.Fields
