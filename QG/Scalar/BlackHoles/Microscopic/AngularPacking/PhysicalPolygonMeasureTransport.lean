import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowMeasure

/-! Reorder the original product measures and transport the restricted
weighted rows through those measurable equivalences. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH.IdleLaw (Shape41)
open QG.Canonical.PolygonView
open scoped ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonMeasureTransport

open PhysicalPolygonRowMeasure (Base row rowEquiv energyRead energyDomain scaleDomain energyWeight energyWeight_measurable)
open PhysicalPolygonRows (Windows domain chartScale)
open PhysicalPolygonRadialJacobian (rowAtEnergy rowEnergy)
open QG.ScalarModel.BH.IdleLaw (reserve)
open private energyRead_measurable scaleDomain_measurable
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowMeasure

/-- Product of the original measures on all nonradial row coordinates. -/
def baseMeasure (μ : Measure Mat3) (odd : Bool) : Measure Base :=
  μ.prod (volume.prod (volume.prod (scalarMeasure odd)))

theorem rowEquiv_preserving (μ : Measure Mat3) [SFinite μ] (odd : Bool) :
    MeasurePreserving rowEquiv ((baseMeasure μ odd).prod volume) (rows μ odd) := by
  let ν := scalarMeasure odd
  let : SFinite ν := by
    cases odd
    · exact inferInstanceAs (SFinite (Measure.dirac (0 : Space3)))
    · exact inferInstanceAs (SFinite (volume : Measure Space3))
  let shapeScalar := (volume : Measure Shape41).prod ν
  let momentumVolume : Measure Space3 := volume
  let energyVolume : Measure ℝ := volume
  have h₁ := measurePreserving_prodAssoc μ (momentumVolume.prod shapeScalar) energyVolume
  have h₂ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc momentumVolume shapeScalar energyVolume)
  have h₃ := (MeasurePreserving.id μ).prod ((MeasurePreserving.id momentumVolume).prod
    (Measure.measurePreserving_swap (μ := shapeScalar) (ν := energyVolume)))
  change MeasurePreserving rowEquiv ((μ.prod (momentumVolume.prod shapeScalar)).prod energyVolume) (μ.prod (momentumVolume.prod (energyVolume.prod shapeScalar)))
  exact h₃.comp (h₂.comp h₁)

/-- A density is carried through any measurable transport when it is
pulled back from the target. -/
theorem map_withDensity_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (μ.withDensity (w ∘ f)) = ν.withDensity w := by
  ext A hA
  rw [Measure.map_apply h.measurable hA, withDensity_apply _ (h.measurable hA),
    withDensity_apply _ hA]
  exact (h.restrict_preimage hA).lintegral_comp hw

/-- Pull the target restriction back before applying the same density. -/
theorem map_restricted_withDensity_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {D : Set Y} (hD : MeasurableSet D) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f ((μ.restrict (f ⁻¹' D)).withDensity (w ∘ f)) = (ν.restrict D).withDensity w :=
  map_withDensity_pullback (h.restrict_preimage hD) hw

/-- The physical Cartesian momentum parameter includes the actual
scalar and total momentum without replacing them by central values. -/
def scaleMomenta (p : Base × ℝ) : CarrierMomenta :=
  (legs (PhysicalPolygonMirror.shape (row p).shape) (row p) p.2, (row p).scalar)

open private continuous_rotate from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

theorem scaleMomenta_measurable : Measurable scaleMomenta := by
  unfold scaleMomenta
  refine (Measurable.of_eval fun j => ?_).prodMk (by unfold row Row.scalar; fun_prop)
  have hshape : Measurable (fun p : Base × ℝ => PhysicalPolygonMirror.shape (row p).shape j) :=
    (measurable_pi_apply j).comp (PhysicalPolygonMirror.shape_measurable.comp (by
      unfold row Row.shape
      fun_prop))
  have hrot : Measurable (fun p : Base × ℝ => rotate (row p).frame (PhysicalPolygonMirror.shape (row p).shape j)) :=
    continuous_rotate.measurable.comp ((by unfold row Row.frame; fun_prop :
      Measurable (fun p : Base × ℝ => (row p).frame)).prodMk hshape)
  have hm : Measurable (fun p : Base × ℝ => PhysicalPolygonScale.center (row p)) := by
    unfold PhysicalPolygonScale.center row Row.momentum Row.scalar
    fun_prop
  exact hm.add (measurable_snd.smul hrot)

/-- Centring the physical momenta cancels precisely the common shift. -/
theorem withScalar_scaleMomenta (p : Base × ℝ) :
    PhysicalPolygonCentre.withScalar (scaleMomenta p) =
      (((row p).momentum,
        fun j : Fin 15 => p.2 • rotate (row p).frame (PhysicalPolygonMirror.shape (row p).shape j.castSucc)),
          (row p).scalar) :=
  PhysicalPolygonCentre.withScalar_coordinates PhysicalPolygonMirror.shape (fun _ => p.2) (row p)
    (PhysicalPolygonMirror.shape_closed _)

/-- Attained by the radial solve on the physical branch. -/
theorem scale_eq_at_read {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} {odd : Bool}
    {p : Base × ℝ} (h : p ∈ scaleDomain s U oddAt odd) :
    chartScale s U oddAt (row (p.1, energyRead p)) = p.2 := by
  let a := row (p.1, energyRead p)
  have ha : a ∈ domain s U oddAt odd := h.1
  have hlo : row (p.1,reserve s / 2) ∈ domain s U oddAt odd :=
    ⟨ha.1, ⟨le_rfl, ha.2.1.1.trans ha.2.1.2⟩, ha.2.2⟩
  have hpos := (PhysicalPolygonRows.margins hw hp hlo).energyPos
  have hρ : 0 < p.2 := (half_pos hpos).trans_le h.2
  change chartScale s U oddAt a = p.2
  rw [PhysicalPolygonRows.chartScale_eq ha, PhysicalPolygonRows.scale]
  refine PhysicalPolygonScale.scale_eq_of_height (PhysicalPolygonRows.margins hw hp ha) hρ ?_
  change height (PhysicalPolygonMirror.shape (row p).shape) (row p) p.2 =
    (height (PhysicalPolygonMirror.shape (row p).shape) (row p) p.2 + ‖(row p).scalar‖) - ‖(row p).scalar‖
  rw [add_sub_cancel_right]

theorem scaleMomenta_eq_coordinates {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} {odd : Bool}
    {p : Base × ℝ} (h : p ∈ scaleDomain s U oddAt odd) :
    coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt) (row (p.1, energyRead p)) = scaleMomenta p := by
  unfold coordinates
  rw [scale_eq_at_read hw hp h]
  rfl

/-- The product radial law gives the literal canonical row density. -/
theorem map_scale_to_physical_rows {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s)
    {U : Set Shape41} (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch)
    {oddAt : Shape41 → Bool} (ho : Measurable oddAt) {density : Shape41 → ℝ} (hd : Measurable density)
    (μ : Measure Mat3) [SFinite μ] (odd : Bool) :
    Measure.map (fun p : Base × ℝ => row (p.1, energyRead p))
      ((((baseMeasure μ odd).prod volume).restrict (scaleDomain s U oddAt odd)).withDensity
        (fun p => ENNReal.ofReal (density p.1.2.2.1 * p.2^44))) =
      ((rows μ odd).restrict (domain s U oddAt odd)).withDensity
        (fun a => ENNReal.ofReal (jacobian PhysicalPolygonMirror.shape (chartScale s U oddAt) density a)) := by
  have hd' := energyWeight_measurable hw hU hp ho hd
  change Measure.map (rowEquiv ∘ fun p : Base × ℝ => (p.1, energyRead p)) _ = _
  rw [← Measure.map_map rowEquiv.measurable (measurable_fst.prodMk energyRead_measurable),
    PhysicalPolygonRowMeasure.map_scale_rows hw hU hp ho hd]
  have hm := map_restricted_withDensity_pullback (rowEquiv_preserving μ odd)
    (PhysicalPolygonRows.domain_measurable s hU ho odd) hd'
  change Measure.map rowEquiv (((baseMeasure μ odd).prod volume).restrict
    (energyDomain s U oddAt odd) |>.withDensity (energyWeight s U oddAt density ∘ rowEquiv)) = _
  refine hm.trans ?_
  exact withDensity_congr_ae (ae_restrict_of_forall_mem
    (PhysicalPolygonRows.domain_measurable s hU ho odd)
    (fun _ ha => PhysicalPolygonRowMeasure.energyWeight_eq_jacobian hw hp density ha))

/-- On the exact monotone scale domain, the resulting momentum
push-forward is the forward coordinate map from the energy law. -/
theorem map_scaleMomenta_eq_map_coordinates {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s)
    {U : Set Shape41} (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch)
    {oddAt : Shape41 → Bool} (ho : Measurable oddAt) {density : Shape41 → ℝ} (hd : Measurable density)
    (μ : Measure Mat3) [SFinite μ] (odd : Bool) :
    Measure.map scaleMomenta
      ((((baseMeasure μ odd).prod volume).restrict (scaleDomain s U oddAt odd)).withDensity
        (fun p => ENNReal.ofReal (density p.1.2.2.1 * p.2^44))) =
    Measure.map (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt))
      (((rows μ odd).restrict (domain s U oddAt odd)).withDensity
        (fun a => ENNReal.ofReal (jacobian PhysicalPolygonMirror.shape (chartScale s U oddAt) density a))) := by
  rw [← map_scale_to_physical_rows hw hU hp ho hd μ odd]
  have hrow : Measurable (fun p : Base × ℝ => row (p.1, energyRead p)) :=
    rowEquiv.measurable.comp (measurable_fst.prodMk energyRead_measurable)
  rw [Measure.map_map (PhysicalPolygonRows.coordinates_measurable hw hU hp ho) hrow]
  refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  exact ae_restrict_of_forall_mem (scaleDomain_measurable hU ho odd)
    (fun p hp' => (scaleMomenta_eq_coordinates hw hp hp').symm)

end QG.Scalar.Microscopic.PhysicalPolygonMeasureTransport
