import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRows
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFibreMeasure

/-! The physical energy change of variables lifted to the whole
Cartesian row domain, preserving frame, momentum, shape and scalar. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (reserve Shape41)
open QG.Canonical.PolygonView
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonRowMeasure

open PhysicalPolygonRadialJacobian (rowAtEnergy rowEnergy)
open PhysicalPolygonRows (Windows domain chartScale)
open PhysicalPolygonGauge (patchMargin)
open private continuous_rotate from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

abbrev Base := Mat3 × Space3 × Shape41 × Space3

/-- Place the radial energy at its original row position. -/
def row (p : Base × ℝ) : Row := (p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2)

def base (a : Row) : Base := (a.frame, a.momentum, a.shape, a.scalar)

/-- Reorder the energy as the last coordinate for fibrewise integration. -/
def rowEquiv : Base × ℝ ≃ᵐ Row where
  toFun := row
  invFun := fun a => (base a, a.energy)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable row
    unfold row
    fun_prop
  measurable_invFun := by
    change Measurable (fun a : Row => (base a, a.energy))
    unfold base Row.frame Row.momentum Row.shape Row.scalar Row.energy
    fun_prop

/-- Keep the original radial equation, including the scalar term. -/
def energyRead (p : Base × ℝ) : ℝ :=
  rowEnergy (PhysicalPolygonMirror.shape (row p).shape) (row p) p.2

private theorem energyRead_measurable : Measurable energyRead := by
  have hs : Measurable (fun p : Base × ℝ => PhysicalPolygonMirror.shape (row p).shape) :=
    PhysicalPolygonMirror.shape_measurable.comp (by unfold row Row.shape; fun_prop)
  unfold energyRead rowEnergy
  exact (PhysicalPolygonScale.continuous_height.measurable.comp
    (hs.prodMk (rowEquiv.measurable.prodMk measurable_snd))).add
    (by unfold row Row.scalar; fun_prop)

def energyDomain (s : QG.ScalarModel.BH.IdleLaw.Setting) (U : Set Shape41) (oddAt : Shape41 → Bool)
    (odd : Bool) : Set (Base × ℝ) := rowEquiv ⁻¹' domain s U oddAt odd

/-- Cut to the monotone branch above half the least TT energy.
Every physical row in the given windows is attained on this branch. -/
def scaleDomain (s : QG.ScalarModel.BH.IdleLaw.Setting) (U : Set Shape41) (oddAt : Shape41 → Bool)
    (odd : Bool) : Set (Base × ℝ) :=
  (fun p => (p.1, energyRead p)) ⁻¹' energyDomain s U oddAt odd ∩
    {p | PhysicalPolygonScale.energy (row (p.1, reserve s / 2)) / 2 ≤ p.2}

private theorem energyDomain_measurable {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41}
    (hU : IsOpen U) {oddAt : Shape41 → Bool} (ho : Measurable oddAt) (odd : Bool) :
    MeasurableSet (energyDomain s U oddAt odd) :=
  rowEquiv.measurable (PhysicalPolygonRows.domain_measurable s hU ho odd)

private theorem scaleDomain_measurable {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41}
    (hU : IsOpen U) {oddAt : Shape41 → Bool} (ho : Measurable oddAt) (odd : Bool) :
    MeasurableSet (scaleDomain s U oddAt odd) := by
  refine ((measurable_fst.prodMk energyRead_measurable) (energyDomain_measurable hU ho odd)).inter ?_
  apply measurableSet_le _ measurable_snd
  unfold PhysicalPolygonScale.energy Row.energy Row.scalar row
  fun_prop

/-- A globally measurable expression for the height derivative, equal
to the genuine derivative on the regular branch. -/
def slope (a : Row) (ρ : ℝ) : ℝ :=
  ∑ j, ⟪legs (PhysicalPolygonMirror.shape a.shape) a ρ j,
    rotate a.frame (PhysicalPolygonMirror.shape a.shape j)⟫_ℝ /
    ‖legs (PhysicalPolygonMirror.shape a.shape) a ρ j‖

private theorem slope_measurable {t : Row → ℝ} (ht : Measurable t) :
    Measurable fun a => slope a (t a) := by
  have hy : Measurable (fun a : Row => PhysicalPolygonMirror.shape a.shape) :=
    PhysicalPolygonMirror.shape_measurable.comp (by unfold Row.shape; fun_prop)
  unfold slope
  apply Finset.measurable_sum
  intro j _
  have hrot : Measurable (fun a : Row => rotate a.frame (PhysicalPolygonMirror.shape a.shape j)) :=
    continuous_rotate.measurable.comp ((by unfold Row.frame; fun_prop : Measurable Row.frame).prodMk
      ((measurable_pi_apply j).comp hy))
  have hm : Measurable PhysicalPolygonScale.center := by
    unfold PhysicalPolygonScale.center Row.momentum Row.scalar
    fun_prop
  have hleg : Measurable (fun a : Row => legs (PhysicalPolygonMirror.shape a.shape) a (t a) j) :=
    hm.add (ht.smul hrot)
  exact (hleg.inner hrot).div hleg.norm

/-- The density for the full energy push-forward. This representative
uses the explicit formula for the derivative across all rows. -/
def energyWeight (s : QG.ScalarModel.BH.IdleLaw.Setting) (U : Set Shape41) (oddAt : Shape41 → Bool)
    (density : Shape41 → ℝ) (a : Row) : ℝ≥0∞ :=
  ENNReal.ofReal (density a.shape * (chartScale s U oddAt a)^44 / slope a (chartScale s U oddAt a))

theorem energyWeight_eq_jacobian {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} (density : Shape41 → ℝ)
    {odd : Bool} {a : Row} (ha : a ∈ domain s U oddAt odd) :
    energyWeight s U oddAt density a = ENNReal.ofReal
      (jacobian PhysicalPolygonMirror.shape (chartScale s U oddAt) density a) := by
  have hm := PhysicalPolygonRows.margins hw hp ha
  have hb := PhysicalPolygonScale.scale_bounds hm
  have hlarge : PhysicalPolygonScale.energy a / 2 ≤ chartScale s U oddAt a := by
    rw [PhysicalPolygonRows.chartScale_eq ha, PhysicalPolygonRows.scale]
    linarith only [hb.1, hm.momentum]
  have hd := (PhysicalPolygonScale.height_derivative hm hlarge).deriv
  unfold energyWeight jacobian slope
  rw [hd]

theorem energyWeight_measurable {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s)
    {U : Set Shape41} (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch)
    {oddAt : Shape41 → Bool} (ho : Measurable oddAt) {density : Shape41 → ℝ} (hd : Measurable density) :
    Measurable (energyWeight s U oddAt density) := by
  have ht := PhysicalPolygonRows.chartScale_measurable hw hU hp ho
  exact ENNReal.measurable_ofReal.comp (((hd.comp (by unfold Row.shape; fun_prop)).mul
    (ht.pow_const 44)).div (slope_measurable ht))

private theorem energyDomain_at_low {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41}
    {oddAt : Shape41 → Bool} {odd : Bool} {b : Base} {ζ : ℝ} (h : (b, ζ) ∈ energyDomain s U oddAt odd) :
    (b, reserve s / 2) ∈ energyDomain s U oddAt odd :=
  ⟨h.1, ⟨le_rfl, h.2.1.1.trans h.2.1.2⟩, h.2.2⟩

private theorem fibre_image {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} (odd : Bool) (b : Base) :
    (fun t : ℝ => energyRead (b,t)) '' {t | (b,t) ∈ scaleDomain s U oddAt odd} =
      {ζ | (b,ζ) ∈ energyDomain s U oddAt odd} := by
  ext ζ
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht.1
  · intro hζ
    have ha : row (b,ζ) ∈ domain s U oddAt odd := hζ
    have hm := PhysicalPolygonRows.margins hw hp ha
    let t := PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape (row (b,ζ)).shape) (row (b,ζ))
    have he : energyRead (b,t) = ζ := by
      have h := (PhysicalPolygonScale.scale_spec hm).2
      change height (PhysicalPolygonMirror.shape b.2.2.1) (row (b,ζ)) t = ζ - ‖b.2.2.2‖ at h
      change height (PhysicalPolygonMirror.shape b.2.2.1) (row (b,ζ)) t + ‖b.2.2.2‖ = ζ
      rw [h, sub_add_cancel]
    refine ⟨t, ⟨?_, ?_⟩, he⟩
    · change (b, energyRead (b,t)) ∈ energyDomain s U oddAt odd
      rw [he]
      exact hζ
    · change PhysicalPolygonScale.energy (row (b,reserve s / 2)) / 2 ≤ t
      have hζlow : reserve s / 2 ≤ ζ := ha.2.1.1
      have hb := (PhysicalPolygonScale.scale_bounds hm).1
      have hP := hm.momentum
      change ζ - ‖b.2.2.2‖ - ‖b.2.1 - b.2.2.2‖ ≤ t at hb
      change ‖b.2.1 - b.2.2.2‖ ≤ (ζ - ‖b.2.2.2‖) / 2 at hP
      change (reserve s / 2 - ‖b.2.2.2‖) / 2 ≤ t
      linarith only [hb, hP, hζlow]

/-- The full product energy Jacobian, before inserting the signed
orientation push-forward and independently of the base law. -/
theorem map_scale_rows {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch)
    {oddAt : Shape41 → Bool} (ho : Measurable oddAt) {density : Shape41 → ℝ} (hd : Measurable density)
    (μ : Measure Base) (odd : Bool) :
    Measure.map (fun p : Base × ℝ => (p.1, energyRead p))
      (((μ.prod volume).restrict (scaleDomain s U oddAt odd)).withDensity
        (fun p => ENNReal.ofReal (density p.1.2.2.1 * p.2^44))) =
      ((μ.prod volume).restrict (energyDomain s U oddAt odd)).withDensity
        (fun p => energyWeight s U oddAt density (row p)) := by
  have hD := scaleDomain_measurable (s := s) hU ho odd
  have hE := energyDomain_measurable (s := s) hU ho odd
  apply PhysicalPolygonFibreMeasure.map_product μ volume volume hD hE energyRead_measurable
    (ENNReal.measurable_ofReal.comp ((hd.comp (by fun_prop)).mul (measurable_snd.pow_const 44)))
    ((energyWeight_measurable hw hU hp ho hd).comp rowEquiv.measurable)
  intro b
  let S := {t | (b,t) ∈ scaleDomain s U oddAt odd}
  let T := {ζ | (b,ζ) ∈ energyDomain s U oddAt odd}
  let a := row (b,reserve s / 2)
  let y := PhysicalPolygonMirror.shape a.shape
  have himg : (fun t => energyRead (b,t)) '' S = T := fibre_image hw hp odd b
  by_cases hT : T.Nonempty
  · obtain ⟨ζ, hζ⟩ := hT
    have ha : a ∈ domain s U oddAt odd := energyDomain_at_low hζ
    have hm := PhysicalPolygonRows.margins hw hp ha
    have hS : MeasurableSet S := hD.preimage (measurable_const.prodMk measurable_id)
    have hlarge : S ⊆ Ici (PhysicalPolygonScale.energy a / 2) := fun _ h => h.2
    have hrow : ∀ t ∈ S, PhysicalPolygonScale.Margins y (rowAtEnergy a (rowEnergy y a t))
        patchMargin patchMargin := fun t h =>
      PhysicalPolygonRows.margins hw hp (show row (b, energyRead (b,t)) ∈ domain s U oddAt odd from h.1)
    let w (t : ℝ) := ENNReal.ofReal (density a.shape * t^44)
    let v (e : ℝ) := ENNReal.ofReal (density a.shape *
      PhysicalPolygonRadialJacobian.solvedScale y a e ^ 44 /
      deriv (height y (rowAtEnergy a e)) (PhysicalPolygonRadialJacobian.solvedScale y a e))
    change (fun t => rowEnergy y a t) '' S = T at himg
    have hmap : Measure.map (rowEnergy y a) ((volume.restrict S).withDensity w) =
        (volume.restrict T).withDensity v := by
      rw [← himg]
      exact PhysicalPolygonRadialJacobian.map_scale_to_rowEnergy hS hm hlarge hrow (density a.shape)
    change Measure.map (rowEnergy y a) ((volume.restrict S).withDensity w) =
        (volume.restrict T).withDensity (fun ζ => energyWeight s U oddAt density (row (b,ζ)))
    refine hmap.trans (withDensity_congr_ae (ae_restrict_of_forall_mem
      (hE.preimage (measurable_const.prodMk measurable_id)) fun ζ hζ => ?_))
    have haζ : row (b,ζ) ∈ domain s U oddAt odd := hζ
    change v ζ = energyWeight s U oddAt density (row (b,ζ))
    rw [energyWeight_eq_jacobian hw hp density haζ]
    have hsζ : chartScale s U oddAt (row (b,ζ)) = PhysicalPolygonRadialJacobian.solvedScale y a ζ :=
      PhysicalPolygonRows.chartScale_eq haζ
    unfold jacobian
    rw [hsζ]
    rfl
  · have hT0 : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    have hS0 : S = ∅ := Set.image_eq_empty.mp (himg.trans hT0)
    change Measure.map _ ((volume.restrict S).withDensity _) = (volume.restrict T).withDensity _
    simp [hS0, hT0]

end QG.Scalar.Microscopic.PhysicalPolygonRowMeasure
