import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMeasureTransport

/-! Before reading the energy, recover the original radius parameter
from the actual momenta on the two geometric patches. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (spinFrame)
open QG.ScalarModel.BH.IdleLaw (Shape41 reserve Order)
open QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalPolygonParameter

open PhysicalPolygonMirror (pairedPatch shape mirror unsigned signed isMirror)
open PhysicalPolygonRowMeasure (Base row base energyRead energyDomain scaleDomain)
open PhysicalPolygonMeasureTransport (scaleMomenta withScalar_scaleMomenta)
open PhysicalPolygonRows (Windows domain chartScale)
open private centered_closed complete_centered from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRows

/-- Geometric coordinate domain before selecting the momentum, energy
and odd/even windows. -/
def geometry (U : Set Shape41) : Set (Base × ℝ) :=
  {p | spinFrame p.1.1 ∧ p.1.2.2.1 ∈ pairedPatch U ∧ 0 < p.2}

/-- The geometric reader preserves total and scalar momentum and reads
frame, signed shape and radius from the fifteen free centred TT legs. -/
def read (a : CarrierMomenta) : Base × ℝ :=
  let z := PhysicalPolygonCentre.withScalar a
  let k := Fin.snoc z.1.2 (-∑ j, z.1.2 j)
  let x := PhysicalPolygonFrame.read k
  ((x.1, z.1.1, signed x.2.1 x.2.2.2, z.2), x.2.2.1)

theorem read_scaleMomenta {U : Set Shape41} (hp : U ⊆ PhysicalPolygonMirror.positivePatch)
    {p : Base × ℝ} (h : p ∈ geometry U) : read (scaleMomenta p) = p := by
  let k := PhysicalPolygonFrame.centered p.1.1 p.2 (shape p.1.2.2.1)
  have hclosed : ∑ j, k j = 0 := centered_closed _ _ (PhysicalPolygonMirror.shape_closed _)
  have hg : spinFrame p.1.1 := h.1
  have ht : 0 < p.2 := h.2.2
  have hpatch := PhysicalPolygonMirror.unsigned_mem (fun z hz => (hp hz).2) h.2.1
  have hk : PhysicalPolygonFrame.read k =
      (p.1.1, isMirror p.1.2.2.1, p.2, unsigned p.1.2.2.1) :=
    PhysicalPolygonFrame.read_shape hg ht _ (hp hpatch).1
  unfold read
  rw [withScalar_scaleMomenta p]
  dsimp only
  have hc : Fin.snoc (fun j : Fin 15 => k j.castSucc) (-∑ j : Fin 15, k j.castSucc) = k :=
    complete_centered hclosed
  rw [show Fin.snoc (fun j : Fin 15 => p.2 • rotate (row p).frame (shape (row p).shape j.castSucc))
      (-∑ j : Fin 15, p.2 • rotate (row p).frame (shape (row p).shape j.castSucc)) = k from hc, hk]
  simp only [PhysicalPolygonMirror.signed_unsigned]
  rfl

theorem scaleMomenta_injOn {U : Set Shape41} (hp : U ⊆ PhysicalPolygonMirror.positivePatch) :
    InjOn scaleMomenta (geometry U) :=
  (show LeftInvOn read scaleMomenta (geometry U) from fun _ h => read_scaleMomenta hp h).injOn

private theorem scaleDomain_geometry {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} {odd : Bool} :
    scaleDomain s U oddAt odd ⊆ geometry U := by
  intro p h
  let a := row (p.1, energyRead p)
  have ha : a ∈ domain s U oddAt odd := h.1
  have hlo : row (p.1, reserve s / 2) ∈ domain s U oddAt odd :=
    ⟨ha.1, ⟨le_rfl, ha.2.1.1.trans ha.2.1.2⟩, ha.2.2⟩
  have hP := (PhysicalPolygonRows.margins hw hp hlo).energyPos
  exact ⟨ha.1, ha.2.2.2.1, (half_pos hP).trans_le h.2⟩

/-- A physical row belongs to the exact monotone scale branch under its
solved positive scale. -/
theorem row_parameter_mem {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} {odd : Bool}
    {a : Row} (ha : a ∈ domain s U oddAt odd) :
    (base a, chartScale s U oddAt a) ∈ scaleDomain s U oddAt odd := by
  have hm := PhysicalPolygonRows.margins hw hp ha
  have he := (PhysicalPolygonScale.scale_spec hm).2
  have hr : energyRead (base a, chartScale s U oddAt a) = a.energy := by
    change height (shape a.shape) a (chartScale s U oddAt a) + ‖a.scalar‖ = a.energy
    rw [PhysicalPolygonRows.chartScale_eq ha, PhysicalPolygonRows.scale, he]
    exact sub_add_cancel _ _
  refine ⟨?_, ?_⟩
  · change row (base a, energyRead (base a, chartScale s U oddAt a)) ∈ domain s U oddAt odd
    rw [hr]
    exact ha
  · have hb := (PhysicalPolygonScale.scale_bounds hm).1
    have hP := hm.momentum
    have hE : reserve s / 2 ≤ a.energy := ha.2.1.1
    change (reserve s / 2 - ‖a.scalar‖) / 2 ≤ chartScale s U oddAt a
    rw [PhysicalPolygonRows.chartScale_eq ha, PhysicalPolygonRows.scale]
    unfold PhysicalPolygonScale.energy at hb hP
    linarith only [hb, hP, hE]

/-- The radial and Cartesian restrictions agree exactly on the signed
geometric patch. This removes all finite physical windows from the
unrestricted orientation disintegration. -/
theorem scaleDomain_eq {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) (oddAt : Shape41 → Bool) (odd : Bool) :
    scaleDomain s U oddAt odd = geometry U ∩ scaleMomenta ⁻¹'
      (coordinates shape (chartScale s U oddAt) '' domain s U oddAt odd) := by
  ext p
  constructor
  · intro h
    refine ⟨scaleDomain_geometry hw hp h, row (p.1, energyRead p), h.1, ?_⟩
    exact PhysicalPolygonMeasureTransport.scaleMomenta_eq_coordinates hw hp h
  · rintro ⟨hp', a, ha, he⟩
    have h := row_parameter_mem hw hp ha
    have hq := scaleDomain_geometry hw hp h
    have hM : scaleMomenta (base a, chartScale s U oddAt a) = scaleMomenta p := he
    exact (scaleMomenta_injOn hp hq hp' hM) ▸ h

end QG.Scalar.Microscopic.PhysicalPolygonParameter
