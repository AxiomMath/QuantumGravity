import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowJacobian

/-! The canonical cut has one dimensionless characteristic at every mesh
and radius. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private slitVelocity slitFlow_unique from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry
open private apertureVelocity from QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture

/-- Exact conjugacy of the two canonical slits by spatial and time
dilation. The reference radius can be fixed before the entire tower. -/
theorem drivenAperture_flow_scale {d d' : Mesh} {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R') (hgap : gap d R ≤ bandwidth R)
    (hgap' : gap d' R' ≤ bandwidth R') (b x : ℝ) :
    let l := Lw d R
    let l' := Lw d' R'
    (drivenAperture d hR hgap).G b x =
      (l / l') * (drivenAperture d' hR' hgap').G ((l' / l) * b) ((l' / l) * x) := by
  let l := Lw d R
  let l' := Lw d' R'
  let a := drivenAperture d hR hgap
  let a' := drivenAperture d' hR' hgap'
  let y := (l' / l) * x
  let g := fun s => (l / l') * a'.G ((l' / l) * s) y
  have hl : 0 < l := Real.rpow_pos_of_pos hR _
  have hl' : 0 < l' := Real.rpow_pos_of_pos hR' _
  have hv (z : ℝ) : slitVelocity a z = apertureVelocity (z / l) := rfl
  have hv' (z : ℝ) : slitVelocity a' z = apertureVelocity (z / l') := rfl
  have hd (s : ℝ) : HasDerivAt g (slitVelocity a (g s)) s := by
    have hs : HasDerivAt (fun s => (l' / l) * s) (l' / l) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (l' / l)
    have ht : HasDerivAt (fun τ => a'.G τ y)
        (slitVelocity a' (a'.G ((l' / l) * s) y)) ((l' / l) * s) :=
      (a'.flow y).2 _
    have h := (ht.comp s hs).const_mul (l / l')
    apply h.congr_deriv
    change l / l' * (slitVelocity a' (a'.G ((l' / l) * s) y) * (l' / l)) = slitVelocity a (g s)
    have he (w : ℝ) : l / l' * w / l = w / l' := by
      field_simp [hl.ne', hl'.ne']
    rw [hv, hv']
    dsimp only [g]
    rw [he]
    field_simp [hl.ne', hl'.ne']
  have h0 : a.G 0 x = g 0 := by
    rw [(a.flow x).1]
    simp only [g, mul_zero, (a'.flow y).1, y]
    field_simp [hl.ne', hl'.ne']
  exact congrFun (slitFlow_unique a hR (fun s => (a.flow x).2 s) hd h0) b

end QG.Scalar.Records
