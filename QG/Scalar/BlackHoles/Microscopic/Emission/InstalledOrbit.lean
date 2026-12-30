import QG.Canonical.BlackHoles.ClockChart

/-! The exact stopped-to-final change of representation and the strong sum
of the corresponding placed columns. The norm loss is exactly the omitted
part of the full clock projection. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {f : Factors x}

theorem stopped_occupied_inverse (v : x.H.E) :
    f.stopped (f.occupied.symm (IdleLaw.lateInput f v)) = v := by
  simp only [IdleLaw.lateInput, Factors.stopped, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply]

/-- Exact relative map on the entire field, in the actual order of the
installed factors. -/
theorem stopped_to_final (hJ : x.J = f.finalMap) (v : x.H.E) :
    x.J.symm (f.stopped v) =
      f.emission.symm (f.occupied.symm (f.clockRotation (f.occupied v))) := by
  apply x.J.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hJ]
  simp only [Factors.stopped, Factors.finalMap, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

variable {w : Field x} {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
    {T : Canonical.BH.IdleLaw.Table B}

/-- Push the strong clock decomposition through the final identification.
The unprojected residual remains a single norm on the actual input. -/
theorem installed_component_sum
    (D : Canonical.BH.IdleLaw.Placement Y T) {u a : x.H.E}
    (h : HasSum (fun j => D.Q j (IdleLaw.lateInput f u)) a) :
    HasSum
      (fun j => f.occupied.symm (D.cosine j (IdleLaw.lateInput f u)) +
        D.second j (D.sine j (IdleLaw.lateInput f u)))
      (x.J.symm (f.stopped (f.occupied.symm a))) ∧
    ‖u - x.J (x.J.symm (f.stopped (f.occupied.symm a)))‖ =
      ‖IdleLaw.lateInput f u - a‖ := by
  let E := ((f.occupied.symm.trans f.stopped).trans x.J.symm).toContinuousLinearEquiv
  refine ⟨(h.mapL E.toContinuousLinearMap).congr_fun (fun j => (D.assigned j _).symm), ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hv := (f.occupied.symm.trans f.stopped).dist_map (IdleLaw.lateInput f u) a
  simpa only [dist_eq_norm, LinearIsometryEquiv.trans_apply, stopped_occupied_inverse] using hv

theorem installed_orbit_components
    (D : Canonical.BH.IdleLaw.Placement Y T) (A : Canonical.BH.Occupation B)
    (i : Bool) {R : ℝ} (hR : A.first ≤ R) (t : ℝ) (v : Letters.E) {a : x.H.E}
    (h : HasSum (fun j => Canonical.BH.IdleLaw.late D A i hR j t v) a) :
    HasSum (fun j => Canonical.BH.IdleLaw.component D A i hR j t v)
        (x.J.symm (f.stopped (f.occupied.symm a))) := by
  apply ((installed_component_sum D h).1).congr_fun
  intro j
  let u := IdleLaw.lateInput f (Canonical.BH.IdleLaw.actualAt A i hR t v)
  have hq : D.Q j (D.Q j u) = D.Q j u :=
    DFunLike.congr_fun (D.late j).2 u
  change f.occupied.symm (D.cosine j (D.Q j u)) + D.second j (D.sine j (D.Q j u)) =
    f.occupied.symm (D.cosine j u) + D.second j (D.sine j u)
  rw [(D.angle j).1, (D.angle j).2]
  simp only [mul_apply_eq_comp, hq]

end QG.Scalar.Microscopic
