import QG.Scalar.Fields.SplitStress.LabSplitPair

/-! The split laboratory tensor with two independent Schwartz profiles. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.AppliedStress Fields
open QG.Geometry (testD)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

variable {c : Constants} {x : Realized c}
  (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)

def profileTensor (h : Mat3) (i j : Index) (v : fifth x) (s : ℝ) (u w : Test) : x.H.E :=
  labSplitTensor (fun k l => labSplitPair V T s (labSplitAxes c h u k) (labSplitAxes c h w l)) i j v

private def profileAxis (c : Constants) (h : Mat3) (k : Index) : Test →ₗ[ℝ] Label :=
  let zeroTT : Test →ₗ[ℝ] TT := 0
  let momentum : Test →ₗ[ℝ] Test := (-c.hbar / Real.sqrt h.det) • LinearMap.id
  let spatial (j : Axis) : Test →ₗ[ℝ] Test :=
    (-c.hbar) • ∑ i : Axis, labSplitFrame h j i • (testD i).toLinearMap
  Fin.cases ((zeroTT.prod momentum).prod 0) (fun j => (0 : Test →ₗ[ℝ] Slice).prod
    (zeroTT.prod (spatial j))) k

private theorem profileAxis_apply (c : Constants) (h : Mat3) (k : Index) (u : Test) :
    profileAxis c h k u = labSplitAxes c h u k := by
  cases k using Fin.cases <;>
    simp only [profileAxis, labSplitAxes, Fin.cases_zero, Fin.cases_succ, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply,
      ContinuousLinearMap.coe_coe]

/-- The tensor coefficients preserve real bilinearity in the two profiles. -/
theorem profileTensor_linear (h : Mat3) (i j : Index) (v : fifth x) (s : ℝ)
    (hb : ∃ B : Label →ₗ[ℝ] Label →ₗ[ℝ] x.H.E,
      ∀ z w, B z w = labSplitPair V T s z w v) :
    ∃ A : Test →ₗ[ℝ] Test →ₗ[ℝ] x.H.E, ∀ u w, A u w = profileTensor V T h i j v s u w := by
  obtain ⟨B, hB⟩ := hb
  let entry (k l : Index) : Test →ₗ[ℝ] Test →ₗ[ℝ] x.H.E :=
    { toFun := fun u => (B (profileAxis c h k u)).comp (profileAxis c h l)
      map_add' := fun u w => LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun t u => LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hEntry (k l : Index) (u w : Test) :
      entry k l u w = labSplitPair V T s (labSplitAxes c h u k) (labSplitAxes c h w l) v := by
    change B (profileAxis c h k u) (profileAxis c h l w) = _
    rw [profileAxis_apply, profileAxis_apply, hB]
  let trace := ∑ k : Axis, entry k.succ k.succ
  refine ⟨Fin.cases (Fin.cases ((1 / 2 : ℝ) • (entry 0 0 + trace)) (fun k => entry 0 k.succ))
    (fun k => Fin.cases (entry 0 k.succ)
      (fun l => entry k.succ l.succ + (kr k l / 2) • (entry 0 0 - trace))) i j, ?_⟩
  intro u w
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [profileTensor, labSplitTensor, trace, Fin.cases_zero, Fin.cases_succ,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, hEntry]

/-- The tensor varies jointly continuously in time and both Schwartz profiles. -/
theorem profileTensor_continuous {h : Mat3} (hp : h.PosDef) (i j : Index) (v : fifth x)
    (hVc : Continuous V)
    (hTc : ∀ u, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 u)) :
    Continuous (fun p : ℝ × Test × Test => profileTensor V T h i j v p.1 p.2.1 p.2.2) := by
  have hAxes (k : Index) : Continuous (fun u : Test => labSplitAxes c h u k) := by
    exact (labSplitAxes_continuousOn c k).comp_continuous
      (f := fun u : Test => (h, u)) (continuous_const.prodMk continuous_id) (fun _ => hp)
  let entry (p : ℝ × Test × Test) (k l : Index) :=
    labSplitPair V T p.1 (labSplitAxes c h p.2.1 k) (labSplitAxes c h p.2.2 l) v
  have hEntry (k l : Index) : Continuous (fun p => entry p k l) := by
    let g (p : ℝ × Test × Test) : ℝ × Label × Label :=
      (p.1, labSplitAxes c h p.2.1 k, labSplitAxes c h p.2.2 l)
    have hg : Continuous g := continuous_fst.prodMk
      (((hAxes k).comp (continuous_fst.comp continuous_snd)).prodMk
        ((hAxes l).comp (continuous_snd.comp continuous_snd)))
    change Continuous ((fun p : ℝ × Label × Label => labSplitPair V T p.1 p.2.1 p.2.2 v) ∘ g)
    exact (labSplitPair_continuous V T hVc hTc v).comp hg
  have hTrace : Continuous (fun p => ∑ k : Axis, entry p k.succ k.succ) :=
    continuous_finsetSum _ (fun k _ => hEntry k.succ k.succ)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simpa only [profileTensor, labSplitTensor, Fin.cases_zero, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.sum_apply, Pi.add_def, Pi.smul_def, entry]
        using ((hEntry 0 0).add hTrace).const_smul (1 / 2 : ℝ)
    | succ l => exact hEntry 0 l.succ
  | succ k =>
    cases j using Fin.cases with
    | zero => exact hEntry 0 k.succ
    | succ l =>
      simpa only [profileTensor, labSplitTensor, Fin.cases_succ, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, Pi.add_def, Pi.sub_def,
        Pi.smul_def, entry]
        using (hEntry k.succ l.succ).add (((hEntry 0 0).sub hTrace).const_smul (kr k l / 2))

end QG.Scalar.Measurements.Laboratory
