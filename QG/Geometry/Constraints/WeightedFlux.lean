import QG.Geometry.Constraints.WeightedCharges

/-! Surface ADM and momentum fluxes of completed transverse-traceless data. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology

namespace QG.Geometry

open ScalarModel

private theorem weighted_metric_smooth {s : ℕ} (Z : FreeData s) (p : Unknown s)
    (c : Constants) (i j : Axis) :
    ContDiff ℝ 2 (fun x => (readData Z).metric c (readPotential p) x i j) :=
  ((contDiff_const.add (readPotential_smooth p).1).mul contDiff_const).add
    (contDiff_const.mul ((sobValue_smooth _ _ (Z.1.1 i j)).of_le (by simp)))

private theorem weighted_momentum_smooth {s : ℕ} (Z : FreeData s) (p : Unknown s)
    (c : Constants) (i j : Axis) :
    ContDiff ℝ 1 (fun x => (readData Z).momentum c (readPotential p) x i j) := by
  have hP : ContDiff ℝ 1 ((readData Z).p i j) :=
    (sobValue_smooth _ _ (Z.2.1 i j)).of_le (by simp)
  have hY (i j : Axis) : ContDiff ℝ 1 (partialD ((readPotential p).Y j) i) :=
    partialD_smooth (m := 1) ((readPotential_smooth p).2 j) i
  simp only [Fields.momentum, Matrix.of_apply, div_eq_mul_inv]
  exact (((hP.mul contDiff_const).add (hY i j)).add (hY j i)).sub
    (contDiff_const.mul (ContDiff.sum fun k _ => hY k k))

theorem weighted_adm_surface {s : ℕ} {Z : FreeData s} {p : Unknown s} (c : Constants)
    (htt : (readData Z).IsTT) (hu : Integrable (grad2 (readPotential p).u)) :
    Tendsto (fun r => surfaceFlux (admVector ((readData Z).metric c (readPotential p))) r / c.gamma)
      atTop (𝓝 (adm c (readPotential p))) := by
  let z := readData Z
  let w := readPotential p
  let h := z.metric c w
  have hw : ContDiff ℝ 2 w.u := (readPotential_smooth p).1
  have hEntry (i j a : Axis) (x : Space3) : entryD h a i j x =
      kr i j * partialD w.u a x + c.kappa * partialD (z.q i j) a x := by
    have hq : DifferentiableAt ℝ (z.q i j) x :=
      (sobValue_smooth _ _ (Z.1.1 i j)).differentiable (by simp) x
    have hu' := hw.differentiable (by simp) x
    have hU := (hu'.const_add 1).mul_const (kr i j)
    simp only [entryD, h, Fields.metric, Matrix.of_apply, partialD,
      fderiv_fun_add hU (hq.const_mul _), fderiv_mul_const (hu'.const_add 1),
      fderiv_const_mul hq, fderiv_const_add, _root_.add_apply, _root_.smul_apply]
    simp
  have hSum (i : Axis) (x : Space3) : (∑ j, entryD h j i j x) = partialD w.u i x := by
    have hq : (∑ j, partialD (z.q i j) j x) = 0 := by
      have hSym (j : Axis) : z.q i j = z.q j i := htt.1.symm i j
      simp only [hSym]
      exact htt.1.div i x
    simp [hEntry, Finset.sum_add_distrib, ← Finset.mul_sum, hq, kr, ite_mul]
  have hTrace : (fun x => ∑ i, h x i i) = fun x => 3 * (1 + w.u x) := by
    funext x
    have hDiag : (∑ i, z.q i i x) = 0 := htt.1.trace x
    simp [h, Fields.metric, kr, Finset.sum_add_distrib, ← Finset.mul_sum, hDiag, Axis]
    ring
  have hConst (i : Axis) : partialD (fun x => 1 + w.u x) i = partialD w.u i := by
    funext x
    simp only [partialD, fderiv_const_add]
  have hVector (i : Axis) : admVector h i = fun x => -2 * partialD w.u i x := by
    funext x
    change (∑ j, entryD h j i j x) - partialD (fun y => ∑ j, h y j j) i x = _
    rw [hSum, hTrace, partialD_scale, hConst]
    ring
  have hSmooth (i : Axis) : ContDiff ℝ 1 (admVector h i) := by
    rw [hVector i]
    exact contDiff_const.mul (partialD_smooth (m := 1) hw i)
  have hd : divergence (admVector h) = fun x => -2 * grad2 w.u x := by
    funext x
    simp only [divergence, hVector, partialD_scale, grad2, Finset.mul_sum]
  have hi : Integrable (divergence (admVector h)) := by
    rw [hd]
    exact hu.const_mul _
  have ht := (surface_limit hSmooth hi).div_const c.gamma
  rw [hd, integral_const_mul, mul_div_right_comm] at ht
  exact ht

theorem weighted_charge {s : ℕ} {Z : FreeData s} {p : Unknown s} {c : Constants}
    (htt : (readData Z).IsTT) (hc : (readData Z).Constraints c (readPotential p))
    (i : Axis) (x : Space3) :
    let z := readData Z
    let w := readPotential p
    2 * divergence (momentumVector (z.metric c w) (z.momentum c w) i) x = z.charge c w i x := by
  intro z w
  let h := z.metric c w
  let P := z.momentum c w
  have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hLow : (h x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := (hc x).1.1
  have hPos : (h x).PosDef := by simpa only [sub_add_cancel] using hLow.add hI
  have hUnit : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hPos.det_pos.ne'
  have hSym (k l : Axis) : P x k l = P x l k := by
    have hk : kr k l = kr l k := by simp [kr, eq_comm]
    have hSymm : z.p k l = z.p l k := htt.2.symm k l
    simp only [P, Fields.momentum, Matrix.of_apply, hSymm, hk]
    ring
  have hh (k l : Axis) : DifferentiableAt ℝ (fun y => h y k l) x :=
    (weighted_metric_smooth Z p c k l).differentiable (by simp) x
  have hP (k l : Axis) : DifferentiableAt ℝ (fun y => P y k l) x :=
    (weighted_momentum_smooth Z p c k l).differentiable one_ne_zero x
  change 2 * divergence (momentumVector h P i) x = z.charge c w i x
  rw [momentumVector_div hUnit hSym hh hP i]
  have hConstraint : -2 * (∑ j, h x i j * (∑ k, (entryD P k j k x +
      ∑ l, gamma3 h x j k l * P x k l))) + z.pi x * partialD z.phi i x = 0 := (hc x).2.2 i
  change 2 * _ = z.pi x * partialD z.phi i x + ∑ k, ∑ l, P x k l * entryD h i k l x
  linear_combination -hConstraint

theorem weighted_momentum_surface {s : ℕ} {Z : FreeData s} {p : Unknown s} {c : Constants}
    (htt : (readData Z).IsTT) (hc : (readData Z).Constraints c (readPotential p)) (i : Axis)
    (hi : Integrable ((readData Z).charge c (readPotential p) i))
    (he : (∫ x, (readData Z).charge c (readPotential p) i x) = -(readData Z).momentum3 i) :
    Tendsto (fun r => -2 * surfaceFlux
      (momentumVector ((readData Z).metric c (readPotential p))
        ((readData Z).momentum c (readPotential p)) i) r)
      atTop (𝓝 ((readData Z).momentum3 i)) := by
  let z := readData Z
  let w := readPotential p
  let V := momentumVector (z.metric c w) (z.momentum c w) i
  have hV (k : Axis) : ContDiff ℝ 1 (V k) := ContDiff.sum fun j _ =>
    ((weighted_metric_smooth Z p c i j).of_le (by decide)).mul (weighted_momentum_smooth Z p c j k)
  have hd : divergence V = fun x => z.charge c w i x / 2 := by
    funext x
    exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by
      rw [mul_comm]
      exact weighted_charge htt hc i x)
  have hInt : Integrable (divergence V) := by rw [hd]; exact hi.div_const 2
  have hLimit : (-2 : ℝ) * (∫ x, divergence V x) = z.momentum3 i := by
    rw [hd, integral_div, he]
    ring
  simpa only [hLimit] using (surface_limit hV hInt).const_mul (-2)

end QG.Geometry
