import QG.Geometry.Constraints.GaugeExpression
import QG.Geometry.Constraints.TranslateEquations

/-! Flat gauge operators and their linearity in lapse and shift. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

private theorem deriv_const (r : ℝ) (i : Axis) : partialD (fun _ => r) i = 0 := by
  funext x
  simp [partialD]

private theorem deriv_smul (r : ℝ) (f : Function3) (i : Axis) :
    partialD (r • f) i = r • partialD f i := partialD_scale r f i

private theorem deriv_one_add (f : Function3) (i : Axis) :
    partialD (1 + f) i = partialD f i := by
  funext x
  change partialD (fun y => 1 + f y) i x = _
  simp only [partialD, fderiv_const_add]

private theorem kr_sum (i : Axis) (f : Axis → ℝ) : (∑ j, kr i j * f j) = f i := by
  simp [kr, ite_mul, eq_comm (a := i)]

private theorem identity_entry (i j : Axis) : (1 : Mat3) i j = kr i j := by
  rw [Matrix.one_apply, kr]

private theorem flat_connection (a i j : Axis) : (fun x => gamma3 (fun _ => 1) x a i j) = 0 := by
  funext x
  simp [gamma3, deriv_const]

private theorem ricci_identity (i j : Axis) (x : Space3) : ricci3 (fun _ => 1) x i j = 0 := by
  simp [ricci3, congrFun (flat_connection _ _ _), deriv_const]

private theorem flat_lapse (c : Constants) (n : Function3) (i : Axis) (x : Space3) :
    lapsePrincipal c (fun _ => 1) n i x = (grad2 n x - partialD (partialD n i) i x) / c.gamma := by
  simp only [lapsePrincipal, inv_one, det_one, Real.sqrt_one, covHess, congrFun (flat_connection _ _ _),
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, identity_entry,
    show kr i i = 1 by simp [kr], one_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, kr_sum, grad2]
  ring

theorem gauge_flat (c : Constants) {s : ℕ} (u : Unknown s) :
    let n := (readPotential u).u
    let V := (readPotential u).Y
    let z := readData (0 : FreeData s)
    let p := readPotential (0 : Unknown s)
    gaugeTrace c z p n V = (fun x => -2 / c.gamma * grad2 n x) ∧
      gaugeShift c z p n V = vectorLap V := by
  intro n V z p
  have hh : z.metric c p = fun _ => 1 := by
    funext x
    ext i j
    simp [z, p, readData, readPotential, Fields.metric, Matrix.one_apply, kr]
  have hP : z.momentum c p = 0 := by
    funext x
    ext i j
    simp [z, p, readData, readPotential, Fields.momentum]
  have hphi : z.phi = 0 := by simp [z, readData]
  have hpi : z.pi = 0 := by simp [z, readData]
  have hstress (i : Axis) (x : Space3) : unitStress c z p i x = 0 := by
    simp [unitStress, hh, hP, hphi, hpi, ricci_identity, scalar3, dot3]
  have hmomentum (i : Axis) (x : Space3) : lieMomentum 0 V i x = 0 := by
    simp [lieMomentum, entryD, deriv_const]
  have hmetric (i j : Axis) : metricRate c z p n V i j =
      fun x => partialD (V j) i x + partialD (V i) j x := by
    funext x
    have hfirst : (∑ k, kr k j * partialD (V k) i x) = partialD (V j) i x := by
      simp [kr, ite_mul]
    simp only [metricRate, normalSpeed, hP, hh, Pi.zero_apply, zero_mul,
      Matrix.zero_apply, dot3, mul_zero, Finset.sum_const_zero, zero_div, sub_zero,
      zero_add, lieMetric, entryD, deriv_const, identity_entry, Finset.sum_add_distrib,
      hfirst, kr_sum]
  have hprojection (i j : Axis) :
      (fun y => metricRate c z p n V i j y - kr i j * (∑ k, metricRate c z p n V k k y) / 3) =
        longitudinal V i j := by
    funext x
    simp only [hmetric, longitudinal, divergence, Finset.sum_add_distrib]
    ring
  constructor
  · funext x
    simp only [gaugeTrace, hP, hh, hmomentum, hstress, mul_zero, zero_add, zero_sub, flat_lapse,
      Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← show grad2 n x = ∑ i, partialD (partialD n i) i x from rfl]
    ring
  · funext i x
    simp only [gaugeShift, hprojection]
    exact longitudinal_div (readPotential_smooth u).2 i x

private def projectRate (B : Axis → Axis → Function3) (i j : Axis) : Function3 :=
  fun x => B i j x - kr i j * (∑ k, B k k x) / 3

private theorem projectRate_diff {B : Axis → Axis → Function3}
    (hB : ∀ i j, Differentiable ℝ (B i j)) (i j : Axis) :
    Differentiable ℝ (projectRate B i j) := by
  unfold projectRate
  have ht : Differentiable ℝ (fun x => ∑ k, B k k x) :=
    Differentiable.fun_sum fun k _ => hB k k
  have hm : Differentiable ℝ (fun x => kr i j * ∑ k, B k k x) := ht.const_mul _
  simp only [div_eq_mul_inv]
  exact (hB i j).fun_sub (hm.mul_const _)

theorem gauge_scale (c : Constants) (z : Fields) (p : Potentials) (n : Function3)
    (V : Vector3) (r : ℝ) :
    gaugeTrace c z p (r • n) (r • V) = r • gaugeTrace c z p n V ∧
      gaugeShift c z p (r • n) (r • V) = r • gaugeShift c z p n V := by
  have hH {h : Metric3} (k l : Axis) (x : Space3) :
      covHess h (r • n) k l x = r * covHess h n k l x := by
    simp only [covHess, deriv_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm _ r, ← Finset.mul_sum, mul_sub]
  have hlapse (i : Axis) (x : Space3) :
      lapsePrincipal c (z.metric c p) (r • n) i x = r * lapsePrincipal c (z.metric c p) n i x := by
    simp only [lapsePrincipal, hH, mul_left_comm _ r, ← Finset.mul_sum]
  have hmomentum (i : Axis) (x : Space3) :
      lieMomentum (z.momentum c p) (r • V) i x = r * lieMomentum (z.momentum c p) V i x := by
    simp only [lieMomentum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [deriv_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hmetric (i j : Axis) : metricRate c z p (r • n) (r • V) i j =
      r • metricRate c z p n V i j := by
    funext x
    simp only [metricRate, lieMetric, deriv_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hprojection (i j : Axis) : projectRate (metricRate c z p (r • n) (r • V)) i j =
      r • projectRate (metricRate c z p n V) i j := by
    funext x
    simp only [projectRate, hmetric, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  constructor
  · funext x
    simp only [gaugeTrace, hmomentum, hlapse, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · funext i x
    change (∑ j, partialD (projectRate (metricRate c z p (r • n) (r • V)) i j) j x) =
      r * ∑ j, partialD (projectRate (metricRate c z p n V) i j) j x
    simp only [hprojection, deriv_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem gauge_unit_add (c : Constants) (z : Fields) (p : Potentials) (n : Function3)
    (V : Vector3) (hN : ∀ i j, Differentiable ℝ (normalSpeed c z p i j))
    (hB : ∀ i j, Differentiable ℝ (metricRate c z p n V i j)) :
    gaugeTrace c z p (1 + n) V = gaugeTrace c z p 1 0 + gaugeTrace c z p n V ∧
      gaugeShift c z p (1 + n) V = gaugeShift c z p 1 0 + gaugeShift c z p n V := by
  have hone (i : Axis) : partialD (1 : Function3) i = 0 := deriv_const 1 i
  have hlapse (i : Axis) (x : Space3) :
      lapsePrincipal c (z.metric c p) 1 i x = 0 := by
    simp [lapsePrincipal, covHess, hone]
  have hlapse_add (i : Axis) (x : Space3) :
      lapsePrincipal c (z.metric c p) (1 + n) i x = lapsePrincipal c (z.metric c p) n i x := by
    simp only [lapsePrincipal, covHess, deriv_one_add]
  have hmomentum (i : Axis) (x : Space3) : lieMomentum (z.momentum c p) 0 i x = 0 := by
    simp [lieMomentum]
  have hunit (i j : Axis) : metricRate c z p 1 0 i j = normalSpeed c z p i j := by
    funext x
    simp [metricRate, lieMetric]
  have hrate (i j : Axis) : metricRate c z p (1 + n) V i j =
      normalSpeed c z p i j + metricRate c z p n V i j := by
    funext x
    simp only [metricRate, Pi.add_apply, Pi.one_apply]
    ring
  have hprojection (i j : Axis) : projectRate (metricRate c z p (1 + n) V) i j =
      projectRate (normalSpeed c z p) i j + projectRate (metricRate c z p n V) i j := by
    funext x
    simp only [projectRate, hrate, Pi.add_apply, Finset.sum_add_distrib]
    ring
  have hprojection_one (i j : Axis) : projectRate (metricRate c z p 1 0) i j =
      projectRate (normalSpeed c z p) i j :=
    congrArg (fun B => projectRate B i j) (funext fun a => funext (hunit a))
  constructor
  · funext x
    simp only [gaugeTrace, hmomentum, hlapse, hlapse_add, Pi.add_apply,
      Pi.one_apply, one_mul, zero_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · funext i x
    change (∑ j, partialD (projectRate (metricRate c z p (1 + n) V) i j) j x) =
      (∑ j, partialD (projectRate (metricRate c z p 1 0) i j) j x) +
        ∑ j, partialD (projectRate (metricRate c z p n V) i j) j x
    simp only [hprojection, hprojection_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change partialD (fun y => projectRate (normalSpeed c z p) i j y +
      projectRate (metricRate c z p n V) i j y) j x = _
    simp only [partialD, fderiv_fun_add (projectRate_diff hN i j x) (projectRate_diff hB i j x),
      _root_.add_apply]

end QG.Geometry
