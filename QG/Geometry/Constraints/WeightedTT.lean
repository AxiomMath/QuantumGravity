import QG.Geometry.Constraints.FieldBounds
import QG.Geometry.Constraints.TranslateEquations

/-! The exact constraint equations for transverse-traceless weighted data. -/

noncomputable section
open scoped Matrix
namespace QG.Geometry
open ScalarModel

structure TensorTT (q : Axis → Axis → Function3) : Prop where
  symm (i j : Axis) : q i j = q j i
  trace (x : Space3) : ∑ i, q i i x = 0
  div (j : Axis) (x : Space3) : ∑ i, partialD (q i j) i x = 0

def Fields.IsTT (z : Fields) : Prop := TensorTT z.q ∧ TensorTT z.p

def Fields.Constraints (z : Fields) (c : Constants) (w : Potentials) : Prop :=
  let h := z.metric c w
  let P := z.momentum c w
  ∀ x,
    let v := Real.sqrt (h x).det
    let πs := z.pi x
    let dφ := fun i => partialD z.phi i x
    ((h x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧ ((2 : ℝ) • (1 : Mat3) - h x).PosDef) ∧
    c.gamma / v * (dot3 (P x) (h x * P x * h x) - (dot3 (h x) (P x)) ^ 2 / 2) -
      v / c.gamma * scalar3 h x + πs ^ 2 / (2 * v) +
      v / 2 * (∑ i, ∑ j, (h x)⁻¹ i j * dφ i * dφ j) = 0 ∧
    ∀ i, -2 * (∑ j, h x i j * (∑ k, (partialD (fun y => P y j k) k x +
      ∑ l, gamma3 h x j k l * P x k l))) + πs * dφ i = 0

private theorem tensorTT_test (q : TT) : TensorTT (fun i j => q.val i j) := by
  obtain ⟨hs, ht, hd⟩ := tt_spec q
  exact ⟨fun i j => congrArg (fun f : Test => (f : Function3)) (hs i j), ht, hd⟩

theorem fields_tt (z : Label) : (fields z).IsTT :=
  ⟨tensorTT_test z.1.1, tensorTT_test z.2.1⟩

theorem fields_constraints (z : Label) (c : Constants) (w : Potentials) :
    (fields z).Constraints c w ↔ Constraints c z w := Iff.rfl

variable {z : Fields} {c : Constants} {w : Potentials}

theorem fields_linear_curvature (htt : TensorTT z.q)
    (hq : ∀ i j, ContDiff ℝ 2 (z.q i j)) (hu : ContDiff ℝ 2 w.u) (x : Space3) :
    ∑ i, flatRicci (z.metric c w) i i x = -2 * grad2 w.u x := by
  have hs (i j : Axis) : ContDiff ℝ 2 (fun y => z.metric c w y i j) :=
    ((contDiff_const.add hu).mul contDiff_const).add (contDiff_const.mul (hq i j))
  have hsym (y : Space3) (i j : Axis) : z.metric c w y i j = z.metric c w y j i := by
    simp only [Fields.metric, Matrix.of_apply, kr, htt.symm i j, eq_comm (a := i) (b := j)]
  have hentry (i j a : Axis) (y : Space3) :
      entryD (z.metric c w) a i j y =
        kr i j * partialD w.u a y + c.kappa * partialD (z.q i j) a y := by
    have hd := hu.differentiable (by simp) y
    have hq' := (hq i j).differentiable (by simp) y
    have hu' := (hd.const_add 1).mul_const (kr i j)
    simp only [entryD, Fields.metric, Matrix.of_apply, partialD, fderiv_fun_add hu' (hq'.const_mul _),
      fderiv_mul_const (hd.const_add 1), fderiv_const_mul hq', fderiv_const_add, add_apply, smul_apply]
    simp
  have hdiv (j : Axis) : flatDiv (z.metric c w) j = partialD w.u j := by
    funext y
    simp [flatDiv, hentry, kr, Finset.sum_add_distrib, ← Finset.mul_sum, htt.div]
  have htrace : (fun y => ∑ i, z.metric c w y i i) = fun y => 3 * (1 + w.u y) := by
    funext y
    simp [Fields.metric, kr, Finset.sum_add_distrib, ← Finset.mul_sum, htt.trace, Axis]
    ring
  have hconst (i : Axis) : partialD (fun y => 1 + w.u y) i = partialD w.u i :=
    funext fun y => by simp only [partialD, fderiv_const_add]
  rw [flatRicci_trace hs hsym, htrace]
  simp only [grad2, hdiv, partialD_scale, hconst, ← Finset.mul_sum]
  ring

private theorem fields_divergence_momentum (htt : TensorTT z.p)
    (hp : ∀ i j, Differentiable ℝ (z.p i j)) (hY : ∀ i, ContDiff ℝ 2 (w.Y i))
    (i : Axis) (x : Space3) :
    ∑ k, entryD (z.momentum c w) k i k x = vectorLap w.Y i x := by
  have hsplit (k : Axis) : (fun y => z.momentum c w y i k) =
      fun y => c.kappa⁻¹ * z.p i k y + longitudinal w.Y i k y := by
    funext y
    simp only [Fields.momentum, Matrix.of_apply, longitudinal, divergence]
    ring
  have hentry (k : Axis) : entryD (z.momentum c w) k i k x =
      c.kappa⁻¹ * partialD (z.p i k) k x + partialD (longitudinal w.Y i k) k x := by
    rw [entryD, hsplit]
    have hd : DifferentiableAt ℝ (z.p i k) x := hp i k x
    rw [partialD, fderiv_fun_add (hd.const_mul _) (longitudinal_diff hY i k x), add_apply]
    exact congrArg (· + partialD (longitudinal w.Y i k) k x)
      (congrFun (partialD_scale _ _ _) x)
  have hdiv : (∑ k, partialD (z.p i k) k x) = 0 := by
    simpa only [htt.symm i] using htt.div i x
  simp only [hentry, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, zero_add]
  exact longitudinal_div hY i x

private theorem fields_scalar_iff (htt : TensorTT z.q)
    (hq : ∀ i j, ContDiff ℝ 2 (z.q i j)) (hu : ContDiff ℝ 2 w.u) (x : Space3) :
    z.scalarSource c w x = -grad2 w.u x ↔
      z.kinetic c w x - curvatureVolume (z.metric c w) x / c.gamma = 0 := by
  rw [Fields.scalarSource, curvatureRemainder, fields_linear_curvature htt hq hu]
  constructor <;> intro hs
  · have he : curvatureVolume (z.metric c w) x = c.gamma * z.kinetic c w x := by
      linarith only [hs]
    rw [he, mul_div_cancel_left₀ _ (gamma_pos c).ne', sub_self]
  · have he := congrArg (c.gamma * ·) hs
    rw [mul_sub, mul_zero, ← mul_div_assoc, mul_comm c.gamma (curvatureVolume (z.metric c w) x),
      mul_div_cancel_right₀ _ (gamma_pos c).ne'] at he
    linarith only [he]

private theorem fields_vector_iff (htt : TensorTT z.p)
    (hp : ∀ i j, Differentiable ℝ (z.p i j)) (hY : ∀ i, ContDiff ℝ 2 (w.Y i))
    (x : Space3) (hunit : IsUnit (z.metric c w x).det) :
    (∀ i, vectorLap w.Y i x = z.vectorSource c w i x) ↔
      ∀ i, -2 * (∑ j, z.metric c w x i j * (∑ k,
        (entryD (z.momentum c w) k j k x +
          ∑ l, gamma3 (z.metric c w) x j k l * z.momentum c w x k l))) +
        z.pi x * partialD z.phi i x = 0 := by
  let h := z.metric c w
  let P := z.momentum c w
  let D (i : Axis) := ∑ k, (entryD P k i k x + ∑ l, gamma3 h x i k l * P x k l)
  let A (i : Axis) := z.pi x * partialD z.phi i x / 2
  have hD (i : Axis) : D i = vectorLap w.Y i x + ∑ k, ∑ l, gamma3 h x i k l * P x k l := by
    simp only [D, P, Finset.sum_add_distrib, fields_divergence_momentum htt hp hY]
  have hA (i : Axis) : ((h x)⁻¹ *ᵥ A) i =
      z.pi x * (∑ j, (h x)⁻¹ i j * partialD z.phi j x) / 2 := by
    have hterm (j : Axis) : (h x)⁻¹ i j * A j =
        z.pi x * ((h x)⁻¹ i j * partialD z.phi j x) / 2 := by
      unfold A
      ring
    simp_rw [Matrix.mulVec, dotProduct, hterm, ← Finset.sum_div, ← Finset.mul_sum]
  have hupper : (∀ i, vectorLap w.Y i x = z.vectorSource c w i x) ↔ D = (h x)⁻¹ *ᵥ A := by
    constructor
    · intro hs
      funext i
      rw [hD, hA]
      have hi := hs i
      unfold Fields.vectorSource at hi
      change vectorLap w.Y i x = _ at hi
      linarith only [hi]
    · intro hs i
      have hi := congrFun hs i
      rw [hD, hA] at hi
      unfold Fields.vectorSource
      change vectorLap w.Y i x = _
      linarith only [hi]
  have hlower : (∀ i, -2 * (∑ j, h x i j * D j) + z.pi x * partialD z.phi i x = 0) ↔
      h x *ᵥ D = A := by
    constructor
    · intro hs
      funext i
      change (∑ j, h x i j * D j) = z.pi x * partialD z.phi i x / 2
      linear_combination -1/2 * hs i
    · intro hs i
      have hi := congrFun hs i
      change (∑ j, h x i j * D j) = z.pi x * partialD z.phi i x / 2 at hi
      linear_combination -2 * hi
  change (∀ i, vectorLap w.Y i x = z.vectorSource c w i x) ↔
    (∀ i, -2 * (∑ j, h x i j * D j) + z.pi x * partialD z.phi i x = 0)
  rw [hupper, hlower]
  constructor <;> intro he
  · rw [he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  · rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

theorem weighted_equations_iff {s : ℕ} {Z : FreeData s} {c : Constants} {w : Unknown s}
    (htt : (readData Z).IsTT)
    (hb : ∀ x, ((readData Z).metric c (readPotential w) x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧
      ((2 : ℝ) • (1 : Mat3) - (readData Z).metric c (readPotential w) x).PosDef) :
    Equations c (readData Z) (readPotential w) ↔ (readData Z).Constraints c (readPotential w) := by
  let z := readData Z
  let p := readPotential w
  let h := z.metric c p
  change Equations c z p ↔ z.Constraints c p
  obtain ⟨hu, hY⟩ := readPotential_smooth w
  have hq (i j : Axis) : ContDiff ℝ 2 (z.q i j) :=
    (sobValue_smooth _ _ (Z.1.1 i j)).of_le (by simp)
  have hp (i j : Axis) : Differentiable ℝ (z.p i j) :=
    (sobValue_smooth _ _ (Z.2.1 i j)).differentiable (by simp)
  have hunit (x : Space3) : IsUnit (h x).det := by
    have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hpos : (h x).PosDef := by simpa only [sub_add_cancel] using (hb x).1.add hI
    exact isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  constructor
  · intro he x
    refine ⟨hb x, ?_, (fields_vector_iff htt.2 hp hY x (hunit x)).mp (fun i => he.2 i x)⟩
    have hs := (fields_scalar_iff htt.1 hq hu x).mp (he.1 x)
    unfold Fields.kinetic curvatureVolume at hs
    linear_combination hs
  · intro hc
    refine ⟨fun x => (fields_scalar_iff htt.1 hq hu x).mpr ?_,
      fun i x => (fields_vector_iff htt.2 hp hY x (hunit x)).mpr (hc x).2.2 i⟩
    unfold Fields.kinetic curvatureVolume
    linear_combination (hc x).2.1

end QG.Geometry
