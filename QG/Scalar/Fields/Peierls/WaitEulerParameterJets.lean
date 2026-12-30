import QG.Scalar.Fields.Peierls.WaitParameterDerivative
import QG.Scalar.Geometry.Spacetime.MetricDifferential

/-! The finite coordinate derivatives in the Euler equation preserve equality
of the initial field and its first parameter derivative. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel

private abbrev Param := ℝ × Four

/-- Smooth local families with equal initial fields and equal parameter derivatives. -/
structure SameParameterTangent (O : Set Param) (F G : Param → ℝ) : Prop where
  left : ContDiffOn ℝ ∞ F O
  right : ContDiffOn ℝ ∞ G O
  base : ∀ q, (0,q) ∈ O → F (0,q) = G (0,q)
  rate : ∀ q, (0,q) ∈ O → ∃ d : ℝ,
    HasDerivAt (fun t => F (t,q)) d 0 ∧ HasDerivAt (fun t => G (t,q)) d 0

namespace SameParameterTangent

variable {O : Set Param} {F G P Q : Param → ℝ}

private theorem const (a : ℝ) : SameParameterTangent O (fun _ => a) (fun _ => a) :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ => rfl,
    fun _ _ => ⟨0, hasDerivAt_const _ _, hasDerivAt_const _ _⟩⟩

private theorem add (h : SameParameterTangent O F G) (k : SameParameterTangent O P Q) :
    SameParameterTangent O (fun x => F x + P x) (fun x => G x + Q x) := by
  refine ⟨h.left.add k.left, h.right.add k.right, fun q hq => by rw [h.base q hq,k.base q hq], ?_⟩
  intro q hq
  obtain ⟨f,hf,hg⟩ := h.rate q hq
  obtain ⟨p,hp,hq'⟩ := k.rate q hq
  exact ⟨f + p,hf.fun_add hp,hg.fun_add hq'⟩

private theorem sub (h : SameParameterTangent O F G) (k : SameParameterTangent O P Q) :
    SameParameterTangent O (fun x => F x - P x) (fun x => G x - Q x) := by
  refine ⟨h.left.sub k.left, h.right.sub k.right, fun q hq => by rw [h.base q hq,k.base q hq], ?_⟩
  intro q hq
  obtain ⟨f,hf,hg⟩ := h.rate q hq
  obtain ⟨p,hp,hq'⟩ := k.rate q hq
  exact ⟨f - p,hf.fun_sub hp,hg.fun_sub hq'⟩

private theorem mul (h : SameParameterTangent O F G) (k : SameParameterTangent O P Q) :
    SameParameterTangent O (fun x => F x * P x) (fun x => G x * Q x) := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, fun q hq => by rw [h.base q hq,k.base q hq], ?_⟩
  intro q hq
  obtain ⟨f,hf,hg⟩ := h.rate q hq
  obtain ⟨p,hp,hq'⟩ := k.rate q hq
  refine ⟨f * P (0,q) + F (0,q) * p,hf.fun_mul hp,?_⟩
  rw [h.base q hq,k.base q hq]
  exact hg.fun_mul hq'

private theorem div_const (h : SameParameterTangent O F G) (a : ℝ) :
    SameParameterTangent O (fun x => F x / a) (fun x => G x / a) := by
  simpa only [div_eq_mul_inv] using h.mul (const (O := O) a⁻¹)

private theorem inv (h : SameParameterTangent O F G)
    (hF : ∀ x ∈ O, F x ≠ 0) (hG : ∀ x ∈ O, G x ≠ 0) :
    SameParameterTangent O (fun x => (F x)⁻¹) (fun x => (G x)⁻¹) := by
  refine ⟨h.left.inv hF, h.right.inv hG, fun q hq => by rw [h.base q hq], ?_⟩
  intro q hq
  obtain ⟨d,hf,hg⟩ := h.rate q hq
  refine ⟨_,hf.fun_inv (hF (0,q) hq),?_⟩
  simpa only [h.base q hq] using hg.fun_inv (hG (0,q) hq)

private theorem sum {ι : Type*} {s : Finset ι} {f g : ι → Param → ℝ}
    (h : ∀ i ∈ s, SameParameterTangent O (f i) (g i)) :
    SameParameterTangent O (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  refine ⟨ContDiffOn.sum (fun i hi => (h i hi).left),
    ContDiffOn.sum (fun i hi => (h i hi).right),
    fun q hq => Finset.sum_congr rfl fun i hi => (h i hi).base q hq,?_⟩
  intro q hq
  classical
  choose d hf hg using fun i : s => (h i i.property).rate q hq
  let D (i : ι) : ℝ := if hi : i ∈ s then d ⟨i,hi⟩ else 0
  refine ⟨∑ i ∈ s, D i, HasDerivAt.fun_sum fun i hi => ?_, HasDerivAt.fun_sum fun i hi => ?_⟩
  · simpa only [D, dite_eq_left hi] using hf ⟨i,hi⟩
  · simpa only [D, dite_eq_left hi] using hg ⟨i,hi⟩

private theorem prod {ι : Type*} {s : Finset ι} {f g : ι → Param → ℝ}
    (h : ∀ i ∈ s, SameParameterTangent O (f i) (g i)) :
    SameParameterTangent O (fun x => ∏ i ∈ s, f i x) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (O := O) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem coordinate_smooth (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (i : Index) :
    ContDiffOn ℝ ∞ (fun z : Param => d4 (fun q => F (z.1,q)) i z.2) O := by
  have h : ContDiffOn ℝ ∞ (fun z : Param => fderiv ℝ F z (0,unit4 i)) O :=
    (hF.fderiv_of_isOpen hO (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ),unit4 i)))
  exact h.congr fun z hz =>
    coordinate_slice_derivative ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) i

private theorem coordinate (hO : IsOpen O) (h : SameParameterTangent O F G) (i : Index) :
    SameParameterTangent O (fun z : Param => d4 (fun q => F (z.1,q)) i z.2)
      (fun z : Param => d4 (fun q => G (z.1,q)) i z.2) := by
  have hnear (q : Four) (hq : (0,q) ∈ O) : ∀ᶠ r in 𝓝 q, (0,r) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (hO.mem_nhds hq)
  refine ⟨coordinate_smooth hO h.left i, coordinate_smooth hO h.right i, ?_, ?_⟩
  · intro q hq
    have he : (fun r => F (0,r)) =ᶠ[𝓝 q] fun r => G (0,r) :=
      (hnear q hq).mono h.base
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) he.fderiv_eq
  · intro q hq
    let D (r : Four) := deriv (fun t => F (t,r)) 0
    have hlocal : ∀ᶠ r in 𝓝 q,
        HasDerivAt (fun t => F (t,r)) (D r) 0 ∧ HasDerivAt (fun t => G (t,r)) (D r) 0 := by
      filter_upwards [hnear q hq] with r hr
      obtain ⟨d,hFD,hGD⟩ := h.rate r hr
      rw [show D r = d from hFD.deriv]
      exact ⟨hFD,hGD⟩
    exact ⟨d4 D i q,
      hasDerivAt_d4_of_family ((h.left.contDiffAt (hO.mem_nhds hq)).of_le (by simp))
        (hlocal.mono fun _ hr => hr.1) i,
      hasDerivAt_d4_of_family ((h.right.contDiffAt (hO.mem_nhds hq)).of_le (by simp))
        (hlocal.mono fun _ hr => hr.2) i⟩

private theorem det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Param → Matrix ι ι ℝ} (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j)) :
    SameParameterTangent O (fun z => (A z).det) (fun z => (B z).det) := by
  simp only [Matrix.det_apply']
  exact sum fun σ _ => (const _).mul (prod fun i _ => h (σ i) i)

private theorem inv_entry {A B : Param → Tensor}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hA : ∀ z ∈ O, (A z).det ≠ 0) (hB : ∀ z ∈ O, (B z).det ≠ 0) (i j : Index) :
    SameParameterTangent O (fun z => (A z)⁻¹ i j) (fun z => (B z)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact ((det h).inv hA hB).mul ((const _).mul (det fun a b => h (j.succAbove a) (i.succAbove b)))

private theorem connection_entry (hO : IsOpen O) {A B : Param → Tensor}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hA : ∀ z ∈ O, (A z).det ≠ 0) (hB : ∀ z ∈ O, (B z).det ≠ 0) (a i j : Index) :
    SameParameterTangent O (fun z => connection (fun q => A (z.1,q)) z.2 a i j)
      (fun z => connection (fun q => B (z.1,q)) z.2 a i j) := by
  unfold connection
  exact (sum fun b _ => (inv_entry h hA hB a b).mul
    ((((h b j).coordinate hO i).add ((h b i).coordinate hO j)).sub ((h i j).coordinate hO b))).div_const 2

private theorem ricci_entry (hO : IsOpen O) {A B : Param → Tensor}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hA : ∀ z ∈ O, (A z).det ≠ 0) (hB : ∀ z ∈ O, (B z).det ≠ 0) (i j : Index) :
    SameParameterTangent O (fun z => ricci (fun q => A (z.1,q)) z.2 i j)
      (fun z => ricci (fun q => B (z.1,q)) z.2 i j) := by
  simp only [ricci, Matrix.of_apply, riemann]
  let hΓ := connection_entry hO h hA hB
  exact sum fun a _ => (((hΓ a j i).coordinate hO a).sub ((hΓ a a i).coordinate hO j)).add
    (sum fun k _ => ((hΓ a a k).mul (hΓ k j i)).sub ((hΓ a j k).mul (hΓ k a i)))

private theorem metricMul {A B C D : Param → Tensor}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (k : ∀ i j, SameParameterTangent O (fun z => C z i j) (fun z => D z i j)) (i j : Index) :
    SameParameterTangent O (fun z => (A z * C z) i j) (fun z => (B z * D z) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun a _ => (h i a).mul (k a j)

private theorem contract_entry {A B C D : Param → Tensor}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (k : ∀ i j, SameParameterTangent O (fun z => C z i j) (fun z => D z i j)) :
    SameParameterTangent O (fun z => contract (A z) (C z)) (fun z => contract (B z) (D z)) :=
  sum fun i _ => sum fun j _ => (h i j).mul (k i j)

/-- The coordinate Euler expressions depend only on the initial field and its
first parameter tangent through two coordinate derivatives. -/
theorem euler_entries {c : Constants} (hO : IsOpen O) {A B : Param → Tensor}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hF : SameParameterTangent O F G)
    (hA : ∀ z ∈ O, (A z).det ≠ 0) (hB : ∀ z ∈ O, (B z).det ≠ 0) :
    let E (A : Param → Tensor) (F : Param → ℝ) (z : Param) :=
      fieldEq c (fun q => A (z.1,q)) (fun q => F (z.1,q)) z.2
    (∀ i j, SameParameterTangent O (fun z => (E A F z).1 i j) (fun z => (E B G z).1 i j)) ∧
      SameParameterTangent O (fun z => (E A F z).2) (fun z => (E B G z).2) := by
  intro E
  have hInv := inv_entry h hA hB
  have hRic := ricci_entry hO h hA hB
  let S (F : Param → ℝ) (z : Param) : Tensor :=
    Matrix.of fun i j => d4 (fun q => F (z.1,q)) i z.2 * d4 (fun q => F (z.1,q)) j z.2
  have hS (i j : Index) : SameParameterTangent O (fun z => S F z i j) (fun z => S G z i j) :=
    ((hF.coordinate hO i).mul (hF.coordinate hO j))
  have hEin (i j : Index) :
      SameParameterTangent O (fun z => ein (fun q => A (z.1,q)) z.2 i j)
        (fun z => ein (fun q => B (z.1,q)) z.2 i j) :=
    (hRic i j).sub (((contract_entry hInv hRic).div_const 2).mul (h i j))
  have hStress (i j : Index) :
      SameParameterTangent O (fun z => stress (fun q => A (z.1,q)) (fun q => F (z.1,q)) z.2 i j)
        (fun z => stress (fun q => B (z.1,q)) (fun q => G (z.1,q)) z.2 i j) :=
    (hS i j).sub (((contract_entry hInv hS).div_const 2).mul (h i j))
  refine ⟨fun i j => metricMul (metricMul hInv (fun a b =>
    ((const (-c.gamma⁻¹)).mul (hEin a b)).add ((const (2 : ℝ)⁻¹).mul (hStress a b)))) hInv i j, ?_⟩
  change SameParameterTangent O
    (fun z => box (fun q => A (z.1,q)) (fun q => F (z.1,q)) z.2)
    (fun z => box (fun q => B (z.1,q)) (fun q => G (z.1,q)) z.2)
  unfold box
  exact sum fun i _ => sum fun j _ => (hInv i j).mul
    (((hF.coordinate hO j).coordinate hO i).sub
      (sum fun k _ => (connection_entry hO h hA hB k i j).mul (hF.coordinate hO k)))

/-- A smooth family agrees with its own parameter tangent. -/
theorem refl (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) : SameParameterTangent O F F := by
  refine ⟨hF,hF,fun _ _ => rfl,?_⟩
  intro q hq
  have hs := (hF.contDiffAt (hO.mem_nhds hq)).comp 0
    (contDiffAt_id.prodMk (contDiffAt_const (c := q)))
  have h := (hs.differentiableAt (by simp)).hasDerivAt
  exact ⟨_,h,h⟩

end SameParameterTangent

/-- Tensor valued parameter derivatives may be checked on the matrix entries. -/
theorem tensor_hasDerivAt_of_entries {F : ℝ → Tensor} {D : Tensor} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => F t i j) (D i j) s) : HasDerivAt F D s := by
  let e : (Index → Index → ℝ) ≃L[ℝ] Tensor := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hp : HasDerivAt (fun t i j => F t i j) (fun i j => D i j) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp

end QG.Scalar.Fields
