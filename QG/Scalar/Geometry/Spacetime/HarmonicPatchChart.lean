import QG.Scalar.Geometry.Spacetime.NormalGeodesic
import QG.Scalar.Geometry.Spacetime.GaugeConnection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The initial Jacobian of a chart with prescribed slice and unit-normal
values, and the resulting local diffeomorphism. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel Gauge

/-- Combine the four supplied coordinate functions in the actual spacetime
model. The wave equations can be imposed on the functions componentwise. -/
def coordinateMap (X : Index → Function4) : Four → Four :=
  fun p => ∑ i, X i p • unit4 i

private theorem coordinate_unit (i j : Index) : coordinate i (unit4 j) = if i = j then 1 else 0 := by
  simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply]
    using congrFun (congrFun matrixOf_id i) j

@[simp] theorem coordinateMap_at4 (X : Index → Function4) (p : Four) (i : Index) :
    at4 (coordinateMap X p) i = X i p := by
  rw [← coordinate_apply, coordinateMap, map_sum]
  simp only [map_smul, smul_eq_mul, coordinate_unit, mul_ite, mul_one, mul_zero]
  simp

/-- Componentwise smoothness of the four supplied waves is smoothness of the
actual coordinate map on their common open patch. -/
theorem coordinateMap_contDiffOn {U : Set Four} {n : ℕ∞ω} {X : Index → Function4}
    (h : ∀ i, ContDiffOn ℝ n (X i) U) : ContDiffOn ℝ n (coordinateMap X) U :=
  ContDiffOn.sum fun i _ => (h i).smul contDiffOn_const

/-- Componentwise normal derivatives assemble to the normal derivative of the
coordinate map. -/
theorem coordinateMap_fderiv_normal {X : Index → Function4} {p v w : Four}
    (hX : ∀ i, DifferentiableAt ℝ (X i) p)
    (hn : ∀ i, fderiv ℝ (X i) p v = at4 w i) :
    fderiv ℝ (coordinateMap X) p v = w := by
  have hd (i : Index) : HasFDerivAt (fun q => X i q • unit4 i)
      ((fderiv ℝ (X i) p).smulRight (unit4 i)) p := (hX i).hasFDerivAt.smul_const _
  rw [show fderiv ℝ (coordinateMap X) p =
      ∑ i, (fderiv ℝ (X i) p).smulRight (unit4 i) from (HasFDerivAt.fun_sum (fun i _ => hd i)).fderiv]
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, hn, unit_expansion]

/-- The prescribed chart sends the future unit normal to the first coordinate
vector and uses the given invertible spatial differential on the slice. -/
def admSliceJacobian (N : ℝ) (hN : 0 < N) (V : Space3) (L : Space3 ≃L[ℝ] Space3) :
    Four ≃L[ℝ] Four :=
  (LinearEquiv.smulOfNeZero ℝ ℝ N hN.ne').toContinuousLinearEquiv.skewProd L
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (L V))

@[simp] theorem admSliceJacobian_apply (N : ℝ) (hN : 0 < N) (V : Space3)
    (L : Space3 ≃L[ℝ] Space3) (v : Four) :
    admSliceJacobian N hN V L v = (N * v.1, L (v.2 + v.1 • V)) := by
  simp only [admSliceJacobian, ContinuousLinearEquiv.skewProd_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
  rfl

private theorem tangent_fderiv_of_slice {X : Four → Four} {χ : Space3 → Space3}
    {O : Set Space3} (hO : IsOpen O) {t : ℝ} {r : Space3} (hr : r ∈ O)
    (hX : DifferentiableAt ℝ X (t,r)) (hχ : DifferentiableAt ℝ χ r)
    (hs : ∀ x ∈ O, X (t,x) = (0,χ x)) (v : Space3) :
    fderiv ℝ X (t,r) (0,v) = (0, fderiv ℝ χ r v) := by
  let J : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hinc (t : ℝ) (s : Space3) : HasFDerivAt (fun q : Space3 => (t,q)) J s := by
    exact (hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)
  have he : X ∘ (fun q : Space3 => (t,q)) =ᶠ[𝓝 r] (fun q : Space3 => (0,q)) ∘ χ :=
    Filter.mem_of_superset (hO.mem_nhds hr) fun q hq => hs q hq
  have hd := (hX.hasFDerivAt.comp r (hinc t r)).fderiv.symm.trans
    (he.fderiv_eq.trans ((hinc 0 (χ r)).comp r hχ.hasFDerivAt).fderiv)
  exact DFunLike.congr_fun hd v

/-- The ADM initial data of the four coordinates identify their invertible
Fréchet derivative, including the lapse and shift factors. -/
theorem hasFDerivAt_ADM_coordinateMap {X : Four → Four} {χ : Space3 → Space3}
    {O : Set Space3} (hO : IsOpen O) {t : ℝ} {r : Space3} (hr : r ∈ O)
    (hX : DifferentiableAt ℝ X (t,r)) (L : Space3 ≃L[ℝ] Space3)
    (hχ : HasFDerivAt χ (L : Space3 →L[ℝ] Space3) r)
    (hs : ∀ x ∈ O, X (t,x) = (0,χ x))
    {N : ℝ} (hN : 0 < N) (V : Space3)
    (hn : fderiv ℝ X (t,r) (admUnitNormal N V) = (1,0)) :
    HasFDerivAt X (admSliceJacobian N hN V L : Four →L[ℝ] Four) (t,r) := by
  convert hX.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro v
  let w := v.2 + v.1 • V
  have he : v = (N * v.1) • admUnitNormal N V + (0,w) := by
    have hNinv : N * v.1 * N⁻¹ = v.1 := by
      rw [mul_comm N v.1, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]
    apply Prod.ext
    · change v.1 = N * v.1 * N⁻¹ + 0
      rw [hNinv, add_zero]
    · change v.2 = (N * v.1) • -(N⁻¹ • V) + (v.2 + v.1 • V)
      rw [smul_neg, smul_smul, hNinv]
      abel
  have ht := tangent_fderiv_of_slice hO hr hX hχ.differentiableAt hs w
  rw [hχ.fderiv] at ht
  change admSliceJacobian N hN V L v = fderiv ℝ X (t,r) v
  calc
    _ = (N * v.1) • ((1,0) : Four) + (0,L w) := by
      simp [w, smul_eq_mul]
    _ = fderiv ℝ X (t,r) ((N * v.1) • admUnitNormal N V + (0,w)) := by
      simp only [map_add, map_smul, hn, ht]
      rfl
    _ = _ := congrArg _ he.symm

/-- A map with the prescribed ordered ADM initial coordinate jets is a
smooth local diffeomorphism, with an explicitly determined inverse derivative. -/
theorem exists_ADM_coordinate_chart {X : Four → Four} {χ : Space3 → Space3}
    {U : Set Four} (hU : IsOpen U) {O : Set Space3} (hO : IsOpen O)
    {t : ℝ} {r : Space3} (hr : r ∈ O) (hp : (t,r) ∈ U) {n : ℕ} (hn₀ : 0 < n)
    (hX : ContDiffOn ℝ n X U) (L : Space3 ≃L[ℝ] Space3)
    (hχ : HasFDerivAt χ (L : Space3 →L[ℝ] Space3) r)
    (hs : ∀ x ∈ O, X (t,x) = (0,χ x))
    {N : ℝ} (hN : 0 < N) (V : Space3)
    (hn : fderiv ℝ X (t,r) (admUnitNormal N V) = (1,0)) :
    ∃ C : OpenPartialHomeomorph Four Four,
      (t,r) ∈ C.source ∧ C.source ⊆ U ∧ (C : Four → Four) = X ∧
      ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target ∧
      C.symm (0,χ r) = (t,r) ∧
      HasFDerivAt C.symm ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) (0,χ r) := by
  let p : Four := (t,r)
  let q : Four := (0,χ r)
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hAt := (hX p hp).contDiffAt (hU.mem_nhds hp)
  have hD := hasFDerivAt_ADM_coordinateMap hO hr (hAt.differentiableAt hn') L hχ hs hN V hn
  let C := hAt.toOpenPartialHomeomorph X hD hn'
  have hpC : p ∈ C.source := hAt.mem_toOpenPartialHomeomorph_source hD hn'
  have hqeq : C p = q := hs r hr
  have hxq : X p = q := hs r hr
  have hinv : C.symm q = p := by rw [← hqeq, C.left_inv hpC]
  have hqC : q ∈ C.target := hqeq ▸ C.map_source hpC
  have hi : ContDiffAt ℝ n C.symm q := hxq ▸ hAt.to_localInverse hD hn'
  have hd' := (hAt.hasStrictFDerivAt' hD hn').to_localInverse.hasFDerivAt
  have hd : HasFDerivAt C.symm ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) q :=
    hxq ▸ hd'
  obtain ⟨T, hTo, hqT, hT⟩ := hi.contDiffOn' le_rfl (by simp)
  let C' := (C.restrOpen U hU).symm.restrOpen T hTo |>.symm
  have hqC' : q ∈ C'.target := ⟨⟨hqC, show C.symm q ∈ U by rw [hinv]; exact hp⟩,hqT⟩
  have hpC' : p ∈ C'.source := by
    have hh := C'.map_target hqC'
    change C.symm q ∈ C'.source at hh
    rwa [hinv] at hh
  have hS : C'.source ⊆ U := fun _ hx => hx.1.2
  exact ⟨C', hpC', hS, rfl, hX.mono hS,
    hT.mono (fun _ h => ⟨Or.inr (mem_univ _), h.2⟩), hinv, hd⟩

end QG.Scalar.Geometry
