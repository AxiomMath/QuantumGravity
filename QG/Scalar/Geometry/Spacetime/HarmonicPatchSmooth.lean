import QG.Scalar.Geometry.Spacetime.HarmonicPatchChart

/-! Smoothness of the same harmonic chart and inverse on one open patch. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel

private theorem smoothInverse_of_contDiffOn_one {C : OpenPartialHomeomorph Four Four}
    (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source)
    (hI : ContDiffOn ℝ 1 C.symm C.target) (n : ℕ) : ContDiffOn ℝ n C.symm C.target := by
  intro q hq
  let p := C.symm q
  have hp : p ∈ C.source := C.map_target hq
  have hpq : C p = q := C.right_inv hq
  have hF := ((hC 1).contDiffAt (C.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hG := (hI.contDiffAt (C.open_target.mem_nhds hq)).differentiableAt one_ne_zero
  let D := fderiv ℝ C p
  let E := fderiv ℝ C.symm q
  have hleft : (C.symm : Four → Four) ∘ C =ᶠ[𝓝 p] id :=
    Filter.mem_of_superset (C.open_source.mem_nhds hp) fun x hx => C.left_inv hx
  have hright : (C : Four → Four) ∘ C.symm =ᶠ[𝓝 q] id :=
    Filter.mem_of_superset (C.open_target.mem_nhds hq) fun x hx => C.right_inv hx
  have hED : E.comp D = ContinuousLinearMap.id ℝ Four := by
    have hG' : HasFDerivAt C.symm E (C p) := hpq.symm ▸ hG.hasFDerivAt
    exact (hG'.comp p hF.hasFDerivAt).fderiv.symm.trans (hleft.fderiv_eq.trans fderiv_id)
  have hDE : D.comp E = ContinuousLinearMap.id ℝ Four :=
    (hF.hasFDerivAt.comp q hG.hasFDerivAt).fderiv.symm.trans (hright.fderiv_eq.trans fderiv_id)
  let J : Four ≃L[ℝ] Four :=
    { toLinearEquiv :=
        { D.toLinearMap with
          invFun := E
          left_inv := DFunLike.congr_fun hED
          right_inv := DFunLike.congr_fun hDE }
      continuous_toFun := D.continuous
      continuous_invFun := E.continuous }
  exact (C.contDiffAt_symm (f₀' := J) hq hF.hasFDerivAt
    ((hC n).contDiffAt (C.open_source.mem_nhds hp))).contDiffWithinAt

/-- One chart made from four smooth supplied waves is smooth to all orders in
both directions. The prescribed normal derivatives fix its inverse first jet. -/
theorem exists_smooth_ADM_coordinate_chart {X : Index → Function4} {χ : Space3 → Space3}
    {U : Set Four} (hU : IsOpen U) {O : Set Space3} (hO : IsOpen O)
    {t : ℝ} {r : Space3} (hr : r ∈ O) (hp : (t,r) ∈ U)
    (hX : ∀ i (n : ℕ), ContDiffOn ℝ n (X i) U) (L : Space3 ≃L[ℝ] Space3)
    (hχ : HasFDerivAt χ (L : Space3 →L[ℝ] Space3) r)
    (hs : ∀ x ∈ O, coordinateMap X (t,x) = (0,χ x))
    {N : ℝ} (hN : 0 < N) (V : Space3)
    (hn : ∀ i, fderiv ℝ (X i) (t,r) (admUnitNormal N V) = at4 (1,0) i) :
    ∃ C : OpenPartialHomeomorph Four Four,
      (t,r) ∈ C.source ∧ C.source ⊆ U ∧ (C : Four → Four) = coordinateMap X ∧
      (∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target) ∧
      C.symm (0,χ r) = (t,r) ∧
      HasFDerivAt C.symm ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) (0,χ r) := by
  have hMap (n : ℕ) : ContDiffOn ℝ n (coordinateMap X) U := coordinateMap_contDiffOn fun i => hX i n
  obtain ⟨C, hpC, hsub, hEq, _, hInv, hYX, hD⟩ := exists_ADM_coordinate_chart hU hO hr hp
    (n := 1) (by decide) (hMap 1) L hχ hs hN V
    (coordinateMap_fderiv_normal
      (fun i => ((hX i 1).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) hn)
  have hC (n : ℕ) : ContDiffOn ℝ n C C.source := hEq.symm ▸ (hMap n).mono hsub
  exact ⟨C, hpC, hsub, hEq, fun n => ⟨hC n, smoothInverse_of_contDiffOn_one hC hInv n⟩, hYX, hD⟩

end QG.Scalar.Geometry
