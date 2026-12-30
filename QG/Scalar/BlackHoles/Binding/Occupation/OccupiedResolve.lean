import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Reconstruction of the supported Bochner fibre by the two installed axes. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Witness
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.OccupiedResolve

open MovingReleaseFibre (extension extension_onPair extension_orthogonal)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {H U K D L U' K' : Hilbert}

private theorem extension_pair_comp (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) (t : H.E) (u : U.E) :
    extension J S read (J.pair t u) = (pairWith S t).compLpL 2 μ (read u) :=
  Lp.ext ((extension_onPair J S read t u).trans
    ((pairWith S t).coeFn_compLpL (read u)).symm)

private theorem mask_indicatorConst {Z E : Set Y} (hZ : MeasurableSet Z)
    (hE : MeasurableSet E) (hfin : μ E < ∞) (z : L.E) :
    mask hZ (indicatorConstLp 2 hE hfin.ne z) =
      indicatorConstLp 2 (hZ.inter hE) ((measure_mono inter_subset_right).trans_lt hfin).ne z := by
  apply Lp.ext
  filter_upwards [mask_ae hZ (indicatorConstLp 2 hE hfin.ne z),
    indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfin.ne) (c := z),
    indicatorConstLp_coeFn (p := 2) (hs := hZ.inter hE)
      (hμs := ((measure_mono inter_subset_right).trans_lt hfin).ne) (c := z)]
    with e h₁ h₂ h₃
  rw [h₁, h₃]
  by_cases heZ : e ∈ Z <;> by_cases heE : e ∈ E <;> simp [heZ, heE, h₂]

/-- Completeness of the orthogonal complementary reads on a measurable set
gives exact reconstruction by their extended adjoints on its supported fibre. -/
theorem reconstruct (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) (J' : Split H U' K')
    (read' : U'.E →ₗᵢ[ℂ] Lp D.E 2 μ) {Z : Set Y} (hZ : MeasurableSet Z)
    (apart : ∀ u u', ⟪read u, read' u'⟫_ℂ = 0)
    (full : ∀ d : Lp D.E 2 μ, (∀ᵐ e ∂μ, d e ≠ 0 → e ∈ Z) →
      ∃ u u', read u + read' u' = d)
    (w : Lp L.E 2 μ) (hw : ∀ᵐ e ∂μ, w e ≠ 0 → e ∈ Z) :
    (extension J S read).toContinuousLinearMap
        ((extension J S read).toContinuousLinearMap.adjoint w) +
      (extension J' S read').toContinuousLinearMap
        ((extension J' S read').toContinuousLinearMap.adjoint w) = w := by
  let V := (extension J S read).toContinuousLinearMap
  let V' := (extension J' S read').toContinuousLinearMap
  let Q := V.comp V.adjoint + V'.comp V'.adjoint
  have horth (v : K.E) (v' : K'.E) : ⟪V v, V' v'⟫_ℂ = 0 :=
    extension_orthogonal J J' S read read' apart v v'
  have hcross (v' : K'.E) : V.adjoint (V' v') = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [V.adjoint_inner_right, inner_zero_right, horth]
  have hcross' (v : K.E) : V'.adjoint (V v) = 0 := by
    apply ext_inner_left ℂ
    intro v'
    rw [V'.adjoint_inner_right, inner_zero_right, ← inner_conj_symm, horth, map_zero]
  have hleft (v : K.E) : Q (V v) = V v := by
    change V (V.adjoint (V v)) + V' (V'.adjoint (V v)) = V v
    have hv : V.adjoint (V v) = v := by
      apply ext_inner_left ℂ
      intro u
      rw [V.adjoint_inner_right]
      exact (extension J S read).inner_map_map u v
    rw [hv, hcross', map_zero, add_zero]
  have hright (v' : K'.E) : Q (V' v') = V' v' := by
    change V (V.adjoint (V' v')) + V' (V'.adjoint (V' v')) = V' v'
    have hv' : V'.adjoint (V' v') = v' := by
      apply ext_inner_left ℂ
      intro u'
      rw [V'.adjoint_inner_right]
      exact (extension J' S read').inner_map_map u' v'
    rw [hv', hcross, map_zero, zero_add]
  have hIndicator {E : Set Y} (hE : MeasurableSet E) (hfin : μ E ≠ ∞)
      (hsub : E ⊆ Z) (z : L.E) : Q (indicatorConstLp 2 hE hfin z) = indicatorConstLp 2 hE hfin z := by
    let A := indicatorMap (E := L.E) hE hfin
    let F := (Q - 1).comp A
    have hspan : Submodule.span ℂ {z | ∃ d t, z = S.pair d t} ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d, t, rfl⟩
      let i := indicatorConstLp 2 hE hfin d
      have hi : ∀ᵐ e ∂μ, i e ≠ 0 → e ∈ Z := by
        filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hE) (hμs := hfin) (c := d)]
          with e he hne
        exact hsub (by_contra fun hn => hne (he hn))
      obtain ⟨u, u', hu⟩ := full i hi
      let B := (pairWith S t).compLpL 2 μ
      have hBi : B i = A (S.pair d t) := by
        apply Lp.ext
        filter_upwards [(pairWith S t).coeFn_compLpL i,
          indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfin) (c := d),
          indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfin) (c := S.pair d t)]
          with e h₁ h₂ h₃
        change B i e = (pairWith S t) (i e) at h₁
        change A (S.pair d t) e = E.indicator (fun _ => S.pair d t) e at h₃
        rw [h₁, h₂, h₃]
        by_cases he : e ∈ E
        · simpa only [indicator_of_mem he] using
            (show (pairWith S t) d = S.pair d t from rfl)
        · simp only [indicator_of_notMem he, map_zero]
      have hp : V (J.pair t u) + V' (J'.pair t u') = A (S.pair d t) := by
        change extension J S read (J.pair t u) + extension J' S read' (J'.pair t u') = _
        rw [extension_pair_comp, extension_pair_comp]
        change B (read u) + B (read' u') = A (S.pair d t)
        rw [← map_add, hu, hBi]
      change Q (A (S.pair d t)) - A (S.pair d t) = 0
      rw [← hp, map_add, hleft, hright, sub_self]
    have hz : z ∈ F.ker := closure_minimal hspan F.isClosed_ker (S.full z)
    exact sub_eq_zero.mp hz
  have hmasked : ∀ v : Lp L.E 2 μ, Q (mask hZ v) = mask hZ v := by
    refine Lp.induction (by simp) (fun v => Q (mask hZ v) = mask hZ v) ?_ ?_ ?_
    · intro z E hE hfin
      rw [Lp.simpleFunc.coe_indicatorConst, mask_indicatorConst hZ hE hfin]
      exact hIndicator (hZ.inter hE) _ inter_subset_left z
    · intro v v' hv hv' _ h₁ h₂
      rw [map_add, map_add, h₁, h₂]
    · exact isClosed_eq (Q.continuous.comp (mask hZ).continuous) (mask hZ).continuous
  have hmask : mask hZ w = w := by
    apply Lp.ext
    filter_upwards [mask_ae hZ w, hw] with e he hsup
    by_cases h : e ∈ Z
    · rw [he, indicator_of_mem h]
    · rw [he, indicator_of_notMem h]
      exact (by_contra fun hne => h (hsup hne) : w e = 0).symm
  change Q w = w
  simpa only [hmask] using hmasked w

end QG.Scalar.Binding.OccupiedResolve
