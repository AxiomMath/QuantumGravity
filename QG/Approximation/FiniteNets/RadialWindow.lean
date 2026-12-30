import QG.Approximation.Symbols.SpectralCut

/-! An arbitrary smooth radial window on real slices. Its multiplier commutes with derivatives in the TT constraint. -/

noncomputable section
open Set Filter SchwartzMap
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Geometry

def radialMap (a : ContDiffBump (0:Space3)) : SpectrumTest →L[ℝ] SpectrumTest :=
  smulLeftCLM ℂ (fun k => a k)

theorem radialMap_apply (a : ContDiffBump (0:Space3)) (u : SpectrumTest) (k : Space3) :
    radialMap a u k = a k • u k :=
  smulLeftCLM_apply_apply (a.hasCompactSupport.hasTemperateGrowth a.contDiff) _ _

def radialTest (a : ContDiffBump (0:Space3)) : Test →L[ℝ] Test :=
  synthesize.comp ((radialMap a).comp analyze)

theorem analyze_radial (a : ContDiffBump (0:Space3)) (u : Test) :
    analyze (radialTest a u) = radialMap a (analyze u) := by
  refine analyze_synthesize (u := radialMap a (analyze u)) ?_
  intro k
  rw [radialMap_apply, radialMap_apply,a.neg,Complex.real_smul,Complex.real_smul,
    map_mul,Complex.conj_ofReal,analyze_reality]

theorem radial_diff (a : ContDiffBump (0:Space3)) (j : Axis) (u : Test) :
    testD j (radialTest a u) = radialTest a (testD j u) := by
  apply analyze_injective
  ext k
  rw [analyze_deriv,analyze_radial,analyze_radial,radialMap_apply,
    radialMap_apply,analyze_deriv,Complex.real_smul,Complex.real_smul]
  ring

def radialTT (a : ContDiffBump (0:Space3)) (u : TT) : TT :=
  ⟨fun i j => radialTest a (u.val i j),Submodule.subset_span (by
    refine ⟨fun i j => congrArg _ ((tt_spec u).1 i j),fun x => ?_,fun k x => ?_⟩
    · rw [← sum_apply,← map_sum,tt_trace,map_zero]
      rfl
    have he : ∑ j, testD j (radialTest a (u.val j k)) = 0 := by
      simp_rw [radial_diff]
      rw [← map_sum,tt_div,map_zero]
    exact (sum_apply _ _ x).symm.trans (congrArg (fun f : Test => f x) he))⟩

def radialSlice (a : ContDiffBump (0:Space3)) (u : Slice) : Slice :=
  (radialTT a u.1,radialTest a u.2)

theorem radial_spectrum (a : ContDiffBump (0:Space3)) (u : Slice) (i : Component) (k : Space3) :
    spectrum i (radialSlice a u) k = a k • spectrum i u k := by
  have h : component i (radialSlice a u) = radialTest a (component i u) := by
    cases i with
    | none => rfl
    | some t => cases t; rfl
  rw [spectrum_apply,spectrum_apply,h,transform_analyze,transform_analyze,analyze_radial,
    radialMap_apply,Complex.real_smul,Complex.real_smul]
  ring

end QG.Approximation
