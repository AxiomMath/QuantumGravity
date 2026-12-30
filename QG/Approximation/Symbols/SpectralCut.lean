import QG.Approximation.Symbols.Window

/-! Smooth truncation in angular frequency on the real scalar and tensor spaces. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Geometry

def band (R : ℝ) : Test →L[ℝ] Test :=
  synthesize.comp ((windowMap R⁻¹).comp analyze)

theorem band_analyze (R : ℝ) (u : Test) :
    analyze (band R u) = windowMap R⁻¹ (analyze u) := by
  refine analyze_synthesize (u := windowMap R⁻¹ (analyze u)) ?_
  intro k
  rw [window_apply, window_apply, taper_even, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, analyze_reality]

theorem band_deriv (R : ℝ) (j : Axis) (u : Test) :
    testD j (band R u) = band R (testD j u) := by
  apply analyze_injective
  ext k
  rw [analyze_deriv, band_analyze, band_analyze, window_apply,
    window_apply, analyze_deriv, Complex.real_smul, Complex.real_smul]
  ring

theorem band_limit (u : Test) : Tendsto (fun R => band R u) atTop (𝓝 u) := by
  have ht := (synthesize.continuous.tendsto _).comp (window_limit (analyze u))
  rw [synthesize_analyze] at ht
  exact ht

def bandTT (R : ℝ) (u : TT) : TT :=
  ⟨fun a b => band R (u.val a b), Submodule.subset_span (by
    refine ⟨fun a b => congrArg _ ((tt_spec u).1 a b), fun x => ?_, fun k x => ?_⟩
    · rw [← sum_apply, ← map_sum, tt_trace, map_zero]
      rfl
    · have he : ∑ j, testD j (band R (u.val j k)) = 0 := by
        simp_rw [band_deriv]
        rw [← map_sum, tt_div, map_zero]
      exact (sum_apply _ _ x).symm.trans (congrArg (fun f : Test => f x) he))⟩

theorem bandTT_limit (u : TT) : Tendsto (fun R => bandTT R u) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => band_limit (u.val i j)

def spectrum (i : Component) : Slice →L[ℝ] SpectrumTest :=
  ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) • (analyze.comp (component i))

theorem spectrum_apply (i : Component) (v : Slice) (k : Space3) :
    spectrum i v k = transform (component i v) k := by
  rw [transform_analyze]
  rfl

theorem band_spectrum {v w : Slice} {R : ℝ} (i : Component)
    (h : component i w = band R (component i v)) (k : Space3) :
    spectrum i w k = taper R⁻¹ k • spectrum i v k := by
  rw [spectrum_apply, spectrum_apply, h, transform_analyze, transform_analyze,
    band_analyze, window_apply, Complex.real_smul, Complex.real_smul]
  ring

def compactSpectrum (R : ℝ) (v : Slice) : Prop :=
  ∀ i k, R ≤ ‖k‖ → spectrum i v k = 0

theorem band_support {v w : Slice} {R : ℝ} (hR : 0 < R)
    (h : ∀ i, component i w = band R (component i v)) :
    compactSpectrum (2 * R) w := by
  intro i k hk
  rw [band_spectrum i (h i), taper_outside hR hk, zero_smul]

theorem band_tensor (R : ℝ) (u : TT) (i : Component) :
    component i (tensorSlot (bandTT R u)) = band R (component i (tensorSlot u)) := by
  rcases i with _ | ⟨a,b⟩
  · exact (map_zero (band R)).symm
  · rfl

theorem band_scalar (R : ℝ) (u : Test) (i : Component) :
    component i (scalarSlot (band R u)) = band R (component i (scalarSlot u)) := by
  rcases i with _ | ⟨a,b⟩
  · rfl
  · exact (map_zero (band R)).symm

end QG.Approximation
