import QG.Scalar.Geometry.Dirichlet.MixedBracket
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A compact test absorbs the cutoff of the other multiplier in the
mixed bracket. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology ContDiff
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity QG.Scalar.Geometry

set_option maxHeartbeats 700000

private theorem partialD_congr_local {f g : Function3} {x : Space3} (h : f =ᶠ[𝓝 x] g)
    (i : Axis) : partialD f i =ᶠ[𝓝 x] partialD g i :=
  h.fderiv (𝕜 := ℝ) |>.mono fun _ hy => congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) hy

/-- The local generator uses only the spatial germs of its multipliers. -/
theorem generator_congr_germ {c : Constants} {z : Fields} {p : Potentials}
    {m n : Function3} {X Y : Vector3} {x : Space3} (hm : m =ᶠ[𝓝 x] n)
    (hX : ∀ i, X i =ᶠ[𝓝 x] Y i) : generator c z p m X x = generator c z p n Y x := by
  have hm0 := hm.eq_of_nhds
  have hX0 (i : Axis) := (hX i).eq_of_nhds
  have hd (i : Axis) := (partialD_congr_local hm i).eq_of_nhds
  have hdd (i j : Axis) := (partialD_congr_local (partialD_congr_local hm i) j).eq_of_nhds
  have hDX (i j : Axis) := (partialD_congr_local (hX i) j).eq_of_nhds
  have hU (i : Axis) : scalarFlow (z.metric c p) z m X i =ᶠ[𝓝 x]
      scalarFlow (z.metric c p) z n Y i := by
    filter_upwards [hm, hX i] with y hy hxy
    simp only [scalarFlow, hy, hxy]
  have hDU (i : Axis) := (partialD_congr_local (hU i) i).eq_of_nhds
  have hh : CurvatureChange.hessian (z.metric c p) m x =
      CurvatureChange.hessian (z.metric c p) n x := by
    ext i j
    simp only [CurvatureChange.hessian, Matrix.of_apply, covHess, hd, hdd]
  have hs : stress c z p m x = stress c z p n x := by
    simp only [stress, CurvatureChange.load, hh, hm0]
  have hL : metricLie (z.metric c p) X x = metricLie (z.metric c p) Y x := by
    ext i j
    simp only [metricLie, Matrix.of_apply, lieMetric, hX0, hDX]
  have hP : momentumLie (z.momentum c p) X x = momentumLie (z.momentum c p) Y x := by
    ext i j
    simp only [momentumLie, Matrix.of_apply, hX0, hDX]
  simp only [generator, hm0, hL, hP, hs, hX0, divergence, hDU]

private theorem zero_generator (c : Constants) (z : Fields) (p : Potentials) (x : Space3) :
    generator c z p 0 0 x = ⟨0, 0, 0, 0⟩ := by
  have hg (h : Metric3) : metricLie h 0 x = 0 := by ext i j; simp [metricLie, lieMetric]
  have hP (P : Metric3) : momentumLie P 0 x = 0 := by ext i j; simp [momentumLie]
  have hs : stress c z p 0 x = 0 := by
    have hH : CurvatureChange.hessian (z.metric c p) 0 x = 0 := by
      ext i j
      simp [CurvatureChange.hessian, covHess]
    ext i j
    simp [stress, CurvatureChange.load, hH, raised, dot3]
  have hf : scalarFlow (z.metric c p) z 0 0 = 0 := by funext i y; simp [scalarFlow]
  simp [generator, hg, hP, hs, hf, divergence]

private theorem compact_cutoff {K : Set Space3} (hK : IsCompact K) :
    ∃ χ : Function3, ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Space3)).mp hK.isBounded
  let q := max r 1
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let χ : ContDiffBump (0 : Space3) := ⟨q,q+1,hq,by linarith⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x hx =>
    χ.eventuallyEq_one_of_mem_ball (Metric.ball_subset_ball (le_max_left _ _) (hr hx))⟩

private theorem pairing_flip (A B : Direction) : pairing A B = -pairing B A := by
  simp only [pairing, dot3_comm A.metric B.momentum, dot3_comm A.momentum B.metric]
  ring

/-- A compact lapse test has zero mixed bracket on the ADM constraint
surface even when the generating shift is not compact. -/
theorem mixed_lapse_test_zero {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (he : z.AdmEquations c p)
    (hh : MatSmooth 3 (z.metric c p)) (hP : MatSmooth 2 (z.momentum c p))
    (hφ : ContDiff ℝ 3 z.phi) {m : Function3} (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i)) :
    (∫ x, pairing (generator c z p m 0 x) (generator c z p 0 X x)) = 0 := by
  obtain ⟨χ,hχ,hχK,hnear⟩ := compact_cutoff hmK
  let Y : Vector3 := fun i x => χ x * X i x
  have hY (i : Axis) : ContDiff ℝ 3 (Y i) := hχ.mul (hX i)
  have hYK (i : Axis) : HasCompactSupport (Y i) := hχK.mul_right
  have hz := mixed_bracket_integral H hh hP hφ hm hmK hY hYK
  simp only [(he _).1, mul_zero, integral_zero, neg_zero] at hz
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans hz
  by_cases hx : x ∈ tsupport m
  · have he (i : Axis) : X i =ᶠ[𝓝 x] Y i := by
      filter_upwards [hnear x hx] with y hy
      have ht : χ y = 1 := hy
      simp [Y, ht]
    rw [generator_congr_germ Filter.EventuallyEq.rfl he]
  · have h := generator_congr_germ (c := c) (z := z) (p := p) (X := 0) (Y := 0)
      (notMem_tsupport_iff_eventuallyEq.mp hx) (fun _ => Filter.EventuallyEq.rfl)
    simp [h, zero_generator, pairing, dot3]

/-- A compact shift test has zero mixed bracket on the ADM constraint
surface even when the generating lapse is not compact. -/
theorem mixed_shift_test_zero {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (he : z.AdmEquations c p)
    (hh : MatSmooth 3 (z.metric c p)) (hP : MatSmooth 2 (z.momentum c p))
    (hφ : ContDiff ℝ 3 z.phi) {n : Function3} (hn : ContDiff ℝ 3 n)
    {V : Vector3} (hV : ∀ i, ContDiff ℝ 3 (V i)) (hVK : ∀ i, HasCompactSupport (V i)) :
    (∫ x, pairing (generator c z p 0 V x) (generator c z p n 0 x)) = 0 := by
  let K := ⋃ i, tsupport (V i)
  have hK : IsCompact K := isCompact_iUnion hVK
  obtain ⟨χ,hχ,hχK,hnear⟩ := compact_cutoff hK
  let m : Function3 := fun x => χ x * n x
  have hm : ContDiff ℝ 3 m := hχ.mul hn
  have hmK : HasCompactSupport m := hχK.mul_right
  have hz := mixed_bracket_integral H hh hP hφ hm hmK hV hVK
  simp only [(he _).1, mul_zero, integral_zero, neg_zero] at hz
  have hflip : (∫ x, pairing (generator c z p 0 V x) (generator c z p m 0 x)) = 0 := by
    calc
      _ = ∫ x, -pairing (generator c z p m 0 x) (generator c z p 0 V x) :=
        integral_congr_ae (.of_forall fun _ => pairing_flip _ _)
      _ = 0 := by rw [integral_neg, hz, neg_zero]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans hflip
  by_cases hx : x ∈ K
  · have h : n =ᶠ[𝓝 x] m := by
      filter_upwards [hnear x hx] with y hy
      have ht : χ y = 1 := hy
      simp [m, ht]
    rw [generator_congr_germ (X := 0) (Y := 0) h (fun _ => Filter.EventuallyEq.rfl)]
  · have h (i : Axis) : V i =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩))
    have he := generator_congr_germ (c := c) (z := z) (p := p) (Y := 0)
      (Filter.EventuallyEq.rfl (f := (0 : Function3))) h
    simp [he, zero_generator, pairing, dot3]

end QG.Geometry.Hamiltonian
