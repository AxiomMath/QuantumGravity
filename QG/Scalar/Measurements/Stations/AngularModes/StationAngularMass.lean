import QG.Scalar.Measurements.Stations.AngularModes.StationAngularBump
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularDifferentiate
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularArea
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularCompare
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRectangle

/-! Uniform solid-angle mass estimates for coefficients supported in a station tile. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A fixed smooth coefficient supported by the cutoff has a uniform squared-mass bound
for all finite angular packets, independently of their indices and phases. -/
theorem StationAngularCutoff.mass {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    {A : Function3} (hA : ContDiff ℝ ∞ A) (hS : tsupport A ⊆ tsupport T.bump) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type} [Fintype ι] {m : ι → ℕ × ℕ}, Function.Injective m →
      (∀ i, 0 < (m i).2) → ∀ θ a : ι → ℝ,
      (∫ n : Angle, (stationAngularWave A p m θ a n.val)^2 ∂solid) ≤ C * ∑ i, (a i)^2 := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Space3) 1).bddAbove_image
    (hA.continuous.pow 2).continuousOn
  let K := max 0 M
  have hK : 0 ≤ K := le_max_left _ _
  have hp : 0 < (p : ℝ) := by exact_mod_cast T.pos
  have hpref : 0 ≤ 8 * Real.pi ^ 2 / ((p : ℝ) * p) := by positivity
  refine ⟨K * (8 * Real.pi ^ 2 / ((p : ℝ) * p)), mul_nonneg hK hpref, ?_⟩
  intro ι _ m hm hm' θ a
  let f := stationAngularWave A p m θ a
  have hs : ∀ x ∈ tsupport A, x 0 ≠ 0 :=
    fun _ hx => right_ne_zero_of_mul (T.bump_chart (hS hx)).1.ne'
  have hf : ContDiff ℝ ∞ f := stationAngularWave_smooth hA hs p m θ a
  have hSupport (x : Space3) (hx : f x ≠ 0) : x ∈ tsupport T.bump := by
    apply hS
    apply subset_tsupport
    change A x ≠ 0
    intro he
    exact hx (by simp only [f, stationAngularWave, he, zero_mul])
  have hZero (n : Angle) (hn : T.d * n.val 0 ≤ 0) : (f n.val)^2 = 0 := by
    have he : f n.val = 0 := by
      by_contra hne
      exact (not_lt_of_ge hn) (T.bump_chart (hSupport n.val hne)).1
    rw [he, zero_pow two_ne_zero]
  let F (z φ : ℝ) := (f (stationAngularPoint T.d z φ))^2
  let G (z φ : ℝ) := K * (stationAngularPacket p p m θ a z φ)^2
  have hF : Continuous (Function.uncurry F) :=
    (hf.continuous.pow 2).comp (stationAngularPoint_continuous T.d)
  have hG : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G stationAngularPacket stationAngularPhase
    fun_prop
  have hCompare (z φ : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1)
      (hφ : φ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (hne : F z φ ≠ 0) :
      z ∈ Ioo (T.z - 2 * Real.pi/p) (T.z + 2 * Real.pi/p) ∧
      φ ∈ Ioo (T.φ - 2 * Real.pi/p) (T.φ + 2 * Real.pi/p) ∧ F z φ ≤ G z φ := by
    let x := stationAngularPoint T.d z φ
    let q : Space3 := WithLp.toLp 2 ![1,z,φ]
    have hq : q ∈ stationAngularDomain := ⟨zero_lt_one, hz, hφ⟩
    have hRay : stationAngularRay T.d q = x := by
      change (1 : ℝ) • x = x
      exact one_smul ℝ x
    have hCoord : stationAngularCoord x = q := hRay ▸ (stationAngularRay_coord T.sign hq).2
    have hzCoord : stationAngularCoord x 1 = z := congrArg (fun y : Space3 => y 1) hCoord
    have hφCoord : stationAngularCoord x 2 = φ := congrArg (fun y : Space3 => y 2) hCoord
    have hx : f x ≠ 0 := fun he => hne (by change (f x)^2 = 0; rw [he, zero_pow two_ne_zero])
    obtain ⟨hzWidth, hφWidth⟩ := T.width _ (T.bump_chart (hSupport x hx)).2
    rw [hzCoord] at hzWidth
    rw [hφCoord] at hφWidth
    obtain ⟨hzUpper, hzLower⟩ := abs_sub_lt_iff.mp hzWidth
    obtain ⟨hφUpper, hφLower⟩ := abs_sub_lt_iff.mp hφWidth
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · linarith only [hzLower]
    · linarith only [hzUpper]
    · linarith only [hφLower]
    · linarith only [hφUpper]
    · have hSphere : x ∈ Metric.sphere (0 : Space3) 1 :=
        mem_sphere_zero_iff_norm.mpr (stationAngularPoint_unit T.sign hz φ)
      have hBound : (A x)^2 ≤ K :=
        (hM (mem_image_of_mem (fun y => (A y)^2) hSphere)).trans (le_max_right _ _)
      change (stationAngularWave A p m θ a x)^2 ≤ K * (stationAngularPacket p p m θ a z φ)^2
      rw [stationAngularWave, hzCoord, hφCoord, mul_pow]
      exact mul_le_mul_of_nonneg_right hBound (sq_nonneg _)
  calc
    _ = ∫ z in Ioo (-1 : ℝ) 1, ∫ φ in Ioo (-(Real.pi/2)) (Real.pi/2), F z φ :=
      stationAngularArea T.sign (hf.continuous.pow 2) hZero
    _ ≤ ∫ z in Ioo (T.z - 2 * Real.pi/p) (T.z + 2 * Real.pi/p),
        ∫ φ in Ioo (T.φ - 2 * Real.pi/p) (T.φ + 2 * Real.pi/p), G z φ :=
      stationAngularCompare hF hG hCompare (fun _ _ => mul_nonneg hK (sq_nonneg _))
    _ = _ := by
      simp only [G, integral_const_mul]
      rw [stationAngularRectangle_double hp hm hm' θ a T.z T.φ]
      ring

end QG.Scalar.Measurements.Stations
