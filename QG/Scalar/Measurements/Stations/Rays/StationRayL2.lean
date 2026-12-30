import QG.Scalar.Measurements.Stations.Rays.StationCutSeparate
import QG.Scalar.Measurements.Stations.Rays.StationCutMode
import QG.Scalar.Measurements.Stations.Rays.StationCauchyTotal

/-! Simultaneous L² duality for the finite list of radial coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationCut_memLp_of_continuousOn stationCut_inner
  from QG.Scalar.Measurements.Stations.Rays.StationCutMode

private def stationRayTests (ι : Type) (d : ℝ) :
    Submodule ℝ (PiLp 2 (fun _ : ι => StationCutL2 d)) where
  carrier := {z | ∀ i, ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ tsupport v ⊆ Ioo 0 d ∧
    ⇑(z i) =ᵐ[volume.restrict (Ioo (0:ℝ) d)] v}
  zero_mem' := by
    intro i
    exact ⟨0, contDiff_zero_fun, by simp only [tsupport_zero, empty_subset],
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0:ℝ) d))⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨f, hf, hfs, hxf⟩ := hx i
    obtain ⟨g, hg, hgs, hyg⟩ := hy i
    exact ⟨f + g, hf.add hg, (tsupport_add f g).trans (union_subset hfs hgs),
      (Lp.coeFn_add (x i) (y i)).trans (hxf.add hyg)⟩
  smul_mem' := by
    intro a x hx i
    obtain ⟨f, hf, hfs, hxf⟩ := hx i
    exact ⟨a • f, hf.const_smul a, (tsupport_smul_subset_right (fun _ => a) f).trans hfs,
      (Lp.coeFn_smul a (x i)).trans (hxf.const_smul a)⟩

private theorem stationRayTests_separate {ι : Type} [Fintype ι] {d : ℝ} (hd : 0 < d)
    (y : PiLp 2 (fun _ : ι => StationCutL2 d))
    (hy : ∀ z ∈ stationRayTests ι d, ⟪y,z⟫_ℝ = 0) : y = 0 := by
  classical
  apply PiLp.ext
  intro i
  change y i = 0
  apply stationCutL2_separate
  intro φ hφ _ hs
  have hMem := stationCut_memLp_of_continuousOn hd hφ.continuous.continuousOn
  let z : PiLp 2 (fun _ : ι => StationCutL2 d) := WithLp.toLp 2 (Pi.single i (hMem.toLp φ))
  have hz : z ∈ stationRayTests ι d := by
    intro j
    by_cases hj : j = i
    · subst j
      refine ⟨φ, hφ, hs, ?_⟩
      simpa only [z, PiLp.toLp_apply, Pi.single_eq_same] using hMem.coeFn_toLp
    · refine ⟨0, contDiff_zero_fun, by simp only [tsupport_zero, empty_subset], ?_⟩
      simpa only [z, PiLp.toLp_apply, Pi.single_eq_of_ne hj] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0:ℝ) d))
  have hz0 := hy z hz
  rw [PiLp.inner_apply, Finset.sum_eq_single i] at hz0
  · rw [show z i = hMem.toLp φ by simp [z], stationCut_inner Filter.EventuallyEq.rfl hMem.coeFn_toLp] at hz0
    simpa only [mul_comm] using hz0
  · intro j _ hj
    simp only [z, Pi.single_eq_of_ne hj, inner_zero_right]
  · simp

theorem stationRayL2 {ι : Type} [Fintype ι] {d : ℝ} (hd : 0 < d)
    (g : ι → ℝ → ℝ) (hg : ∀ i, MemLp (g i) 2 (volume.restrict (Ioo (0:ℝ) d)))
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ v : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (v i) ∧ tsupport (v i) ⊆ Ioo 0 d) →
      |∑ i, ∫ r in (0:ℝ)..d, g i r * v i r| ≤ A * Real.sqrt (∑ i, ∫ r in (0:ℝ)..d, (v i r)^2)) :
    (∑ i, ∫ r in (0:ℝ)..d, (g i r)^2) ≤ A^2 := by
  let V := PiLp 2 (fun _ : ι => StationCutL2 d)
  let x : V := WithLp.toLp 2 (fun i => (hg i).toLp (g i))
  have hx (i : ι) : ⇑(x i) =ᵐ[volume.restrict (Ioo (0:ℝ) d)] g i := (hg i).coeFn_toLp
  have hIntegral {u v : V} {f p : ι → ℝ → ℝ}
      (hu : ∀ i, ⇑(u i) =ᵐ[volume.restrict (Ioo (0:ℝ) d)] f i)
      (hv : ∀ i, ⇑(v i) =ᵐ[volume.restrict (Ioo (0:ℝ) d)] p i) :
      ⟪u,v⟫_ℝ = ∑ i, ∫ r in (0:ℝ)..d, f i r * p i r := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [stationCut_inner (hu i) (hv i), intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo]
  have hNorm (z : V) (v : ι → ℝ → ℝ)
      (hz : ∀ i, ⇑(z i) =ᵐ[volume.restrict (Ioo (0:ℝ) d)] v i) :
      ‖z‖^2 = ∑ i, ∫ r in (0:ℝ)..d, (v i r)^2 := by
    rw [← real_inner_self_eq_norm_sq, hIntegral hz hz]
    simp only [pow_two]
  have hX : ‖x‖ ≤ A := by
    refine stationCauchyTotal (innerₗ V) (stationRayTests ι d)
      (fun _ => continuous_id.inner continuous_const) (stationRayTests_separate hd) x hA ?_
    intro z hz L hL hTest
    change |⟪x,z⟫_ℝ| ≤ A * L
    have hNormZ : ‖z‖ ≤ L := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hZero | hPos
      · rw [← hZero]
        exact hL
      · apply le_of_mul_le_mul_right _ hPos
        have hSelf : |⟪z,z⟫_ℝ| ≤ L * ‖z‖ := hTest z
        rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖z‖), pow_two] at hSelf
        exact hSelf
    change ∀ i, ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ tsupport v ⊆ Ioo 0 d ∧
      ⇑(z i) =ᵐ[volume.restrict (Ioo (0:ℝ) d)] v at hz
    choose v hv hs hRep using hz
    have hzNorm : ‖z‖ = Real.sqrt (∑ i, ∫ r in (0:ℝ)..d, (v i r)^2) := by
      rw [← hNorm z v hRep, Real.sqrt_sq (norm_nonneg z)]
    calc
      _ ≤ A * ‖z‖ := by
        rw [hIntegral hx hRep, hzNorm]
        exact h v fun i => ⟨hv i, hs i⟩
      _ ≤ A * L := mul_le_mul_of_nonneg_left hNormZ hA
  rw [← hNorm x g hx]
  exact pow_le_pow_left₀ (norm_nonneg x) hX 2

end QG.Scalar.Measurements.Stations
