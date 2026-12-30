import QG.Scalar.Measurements.Stations.Waves.StationWaveBase

/-! A Dirichlet energy bound for the affine radius on the characteristic cone. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_affine_dirichlet {d B : ℝ} {u v : ℝ × ℝ → ℝ} {X : ℝ → ℝ}
    (hD : 0 < d) (h : StationWaveCone 0 d B X u v) :
    ∃ M ≥ (0:ℝ), ∀ k : ℝ → ℝ, (∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 k s) →
      (∫ s in (0:ℝ)..B, (deriv (k ∘ X) s)^2) ≤
        M * ∫ r in (0:ℝ)..d, (deriv k r)^2 := by
  have hX : ContinuousOn X (Icc 0 B) :=
    fun s hs => (h.smooth s hs).continuousAt.continuousWithinAt
  have hX' : ContinuousOn (deriv X) (Icc 0 B) :=
    fun s hs => ((h.smooth s hs).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr h.length.le))
  have hMap : MapsTo X (Icc 0 B) (Icc 0 d) := by
    simpa only [sub_zero] using h.maps
  have hImage : X '' Ioo 0 B = Ioo 0 d := by
    simpa only [h.tip, h.rim, sub_zero] using hX.image_Ioo_of_strictMonoOn h.length.le h.coord
  have hMono := h.coord.monotoneOn.mono (Ioo_subset_Icc_self : Ioo 0 B ⊆ Icc 0 B)
  have hDiff (s : ℝ) (hs : s ∈ Icc 0 B) : DifferentiableAt ℝ X s :=
    (h.smooth s hs).differentiableAt_one
  refine ⟨M, hM₀, fun k hk => ?_⟩
  let energy (r : ℝ) := (deriv k r)^2
  have hEnergy : ContinuousOn energy (Icc 0 d) := by
    have hDeriv : ContinuousOn (deriv k) (Icc 0 d) :=
      fun r hr => ((hk r hr).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    exact hDeriv.pow 2
  have hComp (s : ℝ) (hs : s ∈ Icc 0 B) : ContDiffAt ℝ 1 (k ∘ X) s :=
    (hk (X s) (hMap hs)).comp s (h.smooth s hs)
  have hComp' : ContinuousOn (deriv (k ∘ X)) (Icc 0 B) :=
    fun s hs => ((hComp s hs).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hWeighted : ContinuousOn (fun s => M * (deriv X s * energy (X s))) (Icc 0 B) :=
    continuousOn_const.mul (hX'.mul (hEnergy.comp hX hMap))
  have hSubst : (∫ r in (0:ℝ)..d, energy r) = ∫ s in (0:ℝ)..B, deriv X s * energy (X s) := by
    have hJac (s : ℝ) (hs : s ∈ Ioo 0 B) : HasDerivWithinAt X (deriv X s) (Ioo 0 B) s :=
      (hDiff s (Ioo_subset_Icc_self hs)).hasDerivAt.hasDerivWithinAt
    rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo, ← hImage,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hJac hMono energy,
      intervalIntegral.integral_of_le h.length.le, integral_Ioc_eq_integral_Ioo]
    simp only [smul_eq_mul]
  change (∫ s in (0:ℝ)..B, (deriv (k ∘ X) s)^2) ≤ M * ∫ r in (0:ℝ)..d, energy r
  rw [hSubst, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo h.length.le
    ((hComp'.pow 2).intervalIntegrable_of_Icc h.length.le)
    (hWeighted.intervalIntegrable_of_Icc h.length.le)
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hChain : deriv (k ∘ X) s = deriv k (X s) * deriv X s :=
    ((hk (X s) (hMap hs')).differentiableAt_one.hasDerivAt.comp s (hDiff s hs').hasDerivAt).deriv
  have hPos : 0 ≤ deriv X s := by
    rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)]
    exact hMono.derivWithin_nonneg
  have hLe : deriv X s ≤ M := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM s hs')
  calc
    (deriv (k ∘ X) s)^2 = deriv X s * (deriv X s * energy (X s)) := by
      rw [hChain]
      dsimp [energy]
      ring
    _ ≤ M * (deriv X s * energy (X s)) :=
      mul_le_mul_of_nonneg_right hLe (mul_nonneg hPos (sq_nonneg _))

end QG.Scalar.Fields
