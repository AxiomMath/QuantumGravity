import QG.Scalar.Measurements.Stations.MarkedRadius

/-! Bounds on the moving prior-radius domain from smooth extensions. -/

noncomputable section

open Set
open scoped ContDiff NNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

/-- The normalized radial coordinate parametrizes the whole moving compact domain. -/
theorem priorRadiusPairs_compact {rim : Param → ℝ}
    (hRim : ContinuousOn rim P.box)
    (hAgree : EqOn rim (fun θ => (P.D θ).rim) P.box) :
    IsCompact (priorRadiusPairs P) := by
  let F (a : Param × ℝ) := (a.1, a.2 * rim a.1)
  have hF : ContinuousOn F (P.box ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_fst.prodMk (continuousOn_snd.mul (hRim.comp continuousOn_fst fun _ ha => ha.1))
  have hBox : IsCompact P.box := isCompact_closedBall P.center P.radius
  have hImage : F '' (P.box ×ˢ Icc (0 : ℝ) 1) = priorRadiusPairs P := by
    ext a
    constructor
    · rintro ⟨⟨θ, v⟩, ⟨hθ, hv⟩, rfl⟩
      have hR := (P.D θ).regular.2.2.2.2.2.1.le
      refine ⟨hθ, ?_⟩
      change v * rim θ ∈ Icc 0 (P.D θ).rim
      rw [hAgree hθ]
      exact ⟨mul_nonneg hv.1 hR, by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 hR⟩
    · intro ha
      have hR := (P.D a.1).regular.2.2.2.2.2.1
      refine ⟨(a.1, a.2 / (P.D a.1).rim), ⟨ha.1, div_nonneg ha.2.1 hR.le, ?_⟩, ?_⟩
      · exact (div_le_one hR).2 ha.2.2
      · change (a.1, a.2 / (P.D a.1).rim * rim a.1) = a
        rw [hAgree ha.1, div_mul_cancel₀ _ hR.ne', Prod.mk.eta]
  rw [← hImage]
  exact (hBox.prod isCompact_Icc).image_of_continuousOn hF

private theorem smooth_lipschitz_on_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (hs : IsCompact s)
    (hf : ∀ a ∈ s, ContDiffAt ℝ ∞ f a) : ∃ L, LipschitzOnWith L f s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro a ha
  obtain ⟨L, U, hU, hL⟩ := ((hf a ha).of_le (show (1 : ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩

/-- Smooth extensions give uniform upper and Lipschitz bounds for the actual
rim, integrated affine clock and chart on the prior. -/
theorem smooth_mark_bounds {rim : Param → ℝ} {k : Param × ℝ → ℝ}
    {q : Param × ℝ → ℝ × ℝ}
    (hRim : ∀ θ ∈ P.box, ContDiffAt ℝ ∞ rim θ)
    (hClock : ∀ a ∈ priorRadiusPairs P, ContDiffAt ℝ ∞ k a)
    (hChart : ∀ a ∈ priorRadiusPairs P, ContDiffAt ℝ ∞ q a)
    (hRimEq : EqOn rim (fun θ => (P.D θ).rim) P.box)
    (hClockEq : EqOn k (fun a => (P.D a.1).k (0, a.2)) (priorRadiusPairs P))
    (hChartEq : EqOn q (fun a => (P.D a.1).q (0, a.2)) (priorRadiusPairs P)) :
    ∃ (R Lᵣ Lₐ L_q : ℝ≥0), (∀ θ : P.box, (P.D θ.val).rim ≤ R) ∧
      LipschitzOnWith Lᵣ (fun θ => (P.D θ).rim) P.box ∧
      LipschitzOnWith Lₐ (fun a : Param × ℝ => (P.D a.1).affine a.2) (priorRadiusPairs P) ∧
      LipschitzOnWith L_q (fun a : Param × ℝ => (P.D a.1).q (0, a.2)) (priorRadiusPairs P) := by
  have hRimContinuous : ContinuousOn rim P.box := fun θ hθ =>
    (hRim θ hθ).continuousAt.continuousWithinAt
  have hBox : IsCompact P.box := isCompact_closedBall P.center P.radius
  have hPairs := priorRadiusPairs_compact hRimContinuous hRimEq
  obtain ⟨R₀, hR₀⟩ := hBox.exists_bound_of_continuousOn hRimContinuous
  obtain ⟨K₀, hK₀⟩ := hPairs.exists_bound_of_continuousOn
    (show ContinuousOn k (priorRadiusPairs P) from fun a ha =>
      (hClock a ha).continuousAt.continuousWithinAt)
  let R : ℝ≥0 := ⟨max R₀ 0, le_max_right _ _⟩
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  obtain ⟨Lᵣ, hLᵣ⟩ := smooth_lipschitz_on_compact hBox hRim
  obtain ⟨Lₖ, hLₖ⟩ := smooth_lipschitz_on_compact hPairs hClock
  obtain ⟨L_q, hL_q⟩ := smooth_lipschitz_on_compact hPairs hChart
  have hR (θ : P.box) : (P.D θ.val).rim ≤ R := by
    have hBound : |rim θ.val| ≤ R₀ := by simpa only [Real.norm_eq_abs] using hR₀ θ.val θ.property
    calc
      (P.D θ.val).rim = rim θ.val := (hRimEq θ.property).symm
      _ ≤ |rim θ.val| := le_abs_self _
      _ ≤ R₀ := hBound
      _ ≤ R := le_max_left _ _
  have hUpper (θ : P.box) (t : ℝ) (ht : t ∈ Ioc 0 (P.D θ.val).rim) :
      |(P.D θ.val).k (0, t)| ≤ K := by
    have hPair : (θ.val, t) ∈ priorRadiusPairs P := ⟨θ.property, ht.1.le, ht.2⟩
    have hBound : |k (θ.val, t)| ≤ K₀ := by simpa only [Real.norm_eq_abs] using hK₀ (θ.val, t) hPair
    calc
      |(P.D θ.val).k (0, t)| = |k (θ.val, t)| := congrArg abs (hClockEq hPair).symm
      _ ≤ K₀ := hBound
      _ ≤ K := le_max_left _ _
  have hParameter (β y : P.box) (t : ℝ) (hβ : t ∈ Ioc 0 (P.D β.val).rim)
      (hy : t ∈ Ioc 0 (P.D y.val).rim) :
      |(P.D y.val).k (0, t) - (P.D β.val).k (0, t)| ≤ Lₖ * ‖y.val - β.val‖ := by
    have hyPair : (y.val, t) ∈ priorRadiusPairs P := ⟨y.property, hy.1.le, hy.2⟩
    have hβPair : (β.val, t) ∈ priorRadiusPairs P := ⟨β.property, hβ.1.le, hβ.2⟩
    have hBound := hLₖ.dist_le_mul _ hyPair _ hβPair
    rw [dist_prod_same_right, dist_eq_norm y.val β.val, Real.dist_eq] at hBound
    simpa only [hClockEq hyPair, hClockEq hβPair] using hBound
  refine ⟨R, Lᵣ, R * Lₖ + K, L_q, hR, ?_,
    affine_lipschitz_of_clock_bounds hR hUpper hParameter, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa only [hRimEq hy, hRimEq hz] using hLᵣ.dist_le_mul y hy z hz
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa only [hChartEq hy, hChartEq hz] using hL_q.dist_le_mul y hy z hz

end QG.Scalar.Measurements.Stations
