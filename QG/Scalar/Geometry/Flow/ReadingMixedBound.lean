import QG.Scalar.Geometry.Flow.ReadingNorm
import QG.Scalar.Geometry.Flow.ReadingWeighted
import QG.Scalar.Geometry.Flow.JetUniform

/-! Uniform estimates and the signed integral for the actual mixed variation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval ContDiff

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

variable {c : Constants} (F : EinsteinFlow c)

private theorem forcing_small_ball :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ p : Phase, ‖p‖ < ρ → ‖F.gradient.orderZeroForcing p‖ ≤ M := by
  let G := F.gradient
  let A : (Phase →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Phase) :=
    ContinuousLinearMap.compL ℝ Phase Phase Phase (scaleHamiltonian ∘L scaleBase ∘L scaleBase)
  let B : (Phase →L[ℝ] Phase →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Phase →L[ℝ] Phase) :=
    ContinuousLinearMap.compL ℝ Phase _ _ A
  have hzero : scaleDrop 1 (0 : Phase) ∈ Metric.ball (0 : Phase) G.radius := by
    rw [map_zero]
    exact Metric.mem_ball_self G.positive
  have hK : ContinuousAt G.orderZeroForcing (0 : Phase) :=
    B.continuous.continuousAt.comp (G.gradScale_analyticAt 1 hzero).fderiv.fderiv.continuousAt
  have hnorm : Continuous (fun H : Phase →L[ℝ] Phase →L[ℝ] Phase => ‖H‖) :=
    @continuous_norm (Phase →L[ℝ] Phase →L[ℝ] Phase) inferInstance
  have hN := hnorm.continuousAt.comp hK
  have hn : ∀ᶠ p in 𝓝 (0 : Phase), ‖G.orderZeroForcing p‖ < ‖G.orderZeroForcing 0‖ + 1 :=
    hN.eventually_lt continuousAt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.mp hn
  exact ⟨ρ, hρ, ‖G.orderZeroForcing 0‖ + 1, by positivity,
    fun p hp => (h (by simpa only [dist_zero_right] using hp)).le⟩

/-- The source coordinates are bilinear in the two homogeneous solutions.
The signed integral gives the actual derivative of the first variation. -/
structure ReadingMixed (x a w : Amp) (t : ℝ) where
  source : ℝ → Amp
  value : Amp
  source_smooth : ∀ s ∈ uIcc 0 t, SmoothEnergy (source s)
  source_continuous : ∀ m, ContinuousOn (coordinates m ∘ source) (uIcc 0 t)
  source_coordinates : ∀ s ∈ uIcc 0 t, coordinates 0 (source s) =
    F.gradient.orderZeroForcing (coordinates 3 (F.flow x s))
      (coordinates 3 (F.tangent x a s)) (coordinates 3 (F.tangent x w s))
  value_smooth : SmoothEnergy value
  derivative : HasDerivAt (fun h : ℝ => deriv
    (fun k : ℝ => coordinates 0 (F.flow (x + h • a + k • w) t)) 0) (coordinates 0 value) 0
  integral : coordinates 0 value =
    ∫ s in (0:ℝ)..t, coordinates 0 (F.tangent (F.flow x s) (source s) (t-s))

/-- The constant is uniform over the entire entrance ball and both time
directions, with the entrance size `δ` fixed. -/
theorem reading_mixed_bound :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
    ∀ {δ : ℝ}, δ ∈ Ioc 0 d → ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∃ ε K, ∃ _W : F.TangentWindow ε K,
        ∀ {x : Amp} {t : ℝ}, SmoothEnergy x → xNorm 6 x ≤ δ → |t| ≤ τ / δ →
          F.TangentInterval K x (F.time / ε) ∧ |t| < F.time / ε ∧
          (∀ s ∈ uIcc 0 t, F.TangentInterval K (F.flow x s) (F.time / ε) ∧
            |t-s| < F.time / ε) ∧
          (∀ m, ContinuousOn (coordinates m ∘ F.flow x) (uIcc 0 t)) ∧
          (∀ s ∈ uIcc 0 t, SmoothEnergy (F.flow x s) ∧ xNorm 6 (F.flow x s) ≤ ε) ∧
          ∀ {a w : Amp}, SmoothEnergy a → SmoothEnergy w → ∃ R : F.ReadingMixed x a w t,
            ∀ b, Annular b → |ell c b R.value| ≤ C b * xNorm 6 a * xNorm 6 w := by
  obtain ⟨D, K, W⟩ := F.tangent_window
  obtain ⟨D₁, hD₁, _, hfirst⟩ := F.first_variation
  obtain ⟨D₂, hD₂, hD₂F, τ₂, hτ₂, hτ₂F, hsecond⟩ := F.second_variation
  obtain ⟨r, hr, hrR, hj⟩ := F.gradient.jet_uniform
  obtain ⟨J, hJ, hj⟩ := hj 5
  obtain ⟨ρ, hρ, M, hM, hforcing⟩ := F.forcing_small_ball
  let E := min D (min D₁ (min (r / 2) (ρ / 2)))
  have hE : 0 < E := lt_min W.positive (lt_min hD₁ (lt_min (half_pos hr) (half_pos hρ)))
  have hED : E ≤ D := min_le_left _ _
  have hGr : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hg₀ : 0 < F.growth := zero_lt_one.trans_le hGr
  let d := min D₂ (E / (2 * F.growth))
  let τ := min τ₂ (F.time / (32 * F.growth))
  have hτ : 0 < τ := lt_min hτ₂ (div_pos F.sizes.2.1 (by positivity))
  obtain ⟨U, hU, hcomm⟩ := F.gradient.linearizedVelocityCommutator_bound 4
    hE.le hJ.le
  refine ⟨d, lt_min hD₂ (div_pos hE (by positivity)), (min_le_left _ _).trans hD₂F,
    τ, hτ, (min_le_left _ _).trans hτ₂F, ?_⟩
  intro δ hδ
  let ε := 2 * F.growth * δ
  have hε₀ : 0 < ε := mul_pos (mul_pos zero_lt_two hg₀) hδ.1
  have hεE : ε ≤ E := by
    have h := (le_div_iff₀ (show 0 < 2 * F.growth by positivity)).mp
      (hδ.2.trans (min_le_right _ _))
    simpa only [ε, mul_comm] using h
  have hεD : ε ≤ D := hεE.trans hED
  have hεD₁ : ε ≤ D₁ := hεE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεr : ε < r := hεE.trans_lt
    (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr))
  have hερ : ε < ρ := hεE.trans_lt
    (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hρ))
  have hδ₂ : δ ∈ Ioc 0 D₂ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδε : δ < ε := by
    dsimp only [ε]
    nlinarith only [hδ.1, mul_nonneg (sub_nonneg.mpr hGr) hδ.1.le]
  let W' : F.TangentWindow ε K := ⟨hε₀, hεD.trans W.small, W.bound,
    fun h => W.interval ⟨h.1, h.2.trans hεD⟩,
    fun h => W.continuous ⟨h.1, h.2.trans hεD⟩⟩
  let T := F.time / ε / 8
  have hT₀ : 0 < T := div_pos (div_pos F.sizes.2.1 hε₀) (by norm_num)
  have hT : 4 * T < F.time / ε := by dsimp only [T]; linarith [div_pos F.sizes.2.1 hε₀]
  have hTε : T < F.time / ε := by linarith
  have hpub : τ / δ < T := by
    calc
      τ / δ ≤ (F.time / (32 * F.growth)) / δ :=
        div_le_div_of_nonneg_right (min_le_right _ _) hδ.1.le
      _ = T / 2 := by dsimp [T, ε]; ring
      _ < T := half_lt_self hT₀
  let L := TangentWindow.weightedGrowth 3 K U T
  have hK : 0 ≤ K := zero_le_one.trans W.bound
  have hL : 0 ≤ L := by
    dsimp only [L, TangentWindow.weightedGrowth]
    positivity
  let R₀ := M * L * L
  let D₀ := Real.sqrt (Fintype.card Component)
  let C (b : Amp) := ‖annularPhase c b‖ * (K * D₀ * R₀) * T
  have hR₀ : 0 ≤ R₀ := mul_nonneg (mul_nonneg hM hL) hL
  refine ⟨C, fun b => mul_nonneg (mul_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hR₀)) hT₀.le, ε, K, W', ?_⟩
  intro x t hx hb ht
  have htT := ht.trans_lt hpub
  have hbε := hb.trans hδε.le
  have hε : ε ∈ Ioc 0 ε := ⟨hε₀, le_rfl⟩
  have hi := W'.interval hε hx hbε
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδ₂.2.trans hD₂F⟩
  have hg (s : ℝ) (hs : |s| ≤ T) : xNorm 6 (F.flow x s) ≤ ε := by
    have htime : T ≤ F.time / δ := hTε.le.trans
      (div_le_div_of_nonneg_left F.sizes.2.1.le hδ.1 hδε.le)
    exact ((F.dynamics hx hb hδF).2.2 s (hs.trans htime)).1.trans (by
      dsimp only [ε]
      nlinarith only [mul_nonneg hg₀.le hδ.1.le])
  have hy (s : ℝ) (hs : |s| ≤ T) : SmoothEnergy (F.flow x s) :=
    (hi.solved.2 s (abs_le.mp (hs.trans hTε.le))).2.1
  have hsmall (s : ℝ) (hs : |s| ≤ T) : inBall r (F.flow x s) :=
    ⟨hy s hs 2, ((lower_X (by decide : 2 ≤ 6) (hy s hs 6)).2.trans (hg s hs)).trans_lt hεr⟩
  have hweighted : ∀ {w : Amp}, SmoothEnergy w → ∀ s, |s| < T →
      xNorm 3 (F.tangent x w s) ≤ L * xNorm 3 w := W'.weighted_bound_of_commutator (m := 3) hε hx hbε hT hg hU
    (fun s hs {_} hv {_} hn a => hcomm ⟨(hsmall s hs.le).1, (hsmall s hs.le).2.trans_le hrR⟩
      (hy s hs.le) hv ((hg s hs.le).trans hεE) (hj _ (hsmall s hs.le)) (by omega) a)
  have hS (s : ℝ) (hs : s ∈ uIcc 0 t) : |s| ≤ |t| :=
    abs_le.mpr (ordConnected_Icc.uIcc_subset
      (abs_le.mp (abs_zero.le.trans (abs_nonneg t))) (abs_le.mp le_rfl) hs)
  have hrs (s : ℝ) (hs : s ∈ uIcc 0 t) : |t-s| < F.time / ε :=
    (abs_sub _ _).trans_lt (by linarith only [htT, hS s hs, hT, hT₀])
  have hrestart (s : ℝ) (hs : s ∈ uIcc 0 t) :=
    W'.at_date hε hx hbε hT hg ((hS s hs).trans htT.le)
  refine ⟨hi, htT.trans hTε, fun s hs => ⟨hrestart s hs, hrs s hs⟩,
    fun m s hs => (solves_coordinates_hasDerivAt hi.solved m s
      (abs_le.mp ((hS s hs).trans (htT.trans hTε).le))).continuousAt.continuousWithinAt,
    fun s hs => ⟨hy s ((hS s hs).trans htT.le), hg s ((hS s hs).trans htT.le)⟩, ?_⟩
  intro a w ha hw
  obtain ⟨S, hSτ, b, hbder, cb, hv⟩ := hsecond hδ₂ hx hb ha hw
  have htS : |t| < S := ht.trans_lt
    ((div_le_div_of_nonneg_right (min_le_left τ₂ _) hδ.1.le).trans_lt hSτ)
  have hsub : uIcc 0 t ⊆ Ioo (-S) S := fun s hs => abs_lt.mp ((hS s hs).trans_lt htS)
  obtain ⟨u, hu, huD⟩ := hv t htS
  have hε' : ε ∈ Ioc 0 D₁ := ⟨hε₀, hεD₁⟩
  obtain ⟨_, _, S₁, hS₁, hd₁⟩ := hfirst hε' hx hbε ha
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), SmoothEnergy (x + h • a) ∧ xNorm 6 (x + h • a) ≤ ε := by
    have hcont : Continuous (fun h : ℝ => δ + |h| * xNorm 6 a) :=
      continuous_const.add (continuous_abs.mul continuous_const)
    have hnear' : ∀ᶠ h in 𝓝 (0 : ℝ), δ + |h| * xNorm 6 a < ε :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa only [abs_zero, zero_mul, add_zero] using hδε)
    filter_upwards [hnear'] with h hh
    refine ⟨fun m => x_add (hx m) (x_smul h (ha m)), ?_⟩
    exact (xNorm_add_le (hx 6) (x_smul h (ha 6))).trans (by
      rw [xNorm_smul h (ha 6)]
      exact (add_le_add hb le_rfl).trans hh.le)
  have hsource (s : ℝ) (hs : s ∈ uIcc 0 t) : coordinates 0 (b s) =
      F.gradient.orderZeroForcing (coordinates 3 (F.flow x s))
        (coordinates 3 (F.tangent x a s)) (coordinates 3 (F.tangent x w s)) := by
    have hsε := (hS s hs).trans (htT.trans hTε).le
    have hn : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (F.flow (x + h • a) s) ∧
        SmoothEnergy (F.flow (x + h • a) s) := by
      filter_upwards [hnear] with h hh
      obtain ⟨hball, hys, _⟩ := (W'.interval hε hh.1 hh.2).solved.2 s (abs_le.mp hsε)
      exact ⟨⟨hball.1, hball.2.trans_le F.subset⟩, hys⟩
    have hws := (hi.equation w hw s hsε).1
    have hd := (hd₁ 3).2.1 s (hsε.trans hS₁.le)
    simpa only [zero_smul, add_zero] using F.gradient.forcing_coordinates_zero hws hn hd
      ((hbder s ((hS s hs).trans_lt htS)).2 0)
  have hbS (s : ℝ) (hs : s ∈ uIcc 0 t) := (hbder s ((hS s hs).trans_lt htS)).1
  refine ⟨⟨b, u, hbS, fun m => (cb m).mono hsub, hsource, hu, (huD 0).2.1, (huD 0).2.2⟩, ?_⟩
  intro q hq
  have hB (s : ℝ) (hs : s ∈ uIcc 0 t) : SmoothEnergy (b s) ∧
      ‖coordinates 0 (b s)‖ ≤ R₀ * xNorm 6 a * xNorm 6 w := by
    have hsT := (hS s hs).trans_lt htT
    have hsε := (hsT.trans hTε).le
    have hys := hy s hsT.le
    have hbase : ‖coordinates 3 (F.flow x s)‖ < ρ :=
      ((coordinates_norm_le_xNorm (hys 3)).trans
        (((lower_X (by decide : 3 ≤ 6) (hys 6)).2).trans (hg s hsT.le))).trans_lt hερ
    have hWa : xNorm 3 (F.tangent x a s) ≤ L * xNorm 6 a :=
      (hweighted ha s hsT).trans (mul_le_mul_of_nonneg_left ((lower_X (by decide : 3 ≤ 6) (ha 6)).2) hL)
    have hWw : xNorm 3 (F.tangent x w s) ≤ L * xNorm 6 w :=
      (hweighted hw s hsT).trans (mul_le_mul_of_nonneg_left ((lower_X (by decide : 3 ≤ 6) (hw 6)).2) hL)
    refine ⟨hbS s hs, ?_⟩
    rw [hsource s hs]
    refine (F.gradient.orderZeroForcing_apply_bound ((hi.equation a ha s hsε).1 3)
      ((hi.equation w hw s hsε).1 3)).trans ?_
    calc
      _ ≤ M * (L * xNorm 6 a) * (L * xNorm 6 w) :=
        mul_le_mul (mul_le_mul (hforcing _ hbase) hWa (xNorm_nonneg _ _) hM) hWw
          (xNorm_nonneg _ _) (mul_nonneg hM (mul_nonneg hL (xNorm_nonneg _ _)))
      _ = _ := by dsimp only [R₀]; ring
  have hreading := annular_duhamel_bound hK hq hu hB (fun s hs =>
    ⟨((hrestart s hs).equation (b s) (hbS s hs) _ (hrs s hs).le).1,
      (hrestart s hs).bound (b s) (hbS s hs) _ (hrs s hs).le⟩) (huD 0).2.2
  refine hreading.trans ((mul_le_mul_of_nonneg_left htT.le ?_).trans_eq ?_)
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hR₀ (xNorm_nonneg _ _)) (xNorm_nonneg _ _)))
  · dsimp only [C, D₀]
    ring

end QG.Scalar.Geometry.EinsteinFlow
