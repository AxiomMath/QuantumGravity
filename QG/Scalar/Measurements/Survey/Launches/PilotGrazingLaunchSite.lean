import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchReady
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLaunch
import QG.ScalarModel.PilotSignals

/-! Uniform compact initial data on the grazing launch site. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Canonical
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix SchwartzMap Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem launchSite_cutoff {b : ℝ} (hb : 0 < b) :
    ∃ a : Space3 → ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∀ x ∈ tsupport a, b/2 ≤ ‖x‖) ∧
      (∀ x, ‖x‖ ∈ Set.Icc (3*b/4) (5*b/4) → a x = 1) := by
  let inner : ContDiffBump (0 : Space3) := ⟨b/2, 3*b/4, by positivity, by linarith⟩
  let outer : ContDiffBump (0 : Space3) := ⟨5*b/4, 3*b/2, by positivity, by linarith⟩
  let a (x : Space3) : ℂ := ((1 - inner x) * outer x : ℝ)
  have hSmooth : ContDiff ℝ ∞ a :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub inner.contDiff).mul outer.contDiff)
  have hCompact : HasCompactSupport a := HasCompactSupport.intro outer.hasCompactSupport fun x hx => by
    simp only [a, image_eq_zero_of_notMem_tsupport hx, mul_zero, Complex.ofReal_zero]
  have hSupport : tsupport a ⊆ {x | b/2 ≤ ‖x‖} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const continuous_norm)
    change b/2 ≤ ‖x‖
    by_contra! h
    have hInner : inner x = 1 := inner.one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using h.le)
    exact hx (by simp only [a, hInner, sub_self, zero_mul, Complex.ofReal_zero])
  refine ⟨a, hSmooth, hCompact, hSupport, fun x hx => ?_⟩
  have hInner : inner x = 0 := inner.zero_of_le_dist
    (by simpa only [dist_zero_right] using hx.1)
  have hOuter : outer x = 1 := outer.one_of_mem_closedBall
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
  simp only [a, hInner, hOuter, sub_zero, mul_one, Complex.ofReal_one]

private theorem launchSite_scale (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin 6) (hi : 2 ≤ i.val) :
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let w := (N:ℝ)⁻¹
    1 ≤ l ∧ (N:ℝ)^(1/8:ℝ) ≤ l*w := by
  intro l w
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  have hFreq : ScalarModel.Stations.frequency N i = (N:ℝ)^(9/4:ℝ) :=
    ite_eq_right (not_lt.mpr hi)
  have hL : (N:ℝ)^(9/8:ℝ) ≤ l := by
    calc
      _ = Real.sqrt ((N:ℝ)^(9/4:ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN₀.le]
        congr 1 ; norm_num
      _ ≤ l := by
        change Real.sqrt ((N:ℝ)^(9/4:ℝ)) ≤ Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
        rw [hFreq]
        exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) (hκ i))
  refine ⟨(Real.one_le_rpow hN₁ (by norm_num)).trans hL, ?_⟩
  calc
    _ = (N:ℝ)^(9/8:ℝ)*w := by
      change (N:ℝ)^(1/8:ℝ) = (N:ℝ)^(9/8:ℝ)*(N:ℝ)⁻¹
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN₀]
      congr 1 ; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hN₀.le)

/-- A fixed annular cutoff works for all sufficiently large grazing resolutions. -/
theorem pilotGrazingLaunchSite (C : Constants) (D : PilotSettings.Design) {b : ℝ} (hb : 0 < b)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ χ : ContDiffBump (0 : Space3), ∃ a : Space3 → ℂ,
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ x ∈ tsupport a, χ.rOut < ‖x‖) ∧
    (∀ x, ‖x‖ ∈ Set.Icc (3*b/4) (5*b/4) → a x = 1) ∧
    ∃ A > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ S ≥ (1:ℝ), ∃ n : ℕ → ℕ, ∃ R : ℕ → ℕ → ℝ, (∀ r j, 1 ≤ R r j) ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ y p : Space3,
    b - ‖y‖ = D.depth/N → ‖p‖ = 1 → 1 - (⟪y,p⟫_ℝ / ‖y‖)^2 = D.grazingSine^2/N →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let w := (N:ℝ)⁻¹
    1 ≤ l ∧ (N:ℝ)^(1/8:ℝ) ≤ l*w ∧
    let f := pilotGrazingLaunchTensor χ a (A:ℂ) l y p
    let m := Real.sqrt (∑ i, ∑ j, ∫ z, ‖f i j z‖^2)
    w/K ≤ m ∧ m ≤ K*w ∧
    ∃ (U W : TT) (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * f i j x ∧
        (U.val i j x : ℂ) + Complex.I * (W.val i j x : ℂ) = g (i,j) x) ∧
      (∀ i j x, x ∉ tsupport a → U.val i j x = 0 ∧ W.val i j x = 0) ∧
      z = fourierSlice (U,0) + Complex.I • fourierSlice (W,0) ∧
      (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) ∧
      SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 ∧
      AmpCore C z ∧ normAmp (toAmp C z) ≤ S*l⁻¹ ∧
      Amplitude (toAmp C (toAmp C z)) ∧ normAmp (toAmp C (toAmp C z)) ≤ S*(l⁻¹)^2 ∧
      ∀ r : ℕ,
      (∀ d, (∫ v in {v : Space3 | 1/2*l^2 ≤ ‖v-l^2 • p‖}, ‖z v d‖^2) ≤ (R r 0*(l⁻¹)^r)^2) ∧
      ‖pairAmp z (realMate z)‖ ≤ R r 0*(l⁻¹)^r ∧
      ∃ u : ℕ → (Axis × Axis) → MvPolynomial (Fin 3) ℂ,
      (∀ i ≤ 2*r, ∀ d, (u i d).totalDegree ≤ n r+i*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u i d) h‖ ≤ R r 0) ∧
      ∀ d, ∃ h : 𝓢(Space3, ℂ),
        (∀ v, h v = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u (2*r) d v) ∧
        (∫ v, ‖g d v-h v‖^2) ≤ (R r 0*(l⁻¹)^(2*r+1))^2 ∧
        ∀ j : ℕ, let weight := fun v : Space3 => (1+‖v‖/l^2)^j
        (∫ v, (weight v * ‖faceFlatComplexFourier (g d) v‖)^2) ≤ (R r j)^2 ∧
        (∫ v, (weight v * ‖faceFlatComplexFourier (g d-h) v‖)^2) ≤ (R r j*(l⁻¹)^r)^2 := by
  let χ : ContDiffBump (0 : Space3) := ⟨b/8, b/4, by positivity, by linarith⟩
  obtain ⟨a, ha, hc, hSupport, hOne⟩ := launchSite_cutoff hb
  have hs (x : Space3) (hx : x ∈ tsupport a) : χ.rOut < ‖x‖ :=
    (show χ.rOut < b/2 from by dsimp [χ]; linarith).trans_le (hSupport x hx)
  let V := max 1 (max (5*b/4) (D.grazingSine^2))
  have hV : 1 ≤ V := le_max_left _ _
  have hVrad : 5*b/4 ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  have hVsine : D.grazingSine^2 ≤ V := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A, hA, K, hK, S, hS, n, R, hR, hReady⟩ :=
    pilotGrazingLaunchReady C χ a ha hc hs (c := 1) zero_lt_one (sq_pos_of_pos D.grazingSinePositive) hV
  refine ⟨χ, a, ha, hc, hs, hOne, A, hA, K, hK, S, hS, n, R, hR, ?_⟩
  have hNpow : Tendsto (fun N : ℕ => (N:ℝ)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hRad : Tendsto (fun N : ℕ => b - D.depth/N) atTop (𝓝 b) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hInv.const_mul D.depth)
  have hNear : ∀ᶠ N : ℕ in atTop, b - D.depth/N ∈ Ioo (3*b/4) (5*b/4) :=
    hRad.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.1 hNpow K, hNear] with N hN hNK hNearN
  intro i hi y p hy hp hAngle l w
  obtain ⟨hl, hScale⟩ := launchSite_scale κ hκ hN i hi
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hw : 0 < w := inv_pos.mpr (zero_lt_one.trans_le hN₁)
  have hyEq : ‖y‖ = b - D.depth/N := by linarith only [hy]
  have hyAnn : ‖y‖ ∈ Icc (3*b/4) (5*b/4) := by
    rw [hyEq]
    exact Ioo_subset_Icc_self hNearN
  have hyLower : χ.rOut ≤ ‖y‖ := by
    change b/4 ≤ ‖y‖
    linarith only [hb, hyAnn.1]
  have hAngle' : (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2) ∈ Icc (D.grazingSine^2 * w) (V*w) := by
    rw [hp, mul_one, hAngle, div_eq_mul_inv]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hVsine hw.le⟩
  exact ⟨hl, hScale, hReady l w y p hl hw (hNK.trans hScale) hyLower (hyAnn.2.trans hVrad)
    (hOne y hyAnn) hp.ge (hp.le.trans hV) hAngle'⟩

end QG.Scalar.Measurements.Stations
