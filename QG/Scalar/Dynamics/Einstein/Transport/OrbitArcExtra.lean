import QG.Scalar.Dynamics.Einstein.Transport.OrbitArc
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellBounds
import QG.Scalar.Fields.Newton.Cubic.ShortArcWeights

/-! Weighted amplitudes along a bounded signed orbit arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private short_arc_poly_weight short_arc_inverse_weight from QG.Scalar.Fields.Newton.Cubic.ShortArcWeights

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ} {j : ℕ → ℕ} {z : Bool} {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

private theorem orbit_arc_weight_bound (h : OrbitArc C w δ a j z L x f)
    (hx : MiddleInput (fun _ => 1) x) (m : ℕ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f n s)) ≤ B := by
  obtain ⟨D, _, hSize⟩ := hx.size m
  refine ⟨2 * D, ?_⟩
  filter_upwards [h.growth m, hSize] with n hGrowth hIn
  intro s hs
  exact (hGrowth s hs).trans (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hIn) (by norm_num))

/-- Along the signed interval, each weighted maximum has an eventual
constant bound. The maxima give simultaneous log-subpower prices at every
order, including the inverse half weight. -/
theorem OrbitArc.extra (h : OrbitArc C w δ a j z L x f) (hx : MiddleInput (fun _ => 1) x)
    (hL : Tendsto L atTop atTop) {t : ℝ} (ht : |t| ≤ 1) :
    BroadExtra c L t (fun n s => toEnergy c (f n s)) := by
  let W (n m : ℕ) (s : ℝ) := normAmp (weightAmp (labelWeight m) (f n s))
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hTime : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hZero (abs_le.mp ht)
  have hMax : ∀ᶠ n in atTop, ∀ m : ℕ, ∃ q ∈ Icc (-1 : ℝ) 1,
      ∀ s ∈ Icc (-1 : ℝ) 1, W n m s ≤ W n m q := by
    obtain ⟨_, _, hMotion⟩ := h.motion
    filter_upwards [hMotion] with n hMotion m
    obtain ⟨hLn, _, _, _, hDeriv⟩ := hMotion
    have hPos := zero_lt_one.trans_le hLn
    let F (s : ℝ) := ampLp (weightAmp (labelWeight m) (L n • f n s))
    have hCont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
      fun s hs => ((hDeriv s hs).2 m).continuousAt.continuousWithinAt
    have hNorm (s : ℝ) : ‖F s‖ = L n * W n m s := by
      dsimp only [F, W]
      rw [weightAmp_real_smul, ampLp_real_smul (h.weighted n s m),
        norm_smul, Real.norm_of_nonneg hPos.le, ampLp_norm (h.weighted n s m)]
    obtain ⟨q, hq, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hZero⟩ hCont.norm
    refine ⟨q, hq, fun s hs => le_of_mul_le_mul_left ?_ hPos⟩
    have hBound : ‖F s‖ ≤ ‖F q‖ := hMax hs
    simpa only [hNorm] using hBound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hMax
  have hChoice (n m : ℕ) : ∃ q ∈ Icc (-1 : ℝ) 1, n₀ ≤ n →
      ∀ s ∈ Icc (-1 : ℝ) 1, W n m s ≤ W n m q := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨q, hq, hBound⟩ := hn₀ n hn m
      exact ⟨q, hq, fun _ => hBound⟩
    · exact ⟨0, hZero, fun hn' => (hn hn').elim⟩
  choose q hq hBound using hChoice
  let A (m n : ℕ) := W n m (q n m)
  have hA (m n : ℕ) : 0 ≤ A m n := Real.sqrt_nonneg _
  have hBounded (m : ℕ) : ∃ B : ℝ, ∀ᶠ n in atTop, A m n ≤ B := by
    obtain ⟨B, hB⟩ := orbit_arc_weight_bound h hx m
    exact ⟨B, hB.mono (fun n hn => hn _ (hq n m))⟩
  let D (m n : ℕ) := Real.sqrt c.hbar * A (m+1) n + A m n + A 0 n
  refine ⟨D, ?_, ?_⟩
  · intro m ε hε
    obtain ⟨B₁, hB₁⟩ := hBounded (m+1)
    obtain ⟨B₂, hB₂⟩ := hBounded m
    obtain ⟨B₀, hB₀⟩ := hBounded 0
    have hLog := ((tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp hL)).eventually_ge_atTop
      (Real.sqrt c.hbar * B₁ + B₂ + B₀)
    filter_upwards [hB₁, hB₂, hB₀, hLog] with n h₁ h₂ h₀ hn
    rw [abs_of_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hA (m+1) n)) (hA m n)) (hA 0 n)), zero_add]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)) h₂) h₀).trans hn
  · filter_upwards [eventually_ge_atTop n₀] with n hn s hs m
    have hLabel (k : ℕ) : W n k s ≤ A k n := hBound n k hn s (hTime hs)
    have hRound := toAmp_toEnergy c (f n s)
    have hWeight (ω : Space3 → ℝ) : weightAmp ω (toAmp c (toEnergy c (f n s))) =ᵐ[volume]
        weightAmp ω (f n s) := hRound.mono fun p hp => by simp only [weightAmp, hp]
    have hPoly := (normAmp_congr (hWeight (fun k => (1 + ‖k‖)^m))).trans_le
      ((short_arc_poly_weight (h.valid n s) m (h.weighted n s m)).trans (hLabel m))
    obtain ⟨hInfra, hInfraBound⟩ := short_arc_inverse_weight (h.valid n s) (h.weighted n s 0)
    have hInfraEq := hWeight (fun k => ‖k‖ ^ (-(1/2) : ℝ))
    have hInfraPrice := (normAmp_congr hInfraEq).trans_le (hInfraBound.trans (hLabel 0))
    have hEnergy : xNorm m (toEnergy c (f n s)) ≤ Real.sqrt c.hbar * A (m+1) n :=
      (newton_energy_label c m (h.valid n s) (h.weighted n s (m+1))).2.trans
        (mul_le_mul_of_nonneg_left (hLabel (m+1)) (Real.sqrt_nonneg _))
    have hEnergyNonneg : 0 ≤ Real.sqrt c.hbar * A (m+1) n :=
      mul_nonneg (Real.sqrt_nonneg _) (hA (m+1) n)
    refine ⟨hEnergy.trans ?_, hPoly.trans ?_, (amplitude_congr hInfraEq).mpr hInfra,
      hInfraPrice.trans ?_⟩ <;> dsimp only [D] <;> linarith only [hA m n, hA 0 n, hEnergyNonneg]

/-- One bound controls order two in energy coordinates and the physical
amplitude uniformly over the signed interval. -/
theorem OrbitArc.bounds (h : OrbitArc C w δ a j z L x f) (hx : MiddleInput (fun _ => 1) x)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∃ H : ℝ, ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      xNorm 2 (toEnergy c (f n s)) ≤ H ∧ normAmp (toAmp c (toEnergy c (f n s))) ≤ H := by
  obtain ⟨B₃, hB₃⟩ := orbit_arc_weight_bound h hx 3
  obtain ⟨B₀, hB₀⟩ := orbit_arc_weight_bound h hx 0
  have hTime : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc (by norm_num) (abs_le.mp ht)
  refine ⟨max (Real.sqrt c.hbar * B₃) B₀, ?_⟩
  filter_upwards [hB₃, hB₀] with n h₃ h₀ s hs
  refine ⟨(newton_energy_label c 2 (h.valid n s) (h.weighted n s 3)).2.trans
    ((mul_le_mul_of_nonneg_left (h₃ s (hTime hs)) (Real.sqrt_nonneg _)).trans (le_max_left _ _)), ?_⟩
  have hPlain : normAmp (f n s) ≤ normAmp (weightAmp (labelWeight 0) (f n s)) := by
    apply normAmp_le_of_component_le (h.valid n s) (h.weighted n s 0)
    intro k p
    simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (labelWeight_nonneg 0 k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one 0 k)
  exact (normAmp_congr (toAmp_toEnergy c (f n s))).trans_le
    (hPlain.trans ((h₀ s (hTime hs)).trans (le_max_right _ _)))

end QG.Scalar.Dynamics.Einstein
