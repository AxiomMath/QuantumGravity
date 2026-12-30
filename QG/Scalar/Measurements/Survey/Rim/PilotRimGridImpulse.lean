import QG.Scalar.Measurements.Survey.Rim.PilotRimGrid
import QG.Scalar.Measurements.Survey.Rim.PilotRimGridGraphNorms
import QG.Scalar.Measurements.Survey.Rim.PilotRimPrior
import QG.Canonical.CarrierLabels

/-! The scheduled energy graph cost and signed impulse for each installed rim. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.ScalarModel.Stations (Record gridScale frequency)
open Filter Set Metric MeasureTheory
open scoped InnerProductSpace Interval

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

/-- The two adjacent energy graph norms on the same axis cost at most
the ninety-sixth carrier power. -/
theorem pilotRimGrid_graphProduct (c : Constants) {a : Amp} (ha : Amplitude a)
    {K M₄₇ M₄₈ : ℝ} (hK : 1 ≤ K) (h₄₇ : 0 ≤ M₄₇) (h₄₈ : 0 ≤ M₄₈)
    (hMoment₄₇ : let F := fun k : Space3 => (1+‖k‖/K)^(2*(47+1 : ℕ)) * ScalarModel.sq a k
      Integrable F ∧ (∫ k, F k) ≤ M₄₇)
    (hMoment₄₈ : let F := fun k : Space3 => (1+‖k‖/K)^(2*(48+1 : ℕ)) * ScalarModel.sq a k
      Integrable F ∧ (∫ k, F k) ≤ M₄₈) :
    xNorm 47 (toEnergy c a) * xNorm 48 (toEnergy c a) ≤
      Real.sqrt (c.hbar^2 * M₄₇ * M₄₈) * K^96 := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hQ₄₇ := (pilotRim_graphNorms_of_moment c 47 ha hK hMoment₄₇).2.2.2
  have hQ₄₈ := (pilotRim_graphNorms_of_moment c 48 ha hK hMoment₄₈).2.2.2
  have hSquare : (xNorm 47 (toEnergy c a) * xNorm 48 (toEnergy c a))^2 ≤
      (Real.sqrt (c.hbar^2 * M₄₇ * M₄₈) * K^96)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    calc
      _ ≤ (K^(2*47 : ℕ)*(c.hbar*K)*M₄₇) * (K^(2*48 : ℕ)*(c.hbar*K)*M₄₈) :=
        mul_le_mul hQ₄₇ hQ₄₈ (sq_nonneg _)
          (mul_nonneg (mul_nonneg (pow_nonneg hK₀ _) (mul_nonneg c.quantum.le hK₀)) h₄₇)
      _ = _ := by ring
  exact le_of_sq_le_sq hSquare (by positivity)

private theorem rimGrid_axis_label (c : Constants) (i : Fin 6) (K : ℝ) (f : TT) :
    ∃ z : Label, pilotChosenRimAxis c i K f = amplitude c.hbar z := by
  by_cases hi : i = 0
  · refine ⟨Real.sqrt (c.hbar/K) • (((f,0),0) : Label), ?_⟩
    simp only [pilotChosenRimAxis, ite_eq_left hi, amplitude_smul_label]
  · refine ⟨Real.sqrt (c.hbar*K) • ((0,f,0) : Label), ?_⟩
    simp only [pilotChosenRimAxis, ite_eq_right hi, amplitude_smul_label]

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

/-- The impulse depends on the rim duration and the prescribed physical depth. -/
theorem pilotRimGridImpulse_rimX (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∀ᶠ N : ℕ in atTop,
    ∀ {L : ℝ} (T : PilotPlan w P N L C), T.design.rimX = D.rimX → T.h₀ = pilotChosenPulse → 0 < T.ready →
    ∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i →
    ∀ (r : Record) (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → ‖p‖ = T.K i → ⟪y,p⟫_ℝ = 0 →
    let radius := D.depth/(8*N)
    ∀ (hr : 0 < radius)
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y radius, χrim.rOut < ‖q‖),
    let f := pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)
    T.sites i r = .rim f y p →
    ∀ θ : P.box, impulseBound (returnedAxis S P (T.arms i r) θ.val) (T.arms i r).h
      (U * (gridScale N)^48) := by
  obtain ⟨δ,hδ,hPrior⟩ := pilotRimPrior_impulse w hF hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  let ρ := D.depth/8
  have hρ : 0 < ρ := div_pos D.depthPositive (by norm_num)
  have hScheduled₄₇ (i : Fin 6) :=
    pilotRimNormalized_scheduledMoments c χrim (hi := b) J.posRadius (hκ i) hρ 48
  have hScheduled₄₈ (i : Fin 6) :=
    pilotRimNormalized_scheduledMoments c χrim (hi := b) J.posRadius (hκ i) hρ 49
  choose M₄₇ hM₄₇ hScheduled₄₇ using hScheduled₄₇
  choose M₄₈ hM₄₈ hScheduled₄₈ using hScheduled₄₈
  let cost (i : Fin 6) := Real.sqrt (c.hbar^2 * M₄₇ i * M₄₈ i)
  let M := ∑ i, cost i
  have hCost (i : Fin 6) : cost i ≤ M :=
    Finset.single_le_sum (f := cost) (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (hCost 0)
  obtain ⟨R,hR,hImpulse⟩ := hPrior B hSize V I hI hM
  let X := max (D.rimX false) (D.rimX true)
  let A := ∫ t in (0:ℝ)..1, |pilotChosenPulse t|
  have hX (j : Bool) : D.rimX j ≤ X := by
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (fun t _ => abs_nonneg _)
  let U := max 1 (R * X^48 / (47 : ℕ).factorial * A)
  refine ⟨U,le_max_left _ _,?_⟩
  have hLarge (i : Fin 6) : ∀ᶠ N : ℕ in atTop, 1 ≤ κ i * (N:ℝ)^(25/24:ℝ) := by
    have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 25/24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (hκ i)
    exact hGrow.eventually_ge_atTop 1
  intro C _
  filter_upwards [eventually_all.mpr hScheduled₄₇, eventually_all.mpr hScheduled₄₈,
    eventually_all.mpr hLarge] with N hMoment₄₇ hMoment₄₈ hLargeN
  intro L T hDesign hPulse hReady i hi hK r y p hy hb hp hTan radius hr hAnn f hSite θ
  let a := T.arms i r
  have hFrequency : T.K i = κ i * (N:ℝ)^(25/24:ℝ) := by
    simpa only [frequency, ite_eq_left hi] using hK
  have hRadius : ρ/(N:ℝ) = radius := by
    dsimp only [ρ,radius]
    rw [div_div]
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [hSite] at hWindow
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ := hWindow
  have hf : a.axis a.start = pilotChosenRimAxis c i (T.K i) f := hAxis a.start
  obtain ⟨z,hz⟩ := rimGrid_axis_label c i (T.K i) f
  have hAmp : Amplitude (pilotChosenRimAxis c i (T.K i) f) :=
    hz.symm ▸ amplitude_valid c.quantum z
  have hSmooth : SmoothEnergy (toEnergy c (a.axis a.start)) := by
    rw [hf,hz]
    exact CarrierLabels.smoothLabels c z
  have hSpec₄₇ := hMoment₄₇ i
  have hSpec₄₈ := hMoment₄₈ i
  simp only [← hFrequency,hRadius] at hSpec₄₇ hSpec₄₈
  have hCarrier : 1 ≤ T.K i := by
    rw [hFrequency]
    exact hLargeN i
  have hGraph := pilotRimGrid_graphProduct c hAmp hCarrier
    (hM₄₇ i) (hM₄₈ i) (hSpec₄₇ y p hy hb hp hTan hr hAnn i) (hSpec₄₈ y p hy hb hp hTan hr hAnn i)
  have hGraphAxis : xNorm 47 (toEnergy c (a.axis a.start)) * xNorm 48 (toEnergy c (a.axis a.start)) ≤
      M * (T.K i)^96 := by
    rw [hf]
    exact hGraph.trans (mul_le_mul_of_nonneg_right (hCost i) (pow_nonneg (zero_le_one.trans hCarrier) _))
  have hSwitch : Icc a.start a.stop ⊆ Ioo 0 P.time := fun t ht =>
    ⟨hReady.trans_le ((T.limits.2.2 i r).1.trans ht.1),
      (ht.2.trans (T.limits.2.2 i r).2.1).trans_lt T.limits.2.1⟩
  obtain ⟨hValid,hInt,g,hg,hEq,hNorm⟩ :=
    hImpulse T θ i hi r hSwitch (a.valid.2.2 a.start) hSmooth hGraphAxis
  refine ⟨hValid,hInt,g,hg,hEq,hNorm.trans ?_⟩
  rw [hDesign,hPulse, ← pilotRimCancellation_gridScale_pow]
  have hPow : (D.rimX (decide (i ≠ 0)))^48 ≤ X^48 :=
    pow_le_pow_left₀ (D.rimXPositive _).le (hX _) _
  have hCoeff : R * (D.rimX (decide (i ≠ 0)))^48 / (47 : ℕ).factorial * A ≤ U :=
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hR))
        (Nat.cast_nonneg _)) hA).trans (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right hCoeff
    (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _)

theorem pilotRimGridImpulse (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∀ᶠ N : ℕ in atTop,
    ∀ {L : ℝ} (T : PilotPlan w P N L C), T.design = D → T.h₀ = pilotChosenPulse → 0 < T.ready →
    ∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i →
    ∀ (r : Record) (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → ‖p‖ = T.K i → ⟪y,p⟫_ℝ = 0 →
    let radius := D.depth/(8*N)
    ∀ (hr : 0 < radius)
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y radius, χrim.rOut < ‖q‖),
    let f := pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)
    T.sites i r = .rim f y p →
    ∀ θ : P.box, impulseBound (returnedAxis S P (T.arms i r) θ.val) (T.arms i r).h
      (U * (gridScale N)^48) := by
  obtain ⟨δ,hδ,useGrid⟩ := pilotRimGridImpulse_rimX w hF hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨U,hU,hGrid⟩ := useGrid B hSize V I hI J D κ hκ
  refine ⟨U,hU,?_⟩
  intro C hC
  filter_upwards [hGrid C hC] with N hN
  intro L T hDesign
  exact hN T (congrArg Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
