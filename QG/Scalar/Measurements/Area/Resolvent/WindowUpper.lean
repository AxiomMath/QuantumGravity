import QG.Scalar.Measurements.Area.Resolvent.WindowIntegrals
import QG.Scalar.Measurements.Area.Rare

/-! Ground relative cost through a fixed power of the log-resolvent coordinate. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private interval_generated_idem from QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra
open private ordinaryWindowDensity_nonneg ordinaryWindow_integrable_Ioc
  ordinaryWindow_integrable_Ioi ordinaryWindow_tail_point
  from QG.Scalar.Measurements.Area.Resolvent.WindowIntegrals
open private baseline_le_supremum from QG.Scalar.Measurements.Area.Resolvent.WindowTrials
open private generated_adjoint_mem from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow
open private area_lintegral_const_div from QG.Scalar.Measurements.Area.Resolvent.AreaResolventWindow

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {I : Band}

/-- Upper endpoint in the original resolvent parameter. -/
def physicalWindowUpperCutoff (d L : ℝ) : ℝ := Real.exp (4*(1+Real.log L)^d)

private theorem upperWindow_budget {L a γ C s : ℝ} (hL : 1 ≤ L) (ha : 0 < a)
    (haγ : 2*a ≤ γ) (hC : 0 ≤ C) (hs : s ∈ Ioc (L^(-a)) (L^a)) :
    let d := (1+Real.sqrt s)*(C*L^(-γ))
    4*d+2*d^2 ≤ (8*C+8*C^2)*L^(-a) := by
  intro d
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hB : 1 ≤ L^a := Real.one_le_rpow hL ha.le
  have hA : L^(-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr ha.le)
  have hPow : L^a*L^(-γ) ≤ L^(-a) := by
    rw [← Real.rpow_add hLp]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdB : d ≤ 2*C*L^(-a) := by
    have hS := (logWindow_points hL ha hs).2.2.2
    dsimp only [d]
    calc
      _ ≤ (2*L^a)*(C*L^(-γ)) := by gcongr; linarith
      _ = 2*C*(L^a*L^(-γ)) := by ring
      _ ≤ _ := by gcongr
  have hSq : d^2 ≤ (2*C)^2*L^(-a) := by
    refine (pow_le_pow_left₀ hd hdB _).trans ?_
    rw [mul_pow]
    gcongr
    nlinarith [mul_nonneg (Real.rpow_nonneg hLp.le (-a)) (sub_nonneg.mpr hA)]
  nlinarith only [hdB,hSq]

set_option maxHeartbeats 2000000 in
/-- Central dual trials followed by one fixed dual bound the physical upper
cost to the prescribed log-resolvent cutoff, at every inverse logarithmic rate. -/
theorem groundCost_through_window (w : Field x) (B : FlatInverse e Barriers.modes I) (S : Set Species)
    (A : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    {Y : Profile} (hYS : chosen S Y) (hY : smoothList Y I.range)
    (t : ℝ) (u : areaMonopolePhysicalLogitRealSpan B t) (f h : ℝ → Amp)
    (hf : OrbitBounds c f) (hh : OrbitBounds c h)
    (hfI : ∀ L : ℝ, 0 < L → ∀ r, unitaryOp (w.W (dilate L (f r))) ∈ intervalAlgebra w B S L)
    (hhE : ∀ r Z, chosen S Z → smoothList Z I.range → (pairAmp (h r) (B.test Z)).im = 0)
    (hGram : ∀ i j, ⟪ampLp (orbitLabels (B.test Y) f h i), ampLp (orbitLabels (B.test Y) f h j)⟫_ℂ =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u j)⟫_ℂ)
    (hMoment : ∀ k : ℕ, Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^k) (areaMonopoleLogitMeasure c))
    (hCost : (∫ s in Ioi 0, ordinaryWindowDensity B t u s) = 2*Real.pi/c.hbar * modular I Y)
    (d : ℝ) (hd : 1 ≤ d) (j : ℕ) :
    ∃ M₀ > (0 : ℝ), ∀ᶠ L in atTop, ∀ σ ω,
      displaced w B L Y σ → (∀ X, ω.read X = ev x.o X) →
      (∫⁻ s in Ioc 0 (physicalWindowUpperCutoff d L), costDensity (intervalAlgebra w B S L) σ ω s) ≤
        ENNReal.ofReal (2*Real.pi/c.hbar * modular I Y + M₀*(1+Real.log L)^(-(j:ℤ))) := by
  obtain ⟨γ,C,K,hγ,hC,hK,hTrials⟩ := physicalWindow_trials w B S A T b hBoundary
    hAssigned hYS hY t u f h hf hh hfI hhE hGram (hMoment 2)
  let a := min 1 (γ/2)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haγ : 2*a ≤ γ := by linarith [min_le_right (1 : ℝ) (γ/2)]
  obtain ⟨m,hm⟩ := exists_nat_ge d
  let n := j+m
  obtain ⟨J,hJ,hTail⟩ := ordinaryPrimal_tail B t u n (hMoment (n+1))
  obtain ⟨_,_,hUTail⟩ := ordinaryEntropy_relative_tail B t u 0 (hMoment 1)
  let D := ordinaryWindowDensity B t u
  let S₀ := 2*Real.pi/c.hbar * modular I Y
  have hDI : IntegrableOn D (Ioi 0) :=
    ordinaryWindow_integrable_Ioi B t u (Real.exp_pos 1) (by
      simpa only [ordinaryWindowDensity, one_div] using (hUTail 1 le_rfl).1)
  have hS₀ : 0 ≤ S₀ := by
    change 0 ≤ 2*Real.pi/c.hbar * modular I Y
    rw [← hCost]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
      ordinaryWindowDensity_nonneg B t u hs)
  let W := 8*C+8*C^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let K₀ : ℝ := J*(8/a)^n+W
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  let M₀ : ℝ := 1 + 2*a*W + 4*K₀
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  refine ⟨M₀,hM₀,?_⟩
  filter_upwards [hTrials, shifted_log_rate ha n, power_log_le ha 0 (j:ℝ),
    power_log_le ha 1 (j:ℝ), power_log_le ha 0 (n:ℝ)] with L hT hRate hRate₀ hRate₁ hRateN
  intro σ ω hσ hω
  let ℓ := 1+Real.log L
  let low := L^(-a)
  let high := L^a
  let U := a*Real.log L
  let cap := physicalWindowUpperCutoff d L
  let El := W*low
  let M := intervalAlgebra w B S L
  let v := intervalRead w B L Y x.o
  have hL : 1 ≤ L := hT.1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hU : 2 ≤ U := hRate.2.1
  have hlo : 0 < low := Real.rpow_pos_of_pos hLp _
  have hLlog := Real.log_nonneg hL
  have hℓ : 1 ≤ ℓ := by dsimp only [ℓ]; linarith
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hRpow (k : ℕ) : 0 ≤ ℓ^(-(k:ℤ)) := by positivity
  have hWin : low < high := by
    have hh : 0 < Real.log L := (mul_pos_iff_of_pos_left ha).mp (by linarith : 0 < U)
    have hL₁ : 1 < L := (Real.log_pos_iff hLp.le).mp hh
    exact Real.rpow_lt_rpow_of_exponent_lt hL₁ (by linarith)
  have hHi : 0 < high := hlo.trans hWin
  have hHighEq : high = Real.exp U := by
    change L^a = Real.exp (a*Real.log L)
    rw [Real.rpow_def_of_pos hLp, mul_comm]
  have hLowEq : low = Real.exp (-U) := by
    change L^(-a) = Real.exp (-(a*Real.log L))
    rw [Real.rpow_def_of_pos hLp]
    congr 1
    ring
  have hCap : high ≤ cap := by
    rw [hHighEq]
    apply Real.exp_le_exp.mpr
    have hUℓ : U ≤ ℓ := by
      dsimp [U,ℓ]
      linarith [mul_le_mul_of_nonneg_right ha₁ hLlog]
    have hPow : ℓ ≤ ℓ^d := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hℓ hd
    change U ≤ 4*ℓ^d
    exact hUℓ.trans (hPow.trans (by linarith [hℓ.trans hPow]))
  have hRateJ : low ≤ ℓ^(-(j:ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    simpa only [Real.rpow_zero, mul_one] using hRate₀
  have hRateJ' : low*ℓ ≤ ℓ^(-(j:ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    simpa only [Real.rpow_one] using hRate₁
  have hRateN' : low ≤ ℓ^(-(n:ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    simpa only [Real.rpow_zero, mul_one] using hRateN
  have hEl : 0 ≤ El := by dsimp only [El]; positivity
  have hElLog : El * Real.log (high/low) ≤ 2*a*W*ℓ^(-(j:ℤ)) := by
    rw [hHighEq,hLowEq, Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    calc
      _ = 2*a*W*(low*Real.log L) := by dsimp [El,U]; ring
      _ ≤ 2*a*W*(low*ℓ) := by gcongr; dsimp only [ℓ]; linarith
      _ ≤ _ := by gcongr
  have hCentralInt : (∫ s in Ioc low high, D s) ≤ S₀ := by
    change (∫ s in Ioc low high, D s) ≤ 2*Real.pi/c.hbar * modular I Y
    rw [← hCost]
    apply setIntegral_mono_set hDI
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => ordinaryWindowDensity_nonneg B t u hs
    · exact ae_of_all _ fun _ hs => hlo.trans hs.1
  have hTailU := hTail (U-1) (by linarith)
  have hPB : areaMonopoleFockPrimalSupremum B t u high ≤ J*(8/a)^n*ℓ^(-(n:ℤ)) := by
    rw [hHighEq]
    exact (ordinaryWindow_tail_point B t u hTailU.1 hTailU.2).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRate.2.2 hJ)
  let P := areaMonopoleFockPrimalSupremum B t u high
  have hP : 0 ≤ P := (inv_nonneg.mpr (by positivity : 0 ≤ 1+high)).trans (baseline_le_supremum B t u hHi)
  have hPEl : P+El ≤ K₀*ℓ^(-(n:ℤ)) := by
    have hh := add_le_add hPB (mul_le_mul_of_nonneg_left hRateN' hW)
    dsimp only [P,El,K₀]
    linarith only [hh]
  have hLog : Real.log (cap/high) ≤ 4*ℓ^(m:ℕ) := by
    change Real.log (Real.exp (4*ℓ^d)/high) ≤ _
    rw [hHighEq, Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    have hdPow : ℓ^d ≤ ℓ^(m:ℕ) := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hℓ hm
    linarith
  have hLog₀ : 0 ≤ Real.log (cap/high) := Real.log_nonneg ((le_div_iff₀ hHi).2 (by simpa using hCap))
  have hFix : (P+El)*Real.log (cap/high) ≤ 4*K₀*ℓ^(-(j:ℤ)) := by
    have hProd : ℓ^(-(n:ℤ))*ℓ^(m:ℕ) = ℓ^(-(j:ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (zero_lt_one.trans_le hℓ))]
      congr 1
      simp [n]
    calc
      _ ≤ (K₀*ℓ^(-(n:ℤ)))*(4*ℓ^(m:ℕ)) := mul_le_mul hPEl hLog hLog₀ (by positivity)
      _ = _ := by rw [mul_assoc, mul_left_comm (ℓ^(-(n:ℤ))) 4, hProd]; ring
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hv : ‖v‖ = 1 := ((w.W (dilate L (B.test Y))).norm_map _).trans ho
  have hM : generated M = M := interval_generated_idem _
  have hUpper (s : ℝ) (hs : s ∈ Ioc low high) :
      costDensity (generated M) σ ω s ≤ ENNReal.ofReal (D s+El/s) := by
    have hs₀ := hlo.trans hs.1
    let Q := physicalDualOrbitTrial w h hh L hLp s
    obtain ⟨_,_,_,hQm,_,hQ⟩ := hT.2 hLp s hs₀
    have hQuad : ‖v-Q x.o‖^2 + s⁻¹*‖Q.adjoint v‖^2 ≤ areaMonopoleFockPrimalSupremum B t u s + El :=
      hQ.trans (add_le_add le_rfl (upperWindow_budget hL ha haγ hC hs))
    have h := costDensity_le_of_trial hv ho hσ hω hs₀ (b := areaMonopoleFockPrimalSupremum B t u s + El)
      (fun Z hZ => by
        rw [hM] at hZ
        exact (areaColumnTrial_dual_le hs₀ v v x.o Z Q (hQm _ (generated_adjoint_mem hZ)).star_left).trans hQuad)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [D,ordinaryWindowDensity]
    ring_nf
    rfl
  have hF (s : ℝ) (hs : s ∈ Ioc high cap) :
      costDensity (generated M) σ ω s ≤ ENNReal.ofReal ((P+El)/s) := by
    have hs₀ := hHi.trans hs.1
    let Q := physicalDualOrbitTrial w h hh L hLp high
    obtain ⟨_,_,_,hQm,_,hQ⟩ := hT.2 hLp high hHi
    have hQuad : ‖v-Q x.o‖^2 + high⁻¹*‖Q.adjoint v‖^2 ≤ P+El :=
      hQ.trans (add_le_add le_rfl (upperWindow_budget hL ha haγ hC ⟨hWin,le_rfl⟩))
    have h := costDensity_le_of_trial hv ho hσ hω hs₀ (b := P+El) (fun Z hZ => by
      rw [hM] at hZ
      exact (areaColumnTrial_dual_le hs₀ v v x.o Z Q (hQm _ (generated_adjoint_mem hZ)).star_left).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hs₀ hHi).2 hs.1.le)
          (sq_nonneg _))).trans hQuad))
    exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hs₀.le))
  have hIntS : (∫⁻ s in Ioc 0 low, costDensity (generated M) σ ω s) ≤ ENNReal.ofReal (ℓ^(-(j:ℤ))) :=
    (costDensity_small hv ho hσ hω low).trans (ENNReal.ofReal_le_ofReal hRateJ)
  have hIntM : (∫⁻ s in Ioc low high, costDensity (generated M) σ ω s) ≤
      ENNReal.ofReal (S₀+2*a*W*ℓ^(-(j:ℤ))) :=
    (window_integral_upper hlo hWin.le hEl D (ordinaryWindow_integrable_Ioc B t u hlo.le)
      (fun s hs => ordinaryWindowDensity_nonneg B t u (hlo.trans hs.1)) _ hUpper).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hCentralInt hElLog))
  have hIntF : (∫⁻ s in Ioc high cap, costDensity (generated M) σ ω s) ≤
      ENNReal.ofReal (4*K₀*ℓ^(-(j:ℤ))) := by
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hF s hs)).trans ?_
    rw [area_lintegral_const_div hHi hCap (add_nonneg hP hEl)]
    exact ENNReal.ofReal_le_ofReal hFix
  change (∫⁻ s in Ioc 0 cap, costDensity M σ ω s) ≤ ENNReal.ofReal (S₀+M₀*ℓ^(-(j:ℤ)))
  rw [← Ioc_union_Ioc_eq_Ioc (hlo.le.trans hWin.le) hCap, ← Ioc_union_Ioc_eq_Ioc hlo.le hWin.le, ← hM]
  refine (lintegral_union_le _ _ _).trans ((add_le_add (lintegral_union_le _ _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add hIntS hIntM) hIntF).trans_eq ?_
  rw [← ENNReal.ofReal_add (hRpow j) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [M₀]
  ring

/-- The ground upper cost follows once the remaining physical tail beyond
the prescribed log cutoff has every inverse logarithmic rate. -/
theorem groundCostUpper_of_window (w : Field x) (B : FlatInverse e Barriers.modes I) (S : Set Species)
    (Y : Profile) (d : ℝ)
    (hWindow : ∀ j : ℕ, ∃ M > (0 : ℝ), ∀ᶠ L in atTop, ∀ σ ω,
      displaced w B L Y σ → (∀ X, ω.read X = ev x.o X) →
      (∫⁻ s in Ioc 0 (physicalWindowUpperCutoff d L), costDensity (intervalAlgebra w B S L) σ ω s) ≤
        ENNReal.ofReal (2*Real.pi/c.hbar * modular I Y + M*(1+Real.log L)^(-(j:ℤ))))
    (hTail : ∀ j : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L in atTop, ∀ σ ω,
      displaced w B L Y σ → (∀ X, ω.read X = ev x.o X) →
      (∫⁻ s in Ioi (physicalWindowUpperCutoff d L), costDensity (intervalAlgebra w B S L) σ ω s) ≤
        ENNReal.ofReal (K*(1+Real.log L)^(-(j:ℤ)))) :
    GroundCostUpper w B S Y := by
  intro j
  obtain ⟨M,hM,hW⟩ := hWindow j
  obtain ⟨K,hK,hT⟩ := hTail j
  refine ⟨M+K,add_pos_of_pos_of_nonneg hM hK,?_⟩
  filter_upwards [hW,hT,eventually_ge_atTop (1 : ℝ)] with L hW hT hL
  intro σ ω hσ hω
  let ℓ := 1+Real.log L
  have hℓ : 0 ≤ ℓ := by dsimp only [ℓ]; linarith [Real.log_nonneg hL]
  have hm : 0 ≤ 2*Real.pi/c.hbar * modular I Y := by
    have hAB : I.A ≤ I.B := by unfold Band.A Band.B; linarith [I.inside.1]
    refine mul_nonneg (by positivity [c.quantum]) (tsum_nonneg fun j => ?_)
    apply intervalIntegral.integral_nonneg hAB
    intro r hr
    exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2))
      (sub_nonneg.mpr hAB)) (sq_nonneg _)
  rw [intervalCost_resolvent, ← Ioc_union_Ioi_eq_Ioi (Real.exp_pos _).le]
  refine (lintegral_union_le _ _ _).trans ((add_le_add (hW σ ω hσ hω) (hT σ ω hσ hω)).trans_eq ?_)
  change ENNReal.ofReal (2*Real.pi/c.hbar * modular I Y+M*ℓ^(-(j:ℤ))) +
    ENNReal.ofReal (K*ℓ^(-(j:ℤ))) = _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [ℓ]
  ring

end QG.Scalar.Measurements.Area.Resolvent
