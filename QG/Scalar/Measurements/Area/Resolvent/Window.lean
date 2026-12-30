import QG.Scalar.Measurements.Area.Resolvent.WindowUpper

/-! The physical entropy bounds on the central and upper resolvent windows. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private interval_generated_idem from QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra
open private ordinaryWindowDensity_nonneg ordinaryWindow_integrable_Ioc
  ordinaryWindow_integrable_Ioi ordinaryWindow_small ordinaryWindow_tail_point
  from QG.Scalar.Measurements.Area.Resolvent.WindowIntegrals
open private generated_adjoint_mem from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow

private theorem logWindow_length {L a : ℝ} (hL : 0 < L) :
    Real.log (L^a/L^(-a)) = 2*a*Real.log L := by
  rw [Real.log_div (Real.rpow_pos_of_pos hL _).ne' (Real.rpow_pos_of_pos hL _).ne',
    Real.log_rpow hL, Real.log_rpow hL]
  ring

private theorem lowerWindow_budget {L a γ a₀ C K s p : ℝ} (hL : 1 ≤ L)
    (ha : 0 < a) (ha₁ : a ≤ 1) (haγ : 2*a ≤ γ) (ha₀ : 2*a ≤ a₀)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : s ∈ Ioc (L^(-a)) (L^a)) (hp : p ∈ Ioc 0 (L^(-a₀))) :
    let ℓ := 1+Real.log L
    (1+s)*(K*(L⁻¹)^2*(1+|Real.log s|)^2 + 2*(1+C*ℓ)*(C*L^(-γ))) +
      s*(p*(C*ℓ)^2) ≤ (2*K+4*(1+C)*C+C^2) * L^(-a) * ℓ^2 := by
  intro ℓ
  obtain ⟨hs₀,hls,hbs,_⟩ := logWindow_points hL ha hs
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog := Real.log_nonneg hL
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; linarith
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hL₀ : 0 ≤ L^(-a) := Real.rpow_nonneg hLp.le _
  have hLog : 1+|Real.log s| ≤ ℓ := by
    dsimp only [ℓ]
    linarith [mul_le_mul_of_nonneg_right ha₁ hlog]
  have hInv : L^a*(L⁻¹)^2 ≤ L^(-a) := by
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hLp.le, ← Real.rpow_add hLp]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hCmp : L^a*L^(-γ) ≤ L^(-a) := by
    rw [← Real.rpow_add hLp]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hPen : L^a*L^(-a₀) ≤ L^(-a) := by
    rw [← Real.rpow_add hLp]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hK1 : (1+s)*(K*(L⁻¹)^2*(1+|Real.log s|)^2) ≤ 2*K*L^(-a)*ℓ^2 := by
    calc
      _ ≤ (2*L^a)*(K*(L⁻¹)^2*ℓ^2) := by gcongr
      _ = 2*K*(L^a*(L⁻¹)^2)*ℓ^2 := by ring
      _ ≤ _ := by gcongr
  have hC1 : (1+s)*(2*(1+C*ℓ)*(C*L^(-γ))) ≤ 4*(1+C)*C*L^(-a)*ℓ^2 := by
    have hCL : 1+C*ℓ ≤ (1+C)*ℓ := by linarith
    have hS : ℓ ≤ ℓ^2 := by nlinarith [mul_nonneg hℓ₀ (sub_nonneg.mpr hℓ)]
    calc
      _ ≤ (2*L^a)*(2*((1+C)*ℓ)*(C*L^(-γ))) := by gcongr
      _ = 4*(1+C)*C*(L^a*L^(-γ))*ℓ := by ring
      _ ≤ _ := by gcongr
  have hP1 : s*(p*(C*ℓ)^2) ≤ C^2*L^(-a)*ℓ^2 := by
    have hp₀ : 0 ≤ p := hp.1.le
    have hp₁ : p ≤ L^(-a₀) := hp.2
    have hs₁ : s ≤ L^a := hs.2
    calc
      _ ≤ L^a*(L^(-a₀)*(C*ℓ)^2) := by gcongr
      _ = C^2*(L^a*L^(-a₀))*ℓ^2 := by ring
      _ ≤ _ := by gcongr
  linarith only [hK1,hC1,hP1]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {I : Band}

set_option maxHeartbeats 2000000 in
/-- Mixed-state lower cost on the literal interval, uniformly over the
whole positive prior range up to the specified power of the physical scale. -/
theorem mixedCostLower_of_orbits (w : Field x) (B : FlatInverse e Barriers.modes I) (S : Set Species)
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
    (hCost : (∫ s in Ioi 0, ordinaryWindowDensity B t u s) = 2*Real.pi/c.hbar * modular I Y) :
    MixedCostLower w B S Y := by
  obtain ⟨γ,C,K,hγ,hC,hK,hTrials⟩ := physicalWindow_trials w B S A T b hBoundary
    hAssigned hYS hY t u f h hf hh hfI hhE hGram (hMoment 2)
  intro a₀ ha₀ j
  let a := min 1 (min (γ/2) (a₀/2))
  have ha : 0 < a := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haγ : 2*a ≤ γ := by linarith [(min_le_right (1 : ℝ) _).trans (min_le_left (γ/2) (a₀/2))]
  have ha₀' : 2*a ≤ a₀ := by linarith [(min_le_right (1 : ℝ) _).trans (min_le_right (γ/2) (a₀/2))]
  let W := 2*K+4*(1+C)*C+C^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let D := ordinaryWindowDensity B t u
  obtain ⟨J,hJ,hTail⟩ := ordinaryEntropy_relative_tail B t u j (hMoment (j+1))
  let M₀ : ℝ := 1 + J*(8/a)^j + 2*a*W
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  refine ⟨M₀,hM₀,?_⟩
  filter_upwards [hTrials, shifted_log_rate ha j, power_log_le ha 0 (j:ℝ), power_log_le ha 3 (j:ℝ)]
    with L hT hLog hRate₀ hRate₃
  intro p hp σ ρ hσ hρ
  let ℓ := 1+Real.log L
  let low := L^(-a)
  let high := L^a
  let U := a*Real.log L
  let El := W * low * ℓ^2
  let M := intervalAlgebra w B S L
  let v := intervalRead w B L Y x.o
  have hL : 1 ≤ L := hT.1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlo : 0 < low := Real.rpow_pos_of_pos hLp _
  have hwin : low ≤ high := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hhi : 0 < high := hlo.trans_le hwin
  have hℓ₀ : 0 ≤ ℓ := by dsimp only [ℓ]; linarith [Real.log_nonneg hL]
  have hE : 0 ≤ El := by dsimp only [El]; positivity
  have hlogEq : high = Real.exp U := (Real.rpow_def_of_pos hLp a).trans (by rw [mul_comm])
  have hU : 2 ≤ U := hLog.2.1
  have hTailU := hTail U (by linarith)
  rw [← hlogEq] at hTailU
  have hiTail : IntegrableOn D (Ioi high) := by
    have hInt : IntegrableOn (fun s => |D s|) (Ioi high) := by
      simpa only [D, ordinaryWindowDensity, one_div] using hTailU.1
    refine hInt.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact abs_of_nonneg (ordinaryWindowDensity_nonneg B t u (hhi.trans hs))
  have hiWin := ordinaryWindow_integrable_Ioc B t u (b := high) hlo.le
  have hiLow := ordinaryWindow_integrable_Ioc B t u (b := low) (a := 0) le_rfl
  have hiRest : IntegrableOn D (Ioi low) := by
    rw [← Ioc_union_Ioi_eq_Ioi hwin]
    exact hiWin.union hiTail
  have hDecomp : (∫ s in Ioi 0, D s) =
      (∫ s in Ioc 0 low, D s) + (∫ s in Ioc low high, D s) + (∫ s in Ioi high, D s) := by
    rw [← Ioc_union_Ioi_eq_Ioi hlo.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hiLow hiRest,
      ← Ioc_union_Ioi_eq_Ioi hwin, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hiWin hiTail]
    ring
  have hTk : (∫ s in Ioi high, D s) ≤ J*(8/a)^j*ℓ^(-(j:ℤ)) := by
    have hEq : (∫ s in Ioi high, D s) = ∫ s in Ioi high, |D s| := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
      exact (abs_of_nonneg (ordinaryWindowDensity_nonneg B t u (hhi.trans hs))).symm
    rw [hEq]
    have hAbs : (∫ s in Ioi high, |D s|) ≤ J*(2/U)^j := by
      simpa only [D, ordinaryWindowDensity, one_div] using hTailU.2
    refine hAbs.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hJ
    have hU₀ : 0 < U := by linarith
    refine (pow_le_pow_left₀ (div_nonneg (by norm_num) hU₀.le) ?_ _).trans hLog.2.2
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < U-1) (by linarith)
  have hZ₀ : low ≤ ℓ^(-(j:ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    simpa only [Real.rpow_zero, mul_one] using hRate₀
  have hZ₃ : low*ℓ^(3:ℕ) ≤ ℓ^(-(j:ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    have h₃ : ℓ^(3:ℝ) = ℓ^(3:ℕ) := Real.rpow_natCast ℓ 3
    rw [← h₃]
    exact hRate₃
  have hEl : El * Real.log (high/low) ≤ 2*a*W*ℓ^(-(j:ℤ)) := by
    rw [logWindow_length hLp]
    calc
      _ ≤ El*(2*a*ℓ) := by gcongr; dsimp [ℓ]; linarith
      _ = 2*a*W*(low*ℓ^(3:ℕ)) := by dsimp [El]; ring
      _ ≤ _ := by gcongr
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hv : ‖v‖ = 1 := ((w.W (dilate L (B.test Y))).norm_map _).trans ho
  have hLow s (hs : s ∈ Ioc low high) :
      ENNReal.ofReal (D s-El/s) ≤ costDensity (generated M) σ ρ s := by
    have hs₀ : 0 < s := hlo.trans hs.1
    let X := physicalPrimalOrbitTrial w (B.test Y) f hf L hLp s
    obtain ⟨hXm,hXn,hLoss,_,_,_⟩ := hT.2 hLp s hs₀
    have hFen := mixedTrial_le_costDensity hv ho hp.1.le hσ hρ hs₀ hXm
    refine (ENNReal.ofReal_le_ofReal ?_).trans hFen
    have hp₀ : 0 ≤ p := hp.1.le
    have hPen : s*(p*‖X‖^2) ≤ s*(p*(C*ℓ)^2) := by gcongr
    have hEtotal := (add_le_add hLoss hPen).trans
      (lowerWindow_budget hL ha ha₁ haγ ha₀' hC hK hs hp)
    change (areaMonopoleFockPrimalSupremum B t u s - (1+s)⁻¹)/s - El/s ≤ _
    rw [← sub_div, show (areaColumnTrial s v v x.o X-(1+s)⁻¹)/s - p*‖X‖^2 =
      (areaColumnTrial s v v x.o X-(1+s)⁻¹-s*(p*‖X‖^2))/s by field_simp]
    apply (div_le_div_iff_of_pos_right hs₀).2
    linarith only [hEtotal]
  have hM : generated M = M := interval_generated_idem _
  change _ ≤ intervalCost M σ ρ
  rw [intervalCost_resolvent, ← hM]
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    ((window_integral_lower hlo hwin D hiWin _ hLow).trans
      (lintegral_mono_set fun _ hs => hlo.trans hs.1))
  have hsm := (ordinaryWindow_small B t u hlo.le).trans hZ₀
  change (∫ s in Ioi 0, D s) = _ at hCost
  rw [← hCost, hDecomp]
  dsimp only [M₀]
  linarith only [hsm,hTk,hEl]

end QG.Scalar.Measurements.Area.Resolvent
