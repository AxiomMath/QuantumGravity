import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedPostflightJetCap
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedGluedSmooth
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedProjectedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCutoffReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedHomogeneous
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedWholeSpace

/-! The canonical weak and smooth slabs on the actual changed Einstein–scalar development. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- All ordinary cylindrical Fourier orders for the changed data
on one translated entrance bump. -/
def CarrierReopenedLocalizedWeightedMoments {c : Constants} {Q t τ : ℝ}
    {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {V W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a V W) {o : Space3} (b : ContDiffBump o) : Prop :=
  (∀ j m, MemLp (cylinderWeightedMode m (localCarrierMode (carrierBumpFourier b) (E.config j)))
    2 phaseFrequencyMeasure) ∧
  ∀ k : ReducedRate, ∀ m, MemLp (cylinderWeightedMode m
    (Fin.cases (motive := fun _ => ModeDensity)
      (localCarrierMode (carrierBumpFourier b) (E.rate (0,k.2)))
      (fun i => phaseModeDerivative Q i (localCarrierMode (carrierBumpFourier b) (E.config k.2))) k.1))
    2 phaseFrequencyMeasure

private theorem cylinderWeighted_memLp_congr {m : ℕ} {f g : ModeDensity}
    (h : (fun p : PhaseFrequency => f p.1 p.2) =ᵐ[phaseFrequencyMeasure] (fun p => g p.1 p.2))
    (hg : MemLp (cylinderWeightedMode m g) 2 phaseFrequencyMeasure) :
    MemLp (cylinderWeightedMode m f) 2 phaseFrequencyMeasure := by
  refine (memLp_congr_ae ?_).mpr hg
  filter_upwards [h] with p hp
  simp only [cylinderWeightedMode,hp]

private theorem mul_ofReal_mul_for_price {a : ℝ≥0∞} (ha : a < ∞) (b x : ℝ) :
    a * ENNReal.ofReal (b*x) = ENNReal.ofReal ((a.toReal*b)*x) := by
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal ha.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 6000000 in
/-- The same changed jet supplies all the translated entrances and a
single glued Einstein–scalar development on the entire signed interval.
The uncut comparison retains the sharp physical prices on the same
glued development, including a common cap on every coordinate word
through order three. All-order localized changed moments imply smoothness
of that same development. The scale threshold is independent of the
profile, phase, centre and derivative order. -/
theorem eventually_exists_reopenedWholeSpaceGlobalSlab_with_thirdJet_of_fourier_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {ρ T α η δ C X Y L : ℝ} (hρ : 0 < ρ) (hρT : ρ < T)
    (hα : 0 ≤ α) (hαmax : α < 1/4000) (hαη : α < η) (hηδ : η < δ) (hδ : δ < 1)
    (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 0 ≤ L) :
    ∃ B G CZ Bslab : ℝ, 0 ≤ B ∧ 0 ≤ G ∧ 0 ≤ CZ ∧ 0 ≤ Bslab ∧
      ∀ᶠ S : ℝ in atTop, S^(-1+δ) < 1 ∧
      ∀ Q : ℝ, S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
      ∃ Djet ≥ (0 : ℝ), let μ := weakScale S
      ∀ {t : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {V W : ℝ≥0∞}
        (E : CarrierReopenedFourierEntrance c Q t (-1) v Z a V W),
      V ≤ ENNReal.ofReal (X*S^α*μ^2) →
      W ≤ ENNReal.ofReal (Y*S^α*μ) →
      (∀ θ x (k : ReducedRate),
        |d4 (carrierField (E.extension θ) k.2) k.1 (-1,x)| ≤ C*μ ∧
        ∃ D, HasDerivAt (fun φ => d4 (carrierField (E.extension φ) k.2) k.1 (-1,x)) D θ ∧
          |D| ≤ C*μ) →
      (∀ j x i (d : ℕ), d ≤ 10 →
        ‖iteratedDeriv d (fun s : ℝ => (carrierPhaseMean (2*Real.pi)
          (fun θ => d4 (carrierField (E.extension θ) j) 0 (-1,x+s • axis i)) : ℂ)) 0‖ ≤
            L*(S^α*μ^2)) →
      (∀ θ, RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
        (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t)) →
      (∀ θ, (fieldsOfOfferDensity c (reopenedOfferValues c v (Z θ) t (a θ))
        (reopenedOfferRates c v (Z θ) t (a θ)) (reopenedOfferScalar v (Z θ) t)).AdmEquations c
          ProperChange.slicePotentials) →
      ∃ (F : ℝ → Development) (a₀ : Space3 → ReducedComponent → HarmonicLp 1)
        (v₀ : Space3 → ReducedRate → CylinderL2)
        (U : ∀ o, CarrierUncutEvolution c P M Q ρ (a₀ o) (v₀ o))
        (u : Space3 → ℕ → ℝ → CylinderReducedState),
        CarrierWholeSpaceSlab c ρ E.extension F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ (5*(1+ρ)+1) o →
          (F θ).1 =ᶠ[𝓝 p] ((U o).development θ).1 ∧ (F θ).2 =ᶠ[𝓝 p] ((U o).development θ).2) ∧
        (∀ o, CarrierUncutComparison S (B*S^α) (U o) (u o)) ∧
        (∀ o, ∀ᶠ n in atTop, ∀ s ∈ Icc (-ρ) ρ, ∀ k θ x,
          ‖(cylinderCutReadout n 0 θ x (u o n s (.inr k))).re‖ ≤ G*μ ∧
          ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u o n s (.inr k)))).re‖ ≤ G*Q*μ) ∧
        (∀ o (i : Axis) j l, (fun ξ => v₀ o (i.succ,j) (l,ξ)) =ᵐ[volume]
          phaseModeDerivative Q i (sourceDensity 2 (a₀ o j)) l) ∧
        (∀ o s, s ∈ Icc (-ρ) ρ → ∀ θ x,
          ‖fun j => (U o).configurationField θ j (s,x)‖ ≤ CZ*(S^η*μ^2)) ∧
        (∀ o s, s ∈ Icc (-ρ) ρ → ∀ k θ x,
          ‖(evalMode 0 (fun l ξ => (U o).state s (.inr k) (l,ξ)) θ x).re‖ ≤ G*μ) ∧
        (∀ θ, Lab.GlobalSlab c (F θ) (Ioo (-ρ) ρ) S Bslab (S^(-1+δ))) ∧
        (∀ θ (p : Four), p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (w : List Index), w ≠ [] → w.length ≤ 3 →
            ‖exteriorD4Word w (carrierField (F θ) j) p‖ ≤ Djet) ∧
        ((∀ (o : Space3) (b : ContDiffBump o),
          b.rIn = 5*(1+ρ)+1 → b.rOut = (5*(1+ρ)+1)+1 → CarrierReopenedLocalizedWeightedMoments E b) →
          (∀ o, CarrierUncutRatePrices ρ (U o).state) ∧
          ∀ θ, SmoothSlab c (F θ) (Ioo (-ρ) ρ)) := by
  let r := 5*(1+ρ)+1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr' : r < r+1 := lt_add_one r
  have hT : 0 < T := hρ.trans hρT
  obtain ⟨K,hK,hProj⟩ := exists_reopenedLocalized_projectedEntrance hr hr'
  obtain ⟨K₀,K₁,K₂,hK₀,hK₁,_,hHom⟩ := exists_reopenedLocalized_homogeneous_budgets hr hr'
  obtain ⟨A,hA,hSharp⟩ := exists_eventually_reopenedLocalized_sharp_value_phase hr hr'
    hC hX (hαmax.trans (by norm_num))
  let D := K.toReal*(X+Y)
  let B := D + (2*K.toReal*X + (1+T)*(K₀.toReal*L+2*K₁.toReal*Y))
  let A₀ := ‖(auxFourierNormalization : ℂ)‖*(K₂.toReal*L)
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg (add_nonneg hX hY)
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hDB : D ≤ B := le_add_of_nonneg_right (by positivity)
  have hB : 0 ≤ B := hD.trans hDB
  obtain ⟨G₀,W₀,hG₀,hW₀,hCut⟩ := exists_eventually_reopened_cutoff_entry_rates hA hD
    (hαmax.trans (by norm_num))
  obtain ⟨G,_,CZ,hG,_,hCZ,hUncut⟩ :=
    eventually_exists_reopenedUncut_on_priced_entrance_with_physical_prices P M hρ hρT
      hB hD hG₀ hW₀ hA₀ hα hαmax hαη
  obtain ⟨Bslab,hBslab,hGlobal⟩ :=
    eventually_reopenedWholeSpace_globalSlab_of_uncut_prices (CZ := CZ) hG hηδ hδ
  obtain ⟨rFit,hrFit,hFit⟩ := exists_carrier_closedTaylorChart P M 2
  have hSmall := tendsto_weakScale_power (b := α) (hαmax.trans (by norm_num))
  have hSmall₂ : Tendsto (fun S : ℝ => D*(S^α * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [pow_two,mul_assoc,mul_zero] using
      (hSmall.mul weakScale_tendsto_zero).const_mul D
  have hSmallEntrance := hSmall.const_mul B
  simp only [mul_zero] at hSmallEntrance
  obtain ⟨εJet,hεJet,hJet⟩ := exists_reopenedWholeSpace_thirdJet_cap c
  have hεLimit : Tendsto (fun S : ℝ => S^(-1+δ)) atTop (𝓝 0) := by
    simpa only [show -1+δ = -(1-δ) by ring] using
      (tendsto_rpow_neg_atTop (show 0 < 1-δ by linarith))
  have hWeights := eventually_reopenedUncut_uniform_weights P M hρ
  refine ⟨B,G,CZ,Bslab,hB,hG,hCZ,hBslab,?_⟩
  filter_upwards [hSharp,hCut,hUncut,hGlobal,eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_le_const zero_lt_one, hSmall.eventually_le_const zero_lt_one,
    hSmall₂.eventually_le_const hrFit, eventually_reopened_nonzero_rate_quadratic (η := α)
      (hαmax.le.trans (by norm_num)), hSmallEntrance.eventually_le_const zero_lt_one,
    hWeights, eventually_reopenedConfiguration_lt_canonicalSpeed (C := CZ) hηδ,
    hεLimit.eventually_lt_const hεJet, eventually_reopenedUncutComparison_allOrder_rates P M]
    with S hSharp hCut hUncut hGlobal hS hμ₁ hThin hVal hDivide hSmallEntrance hWeights hMargin hSmallJet hSmooth
  refine ⟨hGlobal.1,?_⟩
  intro Q hSQ hQ
  obtain ⟨H,J,hH,hJ,hWeights⟩ := hWeights Q
  obtain ⟨Djet,hDjet,hJet⟩ := hJet Q ρ hH hJ
  refine ⟨Djet,hDjet,?_⟩
  intro μ t v Z a V W E hV hW hRates hMean hReg hConstraints
  have hS₀ := zero_lt_one.trans hS
  have hQ₀ : 0 < Q := hS₀.trans_le hSQ
  have hμ := weakScale_nonneg hS.le
  let ε := S^(-1/2000 : ℝ)
  have hε₀ : 0 ≤ ε := Real.rpow_nonneg hS₀.le _
  have hε : |ε| ≤ 1 := by
    rw [abs_of_nonneg hε₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  let Re := S^α*μ^2
  let Ve := S^α*μ
  have hRe : 0 ≤ Re := by dsimp only [Re]; positivity
  have hVe : 0 ≤ Ve := by dsimp only [Ve]; positivity
  have hRV : Re ≤ Ve := mul_le_mul_of_nonneg_left
    (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ) (by positivity)
  have hV' : V ≤ ENNReal.ofReal (X*Re) :=
    hV.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Re]; ring))
  have hW' : W ≤ ENNReal.ofReal (Y*Ve) :=
    hW.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Ve]; ring))
  have hPV : K*V ≤ ENNReal.ofReal (D*Re) := by
    refine (mul_le_mul_right hV' _).trans ?_
    rw [mul_ofReal_mul_for_price hK]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) ENNReal.toReal_nonneg) hRe)
  have hPW : K*(V+W) ≤ ENNReal.ofReal (D*Ve) := by
    refine (mul_le_mul_right (add_le_add (hV'.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hRV hX))) hW') _).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hX hVe) (mul_nonneg hY hVe),
      ← add_mul, mul_ofReal_mul_for_price hK]
  have hPV₁ : K*V ≤ ENNReal.ofReal (B*S^α*μ^2) := hPV.trans
    (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc B]
      exact mul_le_mul_of_nonneg_right hDB hRe))
  have hPW₁ : K*(V+W) ≤ ENNReal.ofReal (B*S^α*μ) := hPW.trans
    (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc B]
      exact mul_le_mul_of_nonneg_right hDB hVe))
  have hKbox : K*(V+W) ≤ ENNReal.ofReal D :=
    hPW.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hD hThin))
  have hVF := hV.trans_lt ENNReal.ofReal_lt_top
  have hWF := hW.trans_lt ENNReal.ofReal_lt_top
  have hLocal (o : Space3) :
      ∃ (a₀ : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
        (U : CarrierUncutEvolution c P M Q ρ a₀ v₀) (u : ℕ → ℝ → CylinderReducedState),
        CarrierUncutComparison S (B*S^α) U u ∧
        (∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) ∧
        (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a₀ j))) ∧
        (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
          phaseModeDerivative Q i (sourceDensity 2 (a₀ j)) l) ∧
        (∀ θ x, x ∈ ball o r →
          (∀ j, evalMode Q (sourceDensity 2 (a₀ j)) θ x =
            (carrierField (E.extension θ) j (-1,x) : ℂ)) ∧
          (∀ k, evalMode Q (fun l ξ => v₀ k (l,ξ)) θ x =
            (d4 (carrierField (E.extension θ) k.2) k.1 (-1,x) : ℂ))) ∧
        (∀ᶠ n in atTop, ∀ s ∈ Icc (-ρ) ρ, ∀ k θ x,
          ‖(cylinderCutReadout n 0 θ x (u n s (.inr k))).re‖ ≤ G*μ ∧
          ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u n s (.inr k)))).re‖ ≤ G*Q*μ) ∧
        (∀ s, s ∈ Icc (-ρ) ρ → ∀ θ x,
          ‖fun j => U.configurationField θ j (s,x)‖ ≤ CZ*(S^η*μ^2)) ∧
        (∀ s, s ∈ Icc (-ρ) ρ → ∀ k θ x,
          ‖(evalMode 0 (fun l ξ => U.state s (.inr k) (l,ξ)) θ x).re‖ ≤ G*μ) ∧
        (∀ s ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l ξ => U.state s b (l,ξ))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∀ s ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l ξ => U.derivative s b (l,ξ))) 2 phaseFrequencyMeasure ≤ J) ∧
        ((∀ β : ContDiffBump o, β.rIn = r → β.rOut = r+1 →
          CarrierReopenedLocalizedWeightedMoments E β) → CarrierUncutRatePrices ρ U.state) := by
    let b : ContDiffBump o := ⟨r,r+1,hr,hr'⟩
    obtain ⟨a₀,z₀,v₀,haR,hvR,haS,hvS,_,hRate₁,hGrad,hCutGrad,hConfig₁,hZ₀,hRate,hConfig₂,
      hConfigRep,hRep,hRead⟩ := hProj o b rfl rfl E hVF hWF
    have hFit₀ : P.Fits 2 a₀ := (hFit a₀ (by
      apply (pi_norm_le_iff_of_nonneg hrFit.le).mpr
      intro j
      apply (ENNReal.ofReal_le_ofReal_iff hrFit.le).mp
      rw [ofReal_norm,← modeSourceNorm_sourceDensity 2 (a₀ j)]
      exact ((modeSourceNorm_order_mono (by decide : 2 ≤ 20) 1 _).trans
        ((hConfig₁ j).trans hPV)).trans (ENNReal.ofReal_le_ofReal hVal))).1
    have hRaw k θ x :
        |(evalMode 0 (fun l ξ => v₀ k (l,ξ)) θ x).re| ≤ A*μ ∧
        |(evalMode 0 (angularModeDerivative (fun l ξ => v₀ k (l,ξ))) θ x).re| ≤ A*μ := by
      let F := fun l ξ => v₀ k (l,ξ)
      let H : ModeDensity := Fin.cases (motive := fun _ => ModeDensity)
        (localCarrierMode (carrierBumpFourier b) (E.rate (0,k.2)))
        (fun i => phaseModeDerivative Q i (localCarrierMode (carrierBumpFourier b) (E.config k.2))) k.1
      have he (l : ℤ) : F l =ᵐ[volume] H l := cylinder_ae_section (hRep k) l
      refine ⟨?_,?_⟩
      · rw [evalMode_congr_ae 0 θ x he]
        exact (hSharp o b rfl rfl E hV hWF hRates k θ x).1
      · rw [evalMode_congr_ae 0 θ x (show ∀ l,
            angularModeDerivative F l =ᵐ[volume] angularModeDerivative H l by
          intro l
          filter_upwards [he l] with ξ hξ
          simp only [angularModeDerivative,hξ])]
        exact (hSharp o b rfl rfl E hV hWF hRates k θ x).2
    have hOrd k : eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ k (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal D := by
      have he : cylinderRescaledMode 1 4 (fun l ξ => v₀ k (l,ξ)) =
          cylinderWeightedMode 4 (fun l ξ => v₀ k (l,ξ)) := by
        funext p
        simp [cylinderRescaledMode,cylinderWeightedMode]
      exact (he ▸ hRate k (by norm_num : |(1 : ℝ)| ≤ 1) 4 (by decide)).trans hKbox
    have hCutPrice := (hCut Q hSQ).mono fun n hn k =>
      hn (v₀ k) (((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans
        (hRate₁ k)).trans (hPW.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Ve]; ring))))
        (hOrd k) (hRaw k)
    have hHomPrice (n : ℕ) (j : ReducedComponent) (s : ℝ) (hs : |s| < T) (x : Space3) := by
      have hTime : ⇑(v₀ (0,j)) =ᵐ[phaseFrequencyMeasure] fun p =>
          localCarrierMode (carrierBumpFourier b) (E.rate (0,j)) p.1 p.2 :=
        hRep (0,j)
      exact hHom o b rfl rfl E hWF j hQ₀ (mul_nonneg hL hRe)
        (hMean j) (z₀ j) (v₀ (0,j)) hTime hε n s x
    have hMeanCap :
        ‖(auxFourierNormalization : ℂ)‖*(K₂*ENNReal.ofReal (L*Re)).toReal = A₀*Re := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hL hRe)]
      dsimp only [A₀]
      ring
    have hNeg : ENNReal.ofReal (2/Q)*(K₁*W) ≤ ENNReal.ofReal ((2*K₁.toReal*Y)*Re) := by
      refine (mul_le_mul_right (mul_le_mul_right hW' _) _).trans ?_
      let J := K₁.toReal*Y
      have hJ : 0 ≤ J := mul_nonneg ENNReal.toReal_nonneg hY
      rw [mul_ofReal_mul_for_price hK₁, show ENNReal.ofReal (J*Ve) =
          ENNReal.ofReal J*ENNReal.ofReal (μ*S^α) by
        rw [← ENNReal.ofReal_mul hJ]
        congr 1
        dsimp only [Ve]
        ring, mul_left_comm]
      refine (mul_le_mul_right (hDivide Q hSQ) _).trans ?_
      rw [← show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul hJ]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ J*(2*Re) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg μ) (Real.one_le_rpow hS.le hα)) (by norm_num)) hJ
        _ = _ := by dsimp only [J]; ring
    have hHCap (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-T) T) (j : ReducedComponent) :
        ‖cylinderCutRescaledWeight ε 5 n
          (cylinderCutWaveCos Q n s (cylinderCut n (z₀ j)) - cylinderCut n (z₀ j) +
            cylinderCutWaveSine Q n s (cylinderCut n (v₀ (0,j))))‖ₑ ≤
          ENNReal.ofReal (B*S^α*μ^2) := by
      have ht := abs_lt.mpr hs
      refine (hHomPrice n j s ht 0).1.trans ?_
      refine (add_le_add
        (mul_le_mul_right ((hZ₀ j hε).trans (mul_le_mul_right hV' K)) 2)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ht.le))
          (add_le_add le_rfl hNeg))).trans ?_
      rw [mul_ofReal_mul_for_price hK, mul_ofReal_mul_for_price hK₀,
        ← show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1+T : ℝ)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc B]
      dsimp only [B]
      nlinarith only [mul_nonneg hD hRe]
    have hInput : ∀ᶠ n : ℕ in atTop,
        (∀ k (p : Space3 × ℝ),
          |(cylinderCutReadout n 0 p.2 p.1 (v₀ k)).re| ≤ G₀*μ ∧
          |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (v₀ k))).re| ≤ G₀*Q*μ) ∧
        (∀ k (p : Space3 × ℝ) i,
          |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (v₀ k))).re| ≤ W₀*S^α*μ) ∧
        (∀ j s, |s| < T → ∀ x : Space3,
          |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (cylinderCut n (v₀ (0,j)))) s x| ≤ A₀*Re ∧
          ∀ i : Axis, |carrierCutRealMeanGradient n
            (fun y => cylinderCutWaveSine Q n y (cylinderCut n (v₀ (0,j)))) (s,x) (axis i)| ≤ A₀*Re) ∧
        (∀ s ∈ Ioo (-T) T, ∀ j, ‖cylinderCutRescaledWeight ε 5 n
          (cylinderCutWaveCos Q n s (cylinderCut n (z₀ j)) - cylinderCut n (z₀ j) +
            cylinderCutWaveSine Q n s (cylinderCut n (v₀ (0,j))))‖ₑ ≤ ENNReal.ofReal (B*S^α*μ^2)) ∧
        (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) :=
      hCutPrice.mono fun n hn => ⟨fun k p => (hn k p).1, fun k p => (hn k p).2,
        fun j s hs x => by simpa only [hMeanCap] using (hHomPrice n j s hs x).2,
        hHCap n, fun j i => hCutGrad n i j⟩
    have haPrice (j : ReducedComponent) := (modeSourceNorm_order_mono (by decide : 8 ≤ 20) 1 _).trans
      ((hConfig₁ j).trans hPV₁)
    have haHigh (j : ReducedComponent) := (hConfig₂ j hε).trans hPV₁
    have hvHigh (k : ReducedRate) := (hRate k hε 5 (by decide)).trans hPW₁
    obtain ⟨U,u,hU,hAdm,hSharpU,_,_,hReadU⟩ := hUncut Q hSQ hQ a₀ z₀ v₀ haR haS hvR hvS hFit₀
      haPrice haHigh hvHigh hGrad (fun i j => hOrd (i.succ,j)) hInput
    have haSmall (j : ReducedComponent) : ‖a₀ j‖ ≤ μ := by
      have hj : ‖a₀ j‖ ≤ B*S^α*μ^2 := by
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        rw [ofReal_norm,← modeSourceNorm_sourceDensity 2 (a₀ j)]
        exact (modeSourceNorm_order_mono (by decide : 2 ≤ 8) 1 _).trans (haPrice j)
      refine hj.trans ?_
      rw [show B*S^α*μ^2 = (B*(S^α*μ))*μ by ring]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmallEntrance hμ
    have hReserve : 0 ≤ B*S^α := mul_nonneg hB (by positivity)
    obtain ⟨hStateHigh,hTimeHigh⟩ :=
      hWeights hReserve haSmall haHigh hvHigh haR haS hU
    have hAllRates (hMoments : ∀ β : ContDiffBump o, β.rIn = r → β.rOut = r+1 →
        CarrierReopenedLocalizedWeightedMoments E β) := by
      obtain ⟨hValMoments,hRateMoments⟩ := hMoments b rfl rfl
      exact hSmooth hSQ hρ hReserve hU haSmall haHigh haR haS hGrad
        (fun j m => cylinderWeighted_memLp_congr (hConfigRep j) (hValMoments j m))
        (fun k m => cylinderWeighted_memLp_congr (hRep k) (hRateMoments k m))
    exact ⟨a₀,v₀,U,u,hU,hAdm,haR,hGrad,hRead,
      hSharpU.mono (fun n hn s hs => (hn s hs).1),
      (fun s hs => (hReadU s hs).1), (fun s hs k θ x => ((hReadU s hs).2.1 k θ x).1),
      hStateHigh,hTimeHigh,hAllRates⟩
  choose a₀ v₀ U u hU hAdm hReal hSpatial hRead hCutPrices hConfigU hRateU hStateHigh hTimeHigh
    hAllRates using hLocal
  obtain ⟨F,hF,hGerms⟩ := E.wholeSpace_of_local_comparisons hρ U hU hReal hSpatial
    hReg hConstraints hAdm (fun o θ x hx => (hRead o θ x hx).1)
    (fun o θ x hx => (hRead o θ x hx).2)
  have hConfigSmall o s hs θ x := (hConfigU o s hs θ x).trans_lt (hMargin.trans hSmallJet)
  refine ⟨F,a₀,v₀,U,u,hF,hGerms,hU,hCutPrices,hSpatial,hConfigU,hRateU,
    hGlobal.2 U hU hSpatial hF hGerms hConfigU hRateU,
    hJet U hU hReal hSpatial hF hGerms hStateHigh hTimeHigh hConfigSmall,
    fun hMoments => ?_⟩
  have hAll o := hAllRates o (hMoments o)
  exact ⟨hAll,hF.reopened_smoothSlab_of_rate_prices U hU hReal hSpatial hGerms hAll⟩

end QG.Scalar.Geometry.AuxiliaryPrice
