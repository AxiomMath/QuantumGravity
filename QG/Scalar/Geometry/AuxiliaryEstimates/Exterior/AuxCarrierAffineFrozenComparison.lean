import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenCoefficientReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenSigned
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncut
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRowBounds
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedFrozenTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenProducts

/-! All-order rate persistence of the exact global affine cutoff limit.
The common coefficient neighborhood is chosen before any order. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleProducts
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private massTaylor_readout_mem_eball_of_fits from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
open private affineEnergyNorm_unweighted_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenForcing

private theorem affineModeSourceNorm_zero_le {s : ℕ} (a : HarmonicLp 1) :
    modeSourceNorm 0 1 (sourceDensity s a) ≤ ‖a‖ₑ := by
  exact (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_eq (modeSourceNorm_sourceDensity s a)

private theorem affineReadout_norm_le (s : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (Q θ : ℝ) (x : Space3) :
    ‖(fun j => (evalMode Q (sourceDensity s (a j)) θ x).re)‖ ≤
      ‖auxFourierNormalization‖ * ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro j
  refine (Complex.abs_re_le_norm _).trans ?_
  have h := evalMode_enorm_le (s := 0) Q θ x
    (fun l => (sourceDensity_measurable s (a j) l).aestronglyMeasurable)
  have hNj : modeSourceNorm 0 1 (sourceDensity s (a j)) ≤ ‖a‖ₑ :=
    (affineModeSourceNorm_zero_le (a j)).trans (enorm_le_iff_norm_le.mpr (norm_le_pi_norm a j))
  have hR := (h.trans (mul_le_mul' le_rfl hNj))
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, ← ofReal_norm a, ← ENNReal.ofReal_mul (norm_nonneg _)] at hR
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hR

private theorem affineHigh_sup_le (n : ℕ) (u : CylinderReducedState) {H : ℝ≥0∞}
    (hH : H < ∞)
    (hU : ∀ j : ReducedComponent, eLpNorm (cylinderWeightedMode 5 (fun l ξ => u (.inl j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ H) :
    ENNReal.ofReal (carrierReachedConfigurationHigh 1 3 n u) ≤ H := by
  rw [← ENNReal.ofReal_toReal hH.ne]
  apply ENNReal.ofReal_le_ofReal
  apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
  intro j
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ofReal_norm,ENNReal.ofReal_toReal hH.ne,enorm_cylinderCutRescaledWeight_eq_projected]
  refine (carrierRescaledNorm_cut_le 1 3 n (u (.inl j))).trans ?_
  rw [carrierRescaledNorm_one_eq_weighted, ← carrierRootMode_one_even]
  refine (eLpNorm_carrierRootMode_mono_order 1 (by decide : 2*3 ≤ 2*5)
    (Lp.stronglyMeasurable (u (.inl j))).measurable 2).trans ?_
  rw [carrierRootMode_one_even 5]
  exact hU j

private theorem affineSpacetime_low_prices (H V : ℝ≥0∞) (hH : H < ∞) (hV : V < ∞) :
    ∃ R : ℝ≥0∞, R < ∞ ∧ ∀ (f g : CylinderL2),
      eLpNorm (cylinderWeightedMode 5 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ H →
      eLpNorm (cylinderWeightedMode 2 (fun l ξ => g (l,ξ))) 2 phaseFrequencyMeasure ≤ V →
      eLpNorm (carrierRootMode 1 1 f) 1 phaseFrequencyMeasure ≤ R ∧
      eLpNorm g 1 phaseFrequencyMeasure ≤ R ∧ eLpNorm g 2 phaseFrequencyMeasure ≤ R := by
  obtain ⟨K,hK,hHolder⟩ := exists_carrierRootMode_one_le_cylinderWeighted
  let R := K*H + (K*V+V)
  refine ⟨R,ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hK hH,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hK hV,hV⟩⟩,?_⟩
  intro f g hf hg
  have hZero : carrierRootMode 1 0 g = ⇑g := by
    funext p
    simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
  refine ⟨?_,?_,?_⟩
  · exact ((hHolder 1 5 (by decide) f (Lp.stronglyMeasurable f).measurable).trans
      (mul_le_mul' le_rfl hf)).trans le_self_add
  · rw [← hZero]
    exact ((hHolder 0 2 (by decide) g (Lp.stronglyMeasurable g).measurable).trans
      (mul_le_mul' le_rfl hg)).trans (le_self_add.trans (le_add_of_nonneg_left bot_le))
  · exact ((affineEnergyNorm_unweighted_le 4 (Lp.stronglyMeasurable g).measurable).trans
      (by unfold carrierRootNorm; rw [show 4 = 2*2 from rfl,carrierRootMode_one_even]; exact hg)).trans
      ((le_add_of_nonneg_left bot_le : V ≤ K*V+V).trans (le_add_of_nonneg_left bot_le))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 8500000 in
/-- An admitted global affine comparison inherits every finite ordinary
weighted rate order on the whole closed signed interval. -/
theorem eventually_carrierAffineUncutComparison_allOrder_rates {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ S : ℝ in atTop, ∀ {Q ρ : ℝ}, S ≤ Q → 0 < ρ →
      ∀ {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
        {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      CarrierUncutComparison S B U u →
      (∀ j, ‖a j‖ ≤ B*weakScale S) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
      (∀ j m, modeSourceNorm m 1 (sourceDensity 2 (a j)) < ∞) →
      (∀ k m, eLpNorm (cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ))) 2
        phaseFrequencyMeasure < ∞) →
      ∀ m : ℕ, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
        eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inr k) (l,ξ))) 2
          phaseFrequencyMeasure ≤ H := by
  classical
  obtain ⟨δa,hδa,hδaFin,hCoef⟩ := exists_cylinderUndividedCoefficient_affine_fixed_scale P M
  obtain ⟨δm,hδm,hMass⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M 2
    (η := 1/12) (by norm_num)
  obtain ⟨δp,J,hδp,hJ,hPhys⟩ := exists_reached_cylinderUndividedCoefficient_physical_prices c
  let δ := min δa.toReal (min δm (δp/(‖auxFourierNormalization‖+1)))
  have hδ : 0 < δ := lt_min (ENNReal.toReal_pos hδa.ne' hδaFin.ne)
    (lt_min hδm (div_pos hδp (by positivity)))
  have hδm' : δ ≤ δm := (min_le_right _ _).trans (min_le_left _ _)
  have hδp' : δ ≤ δp/(‖auxFourierNormalization‖+1) := (min_le_right _ _).trans (min_le_right _ _)
  let h := ENNReal.ofReal δ
  have hh : h ≤ δa := (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
    (ENNReal.ofReal_toReal hδaFin.ne)
  have hh₀ : h ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M (s := 2)
    (by decide) (le_max_left (1 : ℝ) B) hδ
  filter_upwards [hFit,eventually_ge_atTop (1 : ℝ)] with S hFit hS
  intro Q ρ hSQ hρ a v₀ U u Cmp ha haReal haSym hGrad haH hvH m
  let r := max 1 m
  have hr : 0 < r := by dsimp [r]; omega
  let I := Icc (-ρ) ρ
  let Z n t := configurationSources 2 n a (u n t)
  let z n t θ x := reachedConfigurationReadout 2 n Q θ x a (u n t)
  let C n t := cylinderUndividedCoefficient P M 2 (Z n t)
  let C₀ := cylinderUndividedCoefficient P M 2 a
  let vel n t := cylinderCompressedField P M 2 n Q a (u n t)
  have hQ : 1 ≤ Q := hS.trans hSQ
  have hμ := weakScale_nonneg hS
  have haW (j : ReducedComponent) : ‖a j‖ ≤ max 1 B * weakScale S :=
    (ha j).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hμ)
  have haFit : ‖a‖ < δ ∧ P.Fits 2 a ∧ M.Fits 2 a := by
    have hZ₀ : configurationSources 2 0 a 0 = a := by
      funext j
      simp [configurationSources]
    have hZero : carrierReachedConfigurationHigh (S ^ (-1/2000 : ℝ)) 5 0 0 = 0 := by
      simp [carrierReachedConfigurationHigh]
    obtain ⟨hs,hp,hm,_⟩ := hFit 0 a 0 haW (by rw [hZero]; positivity)
    exact ⟨hZ₀ ▸ hs,hZ₀ ▸ hp,hZ₀ ▸ hm⟩
  have hRows : ∀ᶠ n in atTop, (u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k))) ∧
      ∀ t ∈ I, CarrierReachedCutoffAt P M S Q n B a (u n) t ∧
        (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u n t (.inl j))) ∧
        (‖Z n t‖ < δ ∧ P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t)) := by
    refine Cmp.reached.mono fun n hn => ⟨hn.1,fun t ht => ?_⟩
    obtain ⟨hRt,hGt⟩ := hn.2 t ht
    have hCap := (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg (weakScale S)))).trans
      hRt.configurationCap
    obtain ⟨hZ,hP,hM,_⟩ := hFit n a (u n t) haW hCap
    exact ⟨hRt,hGt,hZ,hP,hM⟩
  have hMassSplit n t (hZ : ‖Z n t‖ < δ) :
      ‖C₀ none‖ + ‖C n t none-C₀ none‖ ≤ 1/4 := by
    have hma := (hMass a (haFit.1.trans_le hδm')).1
    have hmz := (hMass (Z n t) (hZ.trans_le hδm')).1
    change ‖C₀ none‖ ≤ 1/12 at hma
    change ‖C n t none‖ ≤ 1/12 at hmz
    linarith only [hma,hmz,norm_sub_le (C n t none) (C₀ none)]
  have hCharts (b : ReducedComponent → HarmonicLp 1)
      (hb : P.Fits 2 b) (hm : M.Fits 2 b)
      (hReal : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (b j))) :
      ∀ θ x, ∃ v : ReducedComponent → ℝ,
        (∀ j, evalMode 0 (sourceDensity 2 (b j)) θ x = (v j : ℂ)) ∧
        (∀ i, v ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) ∧
        v ∈ eball (0 : ReducedComponent → ℝ) M.radius :=
    fun θ x => ⟨_,fun j => evalMode_eq_ofReal_re (hReal j) θ x,
      fun i => reducedTaylor_readout_mem_eball_of_fits P 2 b hb 0 θ x i,
      massTaylor_readout_mem_eball_of_fits M 2 b hm 0 θ x⟩
  have hCoeffs (q : ℕ) :
      ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ n t, (u n t).FourierReal →
      ‖Z n t‖ < δ → P.Fits 2 (Z n t) → M.Fits 2 (Z n t) → ∀ k,
      eLpNorm (carrierRootMode 1 (2*q) (C₀ k)) 1 phaseFrequencyMeasure ≤ K*h ∧
      carrierRootNorm (2*q) (⇑(C n t k-C₀ k)) ≤ K*ENNReal.ofReal (carrierReachedConfigurationHigh 1 q n (u n t)) := by
    obtain ⟨K,hK,hCoef⟩ := hCoef q
    let F := ∑ j, modeSourceNorm (2*q) 1 (sourceDensity 2 (a j))
    have hF : F < ∞ := ENNReal.sum_lt_top.mpr (fun j _ => haH j _)
    let R := 1 + F/h
    have hR : R < ∞ := ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.div_lt_top hF.ne hh₀⟩
    have hRh : F ≤ R*h := by
      calc
        F = (F/h)*h := (ENNReal.div_mul_cancel hh₀ ENNReal.ofReal_ne_top).symm
        _ ≤ _ := mul_le_mul' (le_add_of_nonneg_left bot_le) le_rfl
    refine ⟨K*R,ENNReal.mul_lt_top hK hR,?_⟩
    intro n t hReal hZ hP hM k
    have hNorm (b : ReducedComponent → HarmonicLp 1) (hb : ‖b‖ < δ) (j : ReducedComponent) :
        modeSourceNorm 0 1 (sourceDensity 2 (b j)) ≤ h :=
      (affineModeSourceNorm_zero_le (b j)).trans
        ((ofReal_norm (b j)).ge.trans (ENNReal.ofReal_le_ofReal ((norm_le_pi_norm b j).trans hb.le)))
    have hc₀ (j) : affineFrozenNorm 1 q (sourceDensity 2 (a j)) ≤ R*h :=
      ((eLpNorm_cylinderRescaledMode_one_le_modeSourceNorm (by norm_num : |(1 : ℝ)| ≤ 1) q
        (sourceDensity_measurable 2 (a j))).trans
        (Finset.single_le_sum (f := fun j => modeSourceNorm (2*q) 1 (sourceDensity 2 (a j)))
          (fun _ _ => bot_le) (Finset.mem_univ j))).trans hRh
    have hChart (b : Bool) : let w := if b then Z n t else a
        P.Fits 2 w ∧ M.Fits 2 w ∧
        ∀ θ x, ∃ v : ReducedComponent → ℝ,
          (∀ j, evalMode 0 (sourceDensity 2 (w j)) θ x = (v j : ℂ)) ∧
          (∀ i, v ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) ∧
          v ∈ eball (0 : ReducedComponent → ℝ) M.radius := by
      cases b
      · exact ⟨haFit.2.1,haFit.2.2,hCharts a haFit.2.1 haFit.2.2 haReal⟩
      · exact ⟨hP,hM,hCharts (Z n t) hP hM
          (modeConjugateSymmetric_configurationSources 2 n a haReal (u n t) hReal)⟩
    obtain ⟨hFrozen,hDev⟩ := hCoef 2 1 a (Z n t) hh le_self_add hR ENNReal.ofReal_lt_top
      (hNorm _ hZ) (hNorm _ haFit.1) hc₀
      (carrierRescaledNorm_reached_source_sub_entrance 1 q 2 n a (u n t)) hChart k
    exact ⟨hFrozen.trans_eq (by rw [mul_assoc]),hDev.trans_eq (by rw [mul_assoc])⟩
  obtain ⟨HF,hHF,hU⟩ := Cmp.state_high
  obtain ⟨VF,hVF,hV⟩ := Cmp.derivative_high
  obtain ⟨L₀,hL₀,hLow⟩ := affineSpacetime_low_prices HF VF hHF hVF
  obtain ⟨K₃,hK₃,hC₃⟩ := hCoeffs 3
  obtain ⟨Kr,hKr,hCr⟩ := hCoeffs r
  obtain ⟨Kx,hKx,hCx⟩ := hCoeffs (2*r+6)
  obtain ⟨Kp,hKp,hHolder⟩ := exists_carrierRootMode_one_le_cylinderWeighted
  let S₁ := K₃*h + Kp*(K₃*HF)
  let LL := (2 : ℝ≥0∞) + (L₀ + (S₁ + (Kr*h + Kr)))
  have hS₁ : S₁ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hK₃ ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top hKp (ENNReal.mul_lt_top hK₃ hHF)⟩
  have hLL : LL < ∞ := ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.add_lt_top.mpr
    ⟨hL₀,ENNReal.add_lt_top.mpr ⟨hS₁,ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hKr ENNReal.ofReal_lt_top,hKr⟩⟩⟩⟩
  let L := LL.toReal
  have hLLreal : ENNReal.ofReal L = LL := ENNReal.ofReal_toReal hLL.ne
  have hL : 2 ≤ L := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [hLLreal,ENNReal.ofReal_ofNat]
    exact le_self_add
  have hl₀ : L₀ ≤ ENNReal.ofReal L := by rw [hLLreal]; exact le_self_add.trans (le_add_of_nonneg_left bot_le)
  have hl₁ : S₁ ≤ ENNReal.ofReal L := by
    rw [hLLreal]
    exact le_self_add.trans ((le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_left bot_le))
  have hlKr : Kr*h + Kr ≤ ENNReal.ofReal L := by
    rw [hLLreal]
    exact (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_left bot_le))
  have hLnonneg : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 2).trans hL
  have hcLow (n t) (hu : (u n t).FourierReal) (hZ : ‖Z n t‖ < δ)
      (hp : P.Fits 2 (Z n t)) (hm : M.Fits 2 (Z n t))
      (hU : ∀ b, eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t b (l,ξ)))
        2 phaseFrequencyMeasure ≤ HF) (k) :
      ‖C₀ k‖ₑ + ‖C n t k-C₀ k‖ₑ ≤ ENNReal.ofReal L ∧
      eLpNorm (carrierRootMode 1 1 (⇑(C n t k-C₀ k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L := by
    obtain ⟨h0,hΔ⟩ := hC₃ n t hu hZ hp hm k
    have hH₃ := affineHigh_sup_le n (u n t) hHF (fun j => hU (.inl j))
    have hDΔ : carrierRootNorm 6 (⇑(C n t k-C₀ k)) ≤ K₃*HF :=
      hΔ.trans (mul_le_mul' le_rfl hH₃)
    have hLΔ (d : ℕ) (hd : d ≤ 1) :
        eLpNorm (carrierRootMode 1 d (⇑(C n t k-C₀ k))) 1 phaseFrequencyMeasure ≤ Kp*(K₃*HF) := by
      refine (hHolder d 3 (by omega) _ (Lp.stronglyMeasurable (C n t k-C₀ k)).measurable).trans ?_
      unfold carrierRootNorm at hDΔ
      rw [show 6 = 2*3 from rfl,carrierRootMode_one_even] at hDΔ
      exact mul_le_mul' le_rfl hDΔ
    have hz (p : CylinderL1) : carrierRootMode 1 0 p = ⇑p := by
      funext x
      simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
    have hX₀ : ‖C₀ k‖ₑ ≤ K₃*h := by
      rw [Lp.enorm_def, ← hz]
      exact (eLpNorm_carrierRootMode_mono_order 1 (by decide : 0 ≤ 2*3)
        (Lp.stronglyMeasurable (C₀ k)).measurable 1).trans h0
    have hXΔ : ‖C n t k-C₀ k‖ₑ ≤ Kp*(K₃*HF) := by
      rw [Lp.enorm_def, ← hz]
      exact hLΔ 0 (by decide)
    exact ⟨(add_le_add hX₀ hXΔ).trans hl₁,(hLΔ 1 le_rfl).trans
      ((le_add_of_nonneg_left bot_le : Kp*(K₃*HF) ≤ S₁).trans hl₁)⟩
  let V₀ := ∑ k, eLpNorm (cylinderWeightedMode r (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure
  have hV₀ : V₀ < ∞ := ENNReal.sum_lt_top.mpr (fun k _ => hvH k r)
  have hEntry (n k) :
      carrierRescaledNorm 1 r (fun l ξ => cylinderCut n (v₀ k) (l,ξ)) ≤ ENNReal.ofReal V₀.toReal := by
    refine (carrierRescaledNorm_cut_le 1 r n (v₀ k)).trans ?_
    rw [carrierRescaledNorm_one_eq_weighted,ENNReal.ofReal_toReal hV₀.ne]
    exact Finset.single_le_sum (f := fun j : ReducedRate =>
      eLpNorm (cylinderWeightedMode r (fun l ξ => v₀ j (l,ξ))) 2 phaseFrequencyMeasure)
      (fun _ _ => bot_le) (Finset.mem_univ k)
  have hVMem (k : ReducedRate) :
      MemLp (cylinderWeightedMode 2 (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure :=
    hvH k 2
  obtain ⟨F,hF,hTail⟩ := exists_carrierFixedScale_entrance_gradient_defect_price Q a v₀ hGrad hVMem
  let D := |auxFourierNormalization| * L
  let Lₜ := J * (D+F)
  have hLₜ : 0 ≤ Lₜ := mul_nonneg hJ (add_nonneg (mul_nonneg (abs_nonneg _) hLnonneg) hF)
  have hMoment (j) : modeSourceNorm 1 1 (sourceDensity 2 (a j)) < ∞ := haH j 1
  let hAll := hRows.and (hU.and hV)
  obtain ⟨H,hH,hRate⟩ := carrierAffineFixedScale_signed_rate_price P M 2 (by decide)
    r hr Q hQ L Lₜ V₀.toReal hL hLₜ ENNReal.toReal_nonneg a u U.state ρ hρ
    haReal Cmp.state_limit
    (hAll.mono fun n hn => by
      refine ⟨fun j => congrFun hn.1.1 (.inl j),fun k => ?_,?_⟩
      · rw [hn.1.1,Sum.elim_inr,cylinderCut_idem]
        exact hEntry n k
      · intro t ht
        obtain ⟨hRt,_,hZ,hP,hM⟩ := hn.1.2 t ht
        have hLow' (k : ReducedRate) := hLow _ _ (hn.2.1 t ht (.inr k)) (hn.2.2 t ht (.inr k))
        have hC' (k) := hcLow n t hRt.real hZ hP hM (hn.2.1 t ht) k
        refine ⟨hRt.flow,hRt.real,hP,hM,
          fun θ x k => reducedTaylor_readout_mem_eball_of_fits P 2 (Z n t) hP Q θ x k,
          reachedConfigurationReadout_mem_mass_eball M 2 n a (u n t) hM Q,
          hMassSplit n t hZ,hRt.timeRows,
          reachedConfigurationReadout_reducedInverse_symm 2 n a (u n t) haSym hRt.symmetric Q,
          hRt.support,fun k => (hLow' k).1.trans hl₀,fun k => (hC' k).1,fun k => (hC' k).2,
          ?_,?_,?_,fun k => (hLow' k).2.1.trans hl₀,fun k => (hLow' k).2.2.trans hl₀⟩
        · intro k
          exact (hCr n t hRt.real hZ hP hM k).1.trans (le_self_add.trans hlKr)
        · intro k
          rw [ENNReal.ofReal_mul hLnonneg]
          exact (hCr n t hRt.real hZ hP hM k).2.trans (mul_le_mul'
            ((le_add_of_nonneg_left bot_le : Kr ≤ Kr*h+Kr).trans hlKr) le_rfl)
        · intro k
          have he := (hCx n t hRt.real hZ hP hM k).2
          unfold carrierRootNorm at he
          rw [carrierRootMode_one_even] at he
          exact he.trans_lt (ENNReal.mul_lt_top hKx ENNReal.ofReal_lt_top))
    (hAll.mono fun n hn => by
      intro t ht
      have ht' := Ioo_subset_Icc_self ht
      obtain ⟨hRt,hGt,hZ,_,_⟩ := hn.1.2 t ht'
      have hNear θ x : ‖z n t θ x‖ < δp := by
        refine (affineReadout_norm_le 2 (Z n t) Q θ x).trans_lt ?_
        have hN : 0 ≤ ‖auxFourierNormalization‖ := norm_nonneg _
        calc
          _ ≤ (‖auxFourierNormalization‖+1)*‖Z n t‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖auxFourierNormalization‖+1)*(δp/(‖auxFourierNormalization‖+1)) :=
            mul_lt_mul_of_pos_left (hZ.trans_le hδp') (by positivity)
          _ = δp := by field_simp
      have hChart : ∀ᶠ τ in 𝓝 t, (u n τ).FourierReal ∧ P.Fits 2 (Z n τ) ∧ M.Fits 2 (Z n τ) ∧
          (∀ θ x k, z n τ θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
          (∀ θ x, z n τ θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        obtain ⟨hR,_,_,hP,hM⟩ := hn.1.2 τ (Ioo_subset_Icc_self hτ)
        exact ⟨hR.real,hP,hM,
          fun θ x k => reducedTaylor_readout_mem_eball_of_fits P 2 (Z n τ) hP Q θ x k,
          reachedConfigurationReadout_mem_mass_eball M 2 n a (u n τ) hM Q⟩
      have hRateOne (k : ReducedRate) : eLpNorm (u n t (.inr k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L := by
        have he : carrierRootMode 1 0 (u n t (.inr k)) = ⇑(u n t (.inr k)) := by
          funext p
          simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
        rw [← he]
        exact (eLpNorm_carrierRootMode_mono_order 1 (by decide : 0 ≤ 1)
          (Lp.stronglyMeasurable (u n t (.inr k))).measurable 1).trans
          ((hLow _ _ (hn.2.1 t ht' (.inr k)) (hn.2.2 t ht' (.inr k))).1.trans hl₀)
      obtain ⟨hTime,hSpace⟩ := hPhys P M 2 n Q a (u n) t (fun i j => v₀ (i.succ,j)) D
        (fun _ => D) (fun _ => F) hNear haReal hMoment
        (fun j => hasDerivAt_pi.mp hRt.flow (.inl j)) (fun i j => hGt j i) hChart
        (fun j θ x => norm_cylinderCutReadout_re_le_of_one Q θ x n (u n t (.inr (0,j))) hLnonneg (hRateOne (0,j)))
        (fun i j θ x => norm_cylinderCutReadout_re_le_of_one Q θ x n (u n t (.inr (i.succ,j))) hLnonneg
          (hRateOne (i.succ,j))) (hTail n)
      refine ⟨?_,fun i k θ x => hSpace i (some (.inl (i,k))) θ x⟩
      intro k θ x
      obtain ⟨d,hd,hBound⟩ := hTime k θ x
      exact ⟨d,hd,hBound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF) hJ)⟩)
  refine ⟨H,hH,fun t ht k => ?_⟩
  rw [← carrierRootMode_one_even]
  have hc := eLpNorm_carrierRootMode_mono_order 1 (Nat.mul_le_mul_left 2 (le_max_right 1 m))
    (Lp.stronglyMeasurable (U.state t (.inr k))).measurable 2
  rw [carrierRootMode_one_even r] at hc
  exact hc.trans (hRate t ht k)

end QG.Scalar.Geometry.AuxiliaryPrice
