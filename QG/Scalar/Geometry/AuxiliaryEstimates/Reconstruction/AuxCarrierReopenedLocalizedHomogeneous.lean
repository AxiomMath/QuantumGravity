import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanTransfer
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanPackedEntrance

/-! The two homogeneous prices on the same localized order-ten entrance. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_of_carrier_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMean
open private enorm_cylinderCutRescaledWeight_cos_sub_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget

set_option maxRecDepth 5600
set_option maxHeartbeats 7000000

private theorem zero_harmonic_L1_le_weighted_L2 :
    ∃ K < (∞ : ℝ≥0∞), ∀ {g : ModeDensity}, (∀ l, Measurable (g l)) →
      eLpNorm (g 0) 1 volume ≤ K * eLpNorm (weightedMode 9 g 0) 2 volume := by
  obtain ⟨K,hK,hL⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K,hK,?_⟩
  intro g hg
  let f := carrierMeanMode g
  have hf := carrierMeanMode_measurable hg
  have h₀ : eLpNorm (g 0) 1 volume ≤ modeSourceNorm 0 1 f := by
    have he : weightedMode 0 f 0 = g 0 := by
      funext x
      simp [weightedMode,auxModeWeight,f,carrierMeanMode]
    rw [← he]
    exact ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 f l) 1 volume) 0
  refine h₀.trans ((le_max_left _ _).trans ((hL 0 hf).trans ?_))
  apply mul_le_mul_right
  let F := cylinderWeightedMode 2 f
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro l
    change Measurable (fun x : Space3 => (((1+(l:ℝ)^2+‖x‖^2)^2 : ℝ) : ℂ)*f l x)
    exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).mul (hf l)
  have hZero : ∀ p, p.1 ≠ 0 → F p = 0 := by
    intro p hp
    simp [F,cylinderWeightedMode,f,carrierMeanMode,hp]
  change eLpNorm F 2 phaseFrequencyMeasure ≤ _
  rw [eLpNorm_of_carrier_zero hF hZero]
  apply eLpNorm_mono ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  intro x
  let b := ScalarModel.bracket x
  have hb : 1 ≤ b := QG.Geometry.one_le_bracket x
  have he : F (0,x) = ((b^4 : ℝ) : ℂ) * g 0 x := by
    have hb₂ : b^2 = 1 + ‖x‖^2 :=
      Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖^2)
    have hb₄ : b^4 = (1 + ‖x‖^2)^2 := by
      calc
        _ = (b^2)^2 := by ring
        _ = _ := by rw [hb₂]
    simp [F,cylinderWeightedMode,f,carrierMeanMode,hb₄]
  change ‖F (0,x)‖ ≤ ‖weightedMode 9 g 0 x‖
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_weightedMode]
  have hbr : auxModeWeight 9 0 x = b^9 := by simp [b,auxModeWeight,ScalarModel.bracket]
  rw [hbr]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide)) (norm_nonneg _)

/-- The same localized time velocity supplies the divided quadratic
configuration price and both signed homogeneous mean readouts.
The localized initial position only enters the configuration price. -/
theorem exists_reopenedLocalized_homogeneous_budgets {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K₀ K₁ K₂ : ℝ≥0∞, K₀ < ∞ ∧ K₁ < ∞ ∧ K₂ < ∞ ∧
      ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
      ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
        {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W),
      W < ∞ → ∀ j : ReducedComponent, 0 < Q → ∀ {L : ℝ}, 0 ≤ L →
      (∀ (x : Space3) (i : Axis) (d : ℕ), d ≤ 10 →
        ‖iteratedDeriv d (fun s : ℝ => (carrierPhaseMean (2 * Real.pi)
          (fun θ => d4 (carrierField (E.extension θ) j) 0 (τ, x + s • axis i)) : ℂ)) 0‖ ≤ L) →
      ∀ (z u : CylinderL2),
        (⇑u =ᵐ[phaseFrequencyMeasure] fun p =>
          localCarrierMode (carrierBumpFourier β) (E.rate (0,j)) p.1 p.2) →
        ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ (n : ℕ) (s : ℝ) (x : Space3),
        let A := K₀ * ENNReal.ofReal L + ENNReal.ofReal (2 / Q) * (K₁ * W)
        let R := ‖(auxFourierNormalization : ℂ)‖ * (K₂ * ENNReal.ofReal L).toReal
        ‖cylinderCutRescaledWeight ε 5 n
          (cylinderCutWaveCos Q n s (cylinderCut n z) - cylinderCut n z +
            cylinderCutWaveSine Q n s (cylinderCut n u))‖ₑ ≤
          2 * eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => z (l,ξ))) 2 phaseFrequencyMeasure +
            ENNReal.ofReal (1 + |s|) * A ∧
        |carrierRealMean n (fun h => cylinderCutWaveCos Q n h (cylinderCut n u)) s x| ≤ R ∧
        ∀ i : Axis,
          |carrierCutRealMeanGradient n (fun h => cylinderCutWaveSine Q n h (cylinderCut n u)) (s,x) (axis i)| ≤ R := by
  obtain ⟨K₀,K₁,hK₀,hK₁,hDiv⟩ := exists_reopenedLocalized_orderTen_rate_le_from_physical_mean hIn hOut
  obtain ⟨J,hJ,hMean⟩ := exists_reopenedLocalized_weighted_mean_le_from_physical_derivatives hIn hOut
  obtain ⟨K,hK,hL1⟩ := zero_harmonic_L1_le_weighted_L2
  refine ⟨K₀,K₁,K*J,hK₀,hK₁,ENNReal.mul_lt_top hK hJ,?_⟩
  intro o β hβIn hβOut c Q t τ v Z a B W E hW j hQ L hL hDeriv z u hu ε hε n s x A R
  let G := localCarrierMode (carrierBumpFourier β) (E.rate (0,j))
  obtain ⟨g,hg,_,hG⟩ := hDiv o β hβIn hβOut E hW j hQ hL hDeriv
  have hgu : g = u := Lp.ext (hg.trans hu.symm)
  have hSin := ((hG ε hε n).2 s)
  rw [hgu] at hSin
  refine ⟨?_,?_⟩
  · rw [map_add]
    exact (enorm_add_le _ _).trans (add_le_add (enorm_cylinderCutRescaledWeight_cos_sub_le ε 5 n Q s z) hSin)
  · have hF := E.rate_measurable (0,j)
    have hFNorm (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) : modeSourceNorm 10 p (E.rate (0,j)) < ∞ :=
      (modeSourceNorm_order_mono (by decide : 10 ≤ 20) p _).trans_lt
        ((E.rate_bound (0,j) p hp).trans_lt hW)
    have hMeanPrice : eLpNorm (weightedMode 9 G 0) 2 volume ≤ J * ENNReal.ofReal L :=
      hMean o β hβIn hβOut hF (hFNorm 1 (Or.inl rfl)) (hFNorm 2 (Or.inr rfl)) hL
        (fun x i d hd => by simpa only [E.timeMean_readout hW j] using hDeriv x i d hd)
    let D := K*J*ENNReal.ofReal L
    have hD : D < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hJ) ENNReal.ofReal_lt_top
    have hX : eLpNorm (fun ξ => (u - 0) (0,ξ)) 1 volume ≤ D := by
      rw [sub_zero, eLpNorm_congr_ae (cylinder_ae_section hu 0)]
      exact (hL1 (localCarrierMode_measurable (carrierBumpFourier β).continuous.measurable hF)).trans
        ((mul_le_mul_right hMeanPrice _).trans_eq (by dsimp only [D]; rw [mul_assoc]))
    have hEval := carrierMean_homogeneous_velocity_difference_le Q n s x u 0 hD hX
    have hCos : ∀ h, cylinderCutWaveCos Q n h (cylinderCut n u) = cylinderCutWaveCos Q n h u :=
      fun h => cylinderCutWaveCos_cut_entrance Q n h u
    have hSinEq : ∀ h, cylinderCutWaveSine Q n h (cylinderCut n u) = cylinderCutWaveSine Q n h u :=
      fun h => cylinderCutWaveSine_cut_entrance Q n h u
    rw [funext hCos,funext hSinEq]
    obtain ⟨hCos,hSpace⟩ := hEval
    have hMeanZero : carrierRealMean n (fun _ => 0) s x = 0 := by
      simp [carrierRealMean]
    have hGradZero (i : Axis) : carrierCutRealMeanGradient n (fun _ => 0) (s,x) (axis i) = 0 := by
      simp [carrierCutRealMeanGradient,carrierRealMean]
    exact ⟨by simpa only [map_zero,hMeanZero,sub_zero,D,R] using hCos,
      fun i => by simpa only [map_zero,hGradZero,sub_zero,D,R] using hSpace i⟩

end QG.Scalar.Geometry.AuxiliaryPrice
