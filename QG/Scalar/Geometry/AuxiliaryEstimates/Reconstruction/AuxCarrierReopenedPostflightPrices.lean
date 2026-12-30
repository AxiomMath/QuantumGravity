import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedContinuation
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedBootstrapPhysicalPricesFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutReadoutPrices

/-! The reopened signed cutoff keeps its sharp rate and quadratic physical configuration prices. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_change_carrier from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6500
set_option maxHeartbeats 6000000

/-- On the same signed cutoff as the reopened continuation, the mean
of the actual configuration and its oscillatory remainder give a
quadratic physical price with any loss strictly above the entrance loss. -/
theorem eventually_exists_reopenedCutoff_reached_orderTen_with_physical_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    {T B B₀ G₀ W₀ A₀ I β η : ℝ} (hT : 0 < T)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hG₀ : 0 ≤ G₀) (hW₀ : 0 ≤ W₀) (hA₀ : 0 ≤ A₀)
    (hI : 0 ≤ I) (hβ : 0 ≤ β) (hβ₁ : β < 1/4000) (hη : β < η) :
    ∃ G CM CZ : ℝ, 0 ≤ G ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) →
    (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) →
    P.Fits s a →
    (∀ j, modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal ((B*S^β)*μ^2)) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal ((B*S^β)*μ^2)) →
    (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal ((I*S^β)*μ)) →
    (∀ k (p : Space3 × ℝ),
      |(cylinderCutReadout n 0 p.2 p.1 (v₀ k)).re| ≤ G₀*μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (v₀ k))).re| ≤ G₀*Q*μ) →
    (∀ k (p : Space3 × ℝ) i,
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (v₀ k))).re| ≤ (W₀*S^β)*μ) →
    (∀ j t, |t| < T → ∀ x : Space3,
      |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (cylinderCut n (v₀ (0,j)))) t x| ≤ A₀*(S^β*μ^2) ∧
      ∀ i : Axis, |carrierCutRealMeanGradient n
        (fun y => cylinderCutWaveSine Q n y (cylinderCut n (v₀ (0,j)))) (t,x) (axis i)| ≤ A₀*(S^β*μ^2)) →
    (∀ t ∈ Ioo (-T) T, ∀ j, ‖cylinderCutRescaledWeight ε 5 n
      (cylinderCutWaveCos Q n t (cylinderCut n (z₀ j)) - cylinderCut n (z₀ j) +
        cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))))‖ₑ ≤
        ENNReal.ofReal ((B*S^β)*μ^2)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) →
    ∃ u : ℝ → CylinderReducedState,
      u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u t)
        let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M s Z)
          (fun k => u t (.inr k)))
        let H := (B*S^β)*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
        HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits s Z ∧ M.Fits s Z ∧
        ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
        (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 1/2 ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 ∧
        (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u t (.inr k))).re‖ ≤ G*μ ∧
          ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u t (.inr k)))).re‖ ≤ G*Q*μ) ∧
        carrierReachedMeanRate n (u t) ≤ CM * (S^η * μ^2) ∧
        ∀ q θ x, ‖reachedConfigurationReadout s n q θ x a (u t)‖ ≤ CZ * (S^η * μ^2) := by
  let b := (min η (1/4000 : ℝ) - β) / 2
  let κ := β + b
  have hb : 0 < b := half_pos (sub_pos.mpr (lt_min hη hβ₁))
  have hκmin : κ ≤ min η (1/4000 : ℝ) := by
    dsimp [κ,b]
    linarith [lt_min hη hβ₁]
  have hκ₀ : 0 ≤ κ := add_nonneg hβ hb.le
  have hκη : κ ≤ η := hκmin.trans (min_le_left _ _)
  have hκhalf : κ < 1/2 := (hκmin.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨_,_,hCutoff⟩ := eventually_exists_reopenedCutoff_reached_orderTen P M hs hs'
    hT hB hB₀ hG₀ hW₀ hA₀ hI hβ hβ₁
  obtain ⟨G,CM,hG,hCM,hLow⟩ := exists_eventually_carrierReached_bootstrap_low_prices_of_reopened_split
    P M hs hs' hT.le hG₀ hB hB₀ hW₀ hA₀ hb hβ (hβ₁.le.trans (by norm_num))
  obtain ⟨Kg,hKg,hGradient⟩ := exists_eventually_carrierReached_forcingGradient_le
  let Dg := max 1 (2*Kg)
  let N := ‖(auxFourierNormalization : ℂ)‖
  let O := (G + CM + (2+6*Real.pi))*(2*Real.pi)
  let CZ := N*B + CM*T + O
  have hO : 0 ≤ O := by dsimp only [O]; positivity
  have hCZ : 0 ≤ CZ := by dsimp only [CZ,N]; positivity
  refine ⟨G,CM,CZ,hG,hCM,hCZ,?_⟩
  filter_upwards [hCutoff,hLow,eventually_carrierReached_forcing_scale (D := Dg) (G := 0) (C := 0) le_rfl,
    eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    (tendsto_weakScale_power hκhalf).eventually_lt_const zero_lt_one] with
    S hCutoff hLow hScale hS hμone hκμ
  intro Q hSQ hQmax ε μ cap
  have hSpos := zero_lt_one.trans hS
  have hQ := hS.le.trans hSQ
  have hQpos := zero_lt_one.trans_le hQ
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hSpos _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hε : 0 < ε := Real.rpow_pos_of_pos hSpos _
  have hεone : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hCap : 1 ≤ cap := Real.one_le_rpow hS.le (by norm_num)
  have hCap₀ : 0 ≤ cap := zero_le_one.trans hCap
  have hInv : 1 ≤ (ε^10)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hε.le hεone)
  have hCapInv : 1 ≤ (ε^10)⁻¹ * cap :=
    hInv.trans (le_mul_of_one_le_right (by positivity) hCap)
  have hScale := (hScale Q hSQ hQmax).1
  have hQμ : 1 ≤ Q*μ :=
    (hCapInv.trans (le_mul_of_one_le_left (by positivity) (le_max_left 1 (2*Kg)))).trans
      (by simpa only [mul_assoc] using hScale)
  have hGradBounds : Kg*(ε^10)⁻¹*max cap (2*cap) ≤ Q*μ := by
    rw [max_eq_right (show cap ≤ 2*cap by linarith)]
    calc
      _ = (2*Kg)*((ε^10)⁻¹*cap) := by ring
      _ ≤ Dg*((ε^10)⁻¹*cap) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = Dg*(ε^10)⁻¹*cap := by ring
      _ ≤ _ := hScale
  have hGrad := hGradient s hs hε hεone Q hQ (H := cap) (E := 2*cap) (L := Q*μ)
    hCap₀ (by positivity) hμ hμone.le hB₀ hGradBounds le_rfl
  filter_upwards [hCutoff Q hSQ hQmax,hLow Q hSQ hQmax,hGrad] with n hCutoff hLow hGrad
  intro a z₀ v₀ haR haS hvR hvS hPa hPriceA hHighA hHighV hRaw₀ hSpatial₀ hHomLow hHomHigh
    hMatch hEntry hGrad₀
  obtain ⟨u,hu₀,hAt⟩ := hCutoff a z₀ v₀ haR haS hvR hvS hPa hPriceA hHighA hHighV
    hRaw₀ hSpatial₀ hHomLow hHomHigh hMatch hEntry hGrad₀
  have hEntr : 0 ≤ (B*S^β)*μ^2 := by positivity
  have hHigh (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      carrierReachedConfigurationHigh ε 5 n (u t) ≤ cap*μ^2 ∧
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (configurationSources s n a (u t) j)) ≤
        ENNReal.ofReal (cap*μ^2)) ∧
      (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u t (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal ((2*cap)*μ)) := by
    obtain ⟨_,_,_,_,_,_,hRows,hCut,_,hE,hH,_⟩ := hAt t ht
    have hMul : (B*S^β)*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t) ≤ cap*μ^2 :=
      hH.trans (half_le_self (mul_nonneg hCap₀ (sq_nonneg _)))
    refine ⟨(le_add_of_nonneg_left hEntr).trans hMul,fun j => ?_,fun k => ?_⟩
    · exact (carrierReachedConfigurationHigh_bounds_source ε 5 s n a (u t)
        (fun j => hCut (.inl j)) hEntr hHighA j).trans (ENNReal.ofReal_le_ofReal hMul)
    · have h := enorm_carrierSymmetricEnergySq_controls_rate ε 5 n
        (cylinderUndividedTimeTail P M s (configurationSources s n a (u t)))
        (fun k => u t (.inr k)) hRows k
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ 2*(cap*μ/2) := mul_le_mul_of_nonneg_left hE (by norm_num)
        _ ≤ (2*cap)*μ := by nlinarith only [mul_nonneg hCap₀ hμ.le]
  have hLow := hLow le_rfl a u v₀ haR hPa hPriceA hRaw₀ hSpatial₀ hHomLow hMatch hEntry hu₀
    (fun t ht => by
      obtain ⟨hFlow,hReal,_,_,_,_,_,hCut,hComp,_,_,_⟩ := hAt t ht
      exact ⟨hFlow,hReal,hCut,fun i j => hComp j i,(hHigh t ht).1,(hHigh t ht).2.2⟩)
  have hEntrance (j : ReducedComponent) (x : Space3) :
      |(carrierMeanReadout (sourceDensity s (a j)) x).re| ≤ (N*B)*(S^κ*μ^2) := by
    have hL := ((modeSourceNorm_order_mono (by decide : 0 ≤ 8) 1 _).trans (hPriceA j)).trans
      (ENNReal.ofReal_le_ofReal (show (B*S^β)*μ^2 ≤ B*(S^κ*μ^2) by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS.le
            (le_add_of_nonneg_right hb.le)) (sq_nonneg μ)) hB))
    have h := (carrierMeanReadout_enorm_le x
      (sourceDensity_measurable s (a j) 0).aestronglyMeasurable).trans (mul_le_mul' le_rfl hL)
    refine (Complex.abs_re_le_norm _).trans ?_
    have hNat := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top) h
    simpa only [ENNReal.toReal_mul,toReal_enorm,ENNReal.toReal_ofReal
      (show 0 ≤ B*(S^κ*μ^2) by positivity), N,mul_assoc] using hNat
  have hSize : S^κ*μ^2 ≤ S^η*μ^2 :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS.le hκη) (sq_nonneg _)
  have hSquare : μ^2 ≤ S^κ*μ^2 := le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hS.le hκ₀)
  have hμsq : μ^2 ≤ μ := by
    have h := mul_le_mul_of_nonneg_right hμone.le hμ.le
    simpa only [pow_two,one_mul] using h
  have hCMμ : CM*(S^κ*μ^2) ≤ CM*μ := by
    rw [show S^κ*μ^2 = (S^κ*μ)*μ by ring]
    have h := mul_le_mul_of_nonneg_right hκμ.le hμ.le
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h) hCM
  have hμQ : μ/Q ≤ μ^2 := (div_le_iff₀ hQpos).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hQμ hμ.le])
  refine ⟨u,hu₀,fun t ht => ?_⟩
  obtain ⟨hFlow,hReal,hSym,hP,hM,hMass,hRows,hCut,hComp,hE,hH,_⟩ := hAt t ht
  refine ⟨hFlow,hReal,hSym,hP,hM,hMass,hRows,hCut,hComp,hE,hH,(hLow t ht).1,
    (hLow t ht).2.trans (mul_le_mul_of_nonneg_left hSize hCM),?_⟩
  intro q θ x
  apply ((pi_norm_le_iff_of_nonneg (show 0 ≤ CZ*(S^κ*μ^2) by positivity)).mpr ?_).trans
      (mul_le_mul_of_nonneg_left hSize hCZ)
  intro j
  let φ := θ + q*x 2
  have hRead : reachedConfigurationReadout s n q θ x a (u t) j =
      reachedConfigurationReadout s n 0 φ x a (u t) j := by
    unfold reachedConfigurationReadout
    exact congrArg Complex.re (by simpa only [φ,zero_mul,sub_zero] using
      (evalMode_change_carrier 0 q θ x (sourceDensity s (configurationSources s n a (u t) j))).symm)
  let m := carrierPhaseMean (2 * Real.pi) (fun ψ => reachedConfigurationReadout s n 0 ψ x a (u t) j)
  have hDate : |t| ≤ T := (abs_lt.mpr ht).le
  have hMean : |m| ≤ (N*B+CM*T)*(S^κ*μ^2) :=
    (abs_carrierPhaseMean_reachedConfigurationReadout_le s n 0 a u
      (fun j => congrFun hu₀ (.inl j))
      (fun τ hτ j => hasDerivAt_pi.mp (hAt τ hτ).1 (.inl j))
      hEntrance (fun τ hτ => (hLow τ hτ).2) ht j x).trans (calc
        _ ≤ (N*B)*(S^κ*μ^2) + (CM*(S^κ*μ^2))*T :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hDate (by positivity))
        _ = _ := by ring)
  obtain ⟨hTail,hOrd⟩ := hGrad a (u t) (fun i j => v₀ (i.succ,j)) hMatch hEntry
    (fun i j => hComp j i) (hHigh t ht).2.1 (hHigh t ht).2.2
  have hOsc := abs_reachedConfigurationReadout_sub_phaseMean_le s n (by omega : 0 < s)
    hQpos (mul_nonneg hG hμ.le)
    (show 0 ≤ (CM*(S^κ*μ^2)+(1+6*Real.pi)*μ^2)+μ^2 by positivity)
    a (u t) j (v₀ ((2 : Axis).succ,j)) x (hComp j 2)
    (fun ψ => ((hLow t ht).1 ((2 : Axis).succ,j) ψ x).1)
    (fun ψ => (hOrd j 2 ψ x).trans (add_le_add (hLow t ht).2 le_rfl))
    (fun ψ => hTail 2 j ψ x) φ
  have hOscNumerator : G*μ + (CM*(S^κ*μ^2)+(1+6*Real.pi)*μ^2)+μ^2 ≤
      (G+CM+(2+6*Real.pi))*μ := by
    linarith only [hCMμ,hμsq,
      mul_le_mul_of_nonneg_left hμsq (by positivity : 0 ≤ 1+6*Real.pi)]
  have hOscBound : _ ≤ O*μ^2 := hOsc.trans (calc
    _ ≤ ((G+CM+(2+6*Real.pi))*μ)/Q*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hOscNumerator hQpos.le) (by positivity)
    _ = O*(μ/Q) := by dsimp only [O]; ring
    _ ≤ O*μ^2 := mul_le_mul_of_nonneg_left hμQ hO)
  rw [hRead,Real.norm_eq_abs]
  calc
    _ = |(reachedConfigurationReadout s n 0 φ x a (u t) j - m) + m| := by rw [sub_add_cancel]
    _ ≤ O*μ^2 + (N*B+CM*T)*(S^κ*μ^2) := (abs_add_le _ _).trans (add_le_add hOscBound hMean)
    _ ≤ CZ*(S^κ*μ^2) := by
      dsimp only [CZ]
      rw [add_mul]
      linarith only [mul_le_mul_of_nonneg_left hSquare hO]

end QG.Scalar.Geometry.AuxiliaryPrice
