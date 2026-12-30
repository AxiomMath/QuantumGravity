import QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInverseEighth
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeExterior
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCubic
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

/-! A paid closed activation collar for the selected fraction symbol. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson
open QG.Canonical.BH (native FittedPath)
open QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativeCoefficientPlacedCover
open QG.Scalar.Integration (ScheduleInputs)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private launchProbeCost launchProbePower
  from QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_max
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 1200000

/-- The actual mesh error, fitted mismatch, exterior tail and occupation
cap produce a single subpower-priced collar about all translated labels
of the two original paths. The coefficient charts use the inverse-eighth
width and the installed bandwidth as placement radius. The lower radius
may be increased to meet the tube-admission constraints. -/
theorem regularFraction_scheduled_activation_collar_of_prices {J : ℝ}
    {pair : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s pair)
    (S : ∀ j, Stage s j)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
      (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)))
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hMatch : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹)
    (hNorm : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath pair i t)) + 1)
    (hEdge : subpower atTop r (fun j => (S j).edge⁻¹) 0)
    (hProbe : subpower atTop r (fun j => launchProbeCost (S j)) 0)
    (hTail : ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y ∉ closedBall (0 : Space3) (s.band j),
      let z := native R j (regularHeatScheduledPath (referencePath pair) P.z f i R t)
      probePower (S j).probe ((S j).project (DS.translate y z)) ≤ (S j).edge / 2)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0) :
    ∃ R₀ > (0 : ℝ), ∃ σ : ℕ → ℝ, (∀ j, 0 < σ j) ∧
      subpower atTop r (fun j => (σ j)⁻¹) 0 ∧
      ∀ᶠ j in atTop, ∀ R₁ ≥ R₀,
        let U := cthickening (σ j) (closure (regularHeatScheduledTubeRaw P (S j) R₁))
        let V := closure (projectCoefficients (S j) '' {w ∈ U |
          (S j).edge < probePower (S j).probe (amplitude (S j) (projectCoefficients (S j) w))})
        IsCompact U ∧ cthickening (4 * σ j) V ⊆
          (⋃ γ : regularHeatScheduledTubeActivationIndex s R₁ j,
            placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ)
              (s.band j) (1 / s.band j ^ (8 : ℕ))) ∧
          s.band j ^ (8 : ℕ) * (6 * σ j) * ((S j).modes.d : ℝ) ≤ 1 ∧
          ∀ p ∈ cthickening (4 * σ j) V,
            ∃ (γ : regularHeatScheduledTubeActivationIndex s R₁ j) (f : Bool)
              (x : Space3), x ∈ closedBall (0 : Space3) (s.band j) ∧
              let z := native γ.val.1 j (regularHeatScheduledPath (referencePath pair) P.z f
                γ.val.2.1 γ.val.1 γ.val.2.2)
              dist p (projectCoefficients (S j) (label (S j).modes (DS.translate x z))) < 6 * σ j := by
  obtain ⟨Rcap, hRcap, K, hK, hCap⟩ := regularHeatScheduledTube_paid_caps P S
    (hCost.mono fun _ h => referenceActivationCost_mono h (min_le_left _ _)) hNorm
  obtain ⟨Rmesh, hMesh⟩ := eventually_atTop.mp
    (regularHeatScheduledTube_projection_eighth pair S
      (hCost.mono fun _ h => referenceActivationCost_mono h (min_le_right _ _)) hProj)
  obtain ⟨Rmatch, hMismatch⟩ := eventually_atTop.mp
    (regularHeatScheduledTube_mismatch_eighth P hMatch)
  obtain ⟨Rtail, hTail⟩ := eventually_atTop.mp hTail
  let R₀ := max Rcap (max Rmesh (max Rmatch Rtail))
  let Q j := max 1 (Real.sqrt (K j))
  have hQ₁ j : 1 ≤ Q j := le_max_left _ _
  have hQSlow : subpower atTop r Q 0 := by
    intro η hη
    filter_upwards [hK η hη] with j hj
    have hBase : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hPow := Real.one_le_rpow hBase hη.le
    have hUpper : K j ≤ r j ^ η := by
      simp only [zero_add] at hj
      have h := (le_abs_self (K j + 1)).trans hj
      linarith only [h]
    rw [zero_add, abs_of_nonneg (zero_le_one.trans (hQ₁ j))]
    exact max_le hPow (Real.sqrt_le_iff.mpr ⟨by positivity,
      hUpper.trans (le_self_pow₀ hPow (by decide : 2 ≠ 0))⟩)
  have hC j : 0 ≤ launchProbeCost (S j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let ρ j := 1 / s.band j ^ (8 : ℕ)
  let a j := ρ j / (16 * ((S j).modes.d + 1 : ℝ))
  let b j := (S j).edge / (4 * (2 * Q j + 1) * (launchProbeCost (S j) + 1))
  let σ j := min (a j) (b j)
  have hBand j : 1 ≤ s.band j := by
    have hBase : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hBase]
  have hρ j : 0 < ρ j := by dsimp [ρ]; have := hBand j; positivity
  have ha j : 0 < a j := div_pos (hρ j) (by positivity)
  have hb j : 0 < b j := by dsimp [b]; have := hQ₁ j; have := hC j; exact div_pos (S j).edgePositive (by positivity)
  have hσ j : 0 < σ j := lt_min (ha j) (hb j)
  have haSlow : subpower atTop r (fun j => (a j)⁻¹) 0 :=
    regularHeatScheduledTube_inverse_eighth_collar_subpower S hRank
  have hbSlow : subpower atTop r (fun j => (b j)⁻¹) 0 := by
    have h := tubeRatio_subpower_mul hEdge (tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 4)
        (tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hQSlow)
          (tubeRatio_subpower_const 1)))
      (tubeRatio_subpower_add hProbe (tubeRatio_subpower_const 1)))
    have hEq : (fun j => (b j)⁻¹) = fun j =>
        (S j).edge⁻¹ * (4 * (2 * Q j + 1) * (launchProbeCost (S j) + 1)) := by
      funext j
      dsimp only [b]
      rw [inv_div, div_eq_inv_mul]
    rwa [hEq]
  have hSlow : subpower atTop r (fun j => (σ j)⁻¹) 0 := by
    apply tubeRatio_subpower_of_paid_le (tubeRatio_subpower_max haSlow hbSlow)
    apply Eventually.of_forall
    intro j
    refine ⟨(inv_pos.mpr (hσ j)).le, ?_⟩
    rcases le_total (a j) (b j) with h | h
    · rw [show σ j = a j from min_eq_left h]
      exact le_max_left _ _
    · rw [show σ j = b j from min_eq_right h]
      exact le_max_right _ _
  refine ⟨R₀, hRcap.trans_le (le_max_left _ _), σ, hσ, hSlow, ?_⟩
  filter_upwards [eventually_ge_atTop s.floor] with j hj
  intro R₁ hR₁
  have hR₁' : 0 < R₁ := hRcap.trans_le ((le_max_left _ _).trans hR₁)
  have hρ₁ : ρ j ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (hBand j))
  have hσ₁ : σ j ≤ 1 :=
    (min_le_left _ _).trans ((div_le_self (hρ j).le (by
      nlinarith only [Nat.cast_nonneg (α := ℝ) (S j).modes.d] : (1 : ℝ) ≤
      16 * ((S j).modes.d + 1 : ℝ))).trans hρ₁)
  have hMargin : ρ j / 2 + (4 * σ j + σ j + σ j) * ((S j).modes.d : ℝ) ≤ ρ j := by
    have hd : (0 : ℝ) ≤ (S j).modes.d := Nat.cast_nonneg _
    have hσa : σ j ≤ a j := min_le_left _ _
    have h := (le_div_iff₀ (by positivity : 0 < 16 * ((S j).modes.d + 1 : ℝ))).mp hσa
    nlinarith only [h, mul_nonneg hd (hσ j).le, (hσ j).le]
  have hGap : (S j).edge / 2 + σ j * (2 * Q j + σ j) * launchProbeCost (S j) ≤ (S j).edge := by
    let C := launchProbeCost (S j)
    have hE : σ j * (4 * (2 * Q j + 1) * (C + 1)) ≤ (S j).edge :=
      (le_div_iff₀ (by have := hQ₁ j; have := hC j; positivity)).mp (min_le_right (a j) (b j))
    have hExpr : σ j * (2 * Q j + σ j) * launchProbeCost (S j) ≤
        σ j * (2 * Q j + 1) * (C + 1) := by
      have hQ₀ : 0 ≤ 2 * Q j + σ j := by have := hQ₁ j; have := hσ j; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hσ₁) (hσ j).le)
        (le_add_of_nonneg_right zero_le_one) (hC j)
        (mul_nonneg (hσ j).le (hQ₀.trans (add_le_add le_rfl hσ₁)))
    have hEScaled : 4 * (σ j * (2 * Q j + 1) * (C + 1)) ≤ (S j).edge := by
      convert hE using 1
      ring
    linarith only [hEScaled, hExpr, (S j).edgePositive]
  let lower (γ : regularHeatScheduledTubeActivationIndex s R₁ j) :
      regularHeatScheduledTubeActivationIndex s Rcap j :=
    ⟨γ.val, (le_max_left _ _).trans (hR₁.trans γ.property.1), γ.property.2⟩
  have hLocal := by
    refine regularFraction_activation_collar P (S j) (H := s.band j) hR₁' (hσ j) (hσ j) hMargin hGap
      (fun γ f => (hCap j hj).1 (lower γ) f |>.1) ?_ ?_ ?_ ?_
    · intro γ f
      exact hMismatch _ ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (hR₁.trans γ.property.1))))
        j γ.property.2.1 γ.val.2.1 f γ.val.2.2 γ.property.2.2
    · intro γ x hx
      exact hMesh _ ((le_max_left _ _).trans ((le_max_right _ _).trans
        (hR₁.trans γ.property.1))) j γ.property.2.1 γ.val.2.1 γ.val.2.2 γ.property.2.2 x hx
    · intro γ f x hx
      exact hTail _ ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (hR₁.trans γ.property.1))))
        j γ.property.2.1 γ.val.2.1 f γ.val.2.2 γ.property.2.2 x hx
    · rintro w ⟨γ, f, x, rfl⟩
      have hRaw : label (S j).modes (DS.translate x (native γ.val.1 j
          (regularHeatScheduledPath (referencePath pair) P.z f γ.val.2.1 γ.val.1 γ.val.2.2))) ∈
          regularHeatScheduledTubeRaw P (S j) Rcap := ⟨lower γ, f, x, rfl⟩
      exact ((hCap j hj).2.2 _ (subset_closure hRaw)).trans (le_max_right _ _)
  refine ⟨hLocal.1, hLocal.2.1, ?_, ?_⟩
  · have h : (4 * σ j + σ j + σ j) * ((S j).modes.d : ℝ) ≤ ρ j := by linarith [hρ j]
    have hMul := mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans (hBand j)) 8)
    have hEq : s.band j ^ (8 : ℕ) * ρ j = 1 := by
      dsimp only [ρ]
      field_simp [ne_of_gt (zero_lt_one.trans_le (hBand j))]
    rw [hEq] at hMul
    calc
      _ = s.band j ^ (8 : ℕ) * ((4 * σ j + σ j + σ j) * ((S j).modes.d : ℝ)) := by ring
      _ ≤ 1 := hMul
  · intro p hp
    obtain ⟨γ, f, x, hx, hd⟩ := hLocal.2.2 p hp
    refine ⟨γ, f, x, hx, hd.trans_eq ?_⟩
    ring


/-- A fixed bank and a common positive lower bound on the cutoff edges
supply the stage prices in the activation collar. -/
theorem regularFraction_scheduled_activation_collar {J : ℝ}
    {pair : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s pair)
    (S : ∀ j, Stage s j) (mReg : ℕ → ℕ)
    {m : ℕ} (p : Fin m → Amp) (identify : ∀ j, Fin (S j).count → Fin m)
    (hCount : ∀ j, (S j).count ≤ m)
    (hProbes : ∀ q, Annular (p q) ∧ radialScalar (p q) ∧ scalar (p q) = p q)
    (hIdentify : ∀ j q, (S j).probe q = p (identify j q))
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j)
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hMatch : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹)
    (hNorm : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath pair i t)) + 1)
    {e : ℝ} (he : 0 < e) (hEdge : ∀ᶠ j in atTop, e ≤ (S j).edge)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0) :
    ∃ R₀ > (0 : ℝ), ∃ σ : ℕ → ℝ, (∀ j, 0 < σ j) ∧
      subpower atTop r (fun j => (σ j)⁻¹) 0 ∧
      ∀ᶠ j in atTop, ∀ R₁ ≥ R₀,
        let U := cthickening (σ j) (closure (regularHeatScheduledTubeRaw P (S j) R₁))
        let V := closure (projectCoefficients (S j) '' {w ∈ U |
          (S j).edge < probePower (S j).probe (amplitude (S j) (projectCoefficients (S j) w))})
        IsCompact U ∧ cthickening (4 * σ j) V ⊆
          ⋃ γ : regularHeatScheduledTubeActivationIndex s R₁ j,
            placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ)
              (s.band j) (1 / s.band j ^ (8 : ℕ)) := by
  obtain ⟨D, hD, hTail⟩ := regularHeatScheduledTube_exterior_power P S mReg p identify
    hCount hProbes hIdentify hCost hReg hProj hMatch
  have hEdgeSlow : subpower atTop r (fun j => (S j).edge⁻¹) 0 := by
    apply tubeRatio_subpower_of_paid_le (tubeRatio_subpower_const e⁻¹)
    filter_upwards [hEdge] with j hj
    exact ⟨(inv_pos.mpr (S j).edgePositive).le, inv_anti₀ he hj⟩
  let M := ∑ i, (lpNorm (fun k => p i k sc) 2 volume)^2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hProbe : subpower atTop r (fun j => launchProbeCost (S j)) 0 := by
    apply tubeRatio_subpower_of_paid_le (tubeRatio_subpower_const ((m : ℝ) * M))
    apply Eventually.of_forall
    intro j
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    calc
      _ ≤ ∑ _i : Fin (S j).count, M := by
        unfold launchProbeCost
        exact Finset.sum_le_sum fun i _ => by
          rw [hIdentify]
          exact Finset.single_le_sum (f := fun q => (lpNorm (fun k => p q k sc) 2 volume)^2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (identify j i))
      _ = ((S j).count : ℝ) * M := by simp
      _ ≤ (m : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount j) hM
  have hBoth : ∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
      (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) :=
    (hCost.and hReg).mono fun j h => by
      rw [min_eq_left (activation_clockCap_le_band s j _ h.2.1 h.2.2.1 h.2.2.2)]
      exact h.1
  have hTailPaid : ∀ᶠ R in atTop, ∀ j, active R j →
      ∀ (i f : Bool) (t : ℝ), t ∈ Icc 0 (2 * activation s R / R) →
        ∀ y : Space3, y ∉ closedBall (0 : Space3) (s.band j) →
          let z := native R j (regularHeatScheduledPath (referencePath pair) P.z f i R t)
          probePower (S j).probe ((S j).project (DS.translate y z)) ≤ (S j).edge / 2 := by
    have hBand := (s.slow s.band (by simp)).1.eventually_ge_atTop (max 1 (D / (e / 2)))
    have hLate := eventually_active_stage_of_eventually ((hEdge.and hBand).mono fun _ h _ _ => h)
    filter_upwards [hTail, hLate] with R ht hLate j hAct i f t hTime y hy
    obtain ⟨hE, hBand⟩ := hLate j hAct
    have hb : 1 ≤ s.band j := (le_max_left _ _).trans hBand
    have hb₀ := zero_lt_one.trans_le hb
    refine (ht j hAct i f t hTime y hy).trans ?_
    refine (div_le_div_of_nonneg_left hD hb₀ (le_self_pow₀ hb (by decide : 2 ≠ 0))).trans ?_
    exact ((div_le_iff₀ hb₀).mpr (by
      simpa only [mul_comm] using (div_le_iff₀ (half_pos he)).mp
        ((le_max_right _ _).trans hBand))).trans (div_le_div_of_nonneg_right hE (by norm_num))
  obtain ⟨R₀, hR₀, σ, hσ, hSlow, hLocal⟩ := regularFraction_scheduled_activation_collar_of_prices
    P S hBoth hProj hMatch hNorm hEdgeSlow hProbe hTailPaid hRank
  exact ⟨R₀, hR₀, σ, hσ, hSlow, hLocal.mono fun _ hj R₁ hR₁ =>
    ⟨(hj R₁ hR₁).1, (hj R₁ hR₁).2.1⟩⟩

end QG.Scalar.Fields
