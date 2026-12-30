import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientHigh
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! The exact undivided coefficients have a linear rescaled high price
in the reached configuration, on a fixed harmonic fit neighborhood. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private formalTaylorTail_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries
open private carrierRescaledNorm_normalizedCylinderCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientHigh
open private exists_taylorSource_norm_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

private theorem exists_rescaled_normalizedTaylorTail_le (s m : ℕ)
    (p : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (Z : ReducedComponent → HarmonicLp 1), ‖Z‖ < δ → ∀ (ε : ℝ) {H : ℝ≥0∞}, H < ∞ →
        (∀ j, carrierRescaledNorm ε m (sourceDensity s (Z j)) ≤ H) →
        let A := (sourceTaylorExpansion s (coordinateTaylorCoefficient p)).sum Z
        modeSourceNorm 0 1 (sourceDensity s A) ≤ 1 ∧
          carrierRescaledNorm ε m (fun l ξ => normalizedCylinderCoefficient s A (l,ξ)) ≤ K * H := by
  obtain ⟨δ₁,L,hδ₁,hL,hTaylor⟩ := exists_taylorSource_norm_bound s p hr hrp
  let C := 2 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)) *
    (Fintype.card ReducedComponent : ℝ≥0∞)
  let K := ‖(auxFourierNormalization : ℂ)‖ₑ *
    ((Fintype.card ReducedComponent : ℝ≥0∞) * ∑' n : ℕ, ‖p (n+1)‖ₑ * (r : ℝ≥0∞)^n)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.natCast_lt_top _).ne
  have hK : K < ∞ := ENNReal.mul_lt_top enorm_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top p hr hrp))
  have hnear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0, C * ‖Z‖ₑ ≤ (r : ℝ≥0∞) := by
    have hc := ((ENNReal.continuous_const_mul hC).comp continuous_enorm).continuousAt
      (x := (0 : ReducedComponent → HarmonicLp 1))
    have h0 : C * ‖(0 : ReducedComponent → HarmonicLp 1)‖ₑ < (r : ℝ≥0∞) := by simpa using hr
    exact (hc.eventually (gt_mem_nhds h0)).mono fun _ h => h.le
  obtain ⟨δ₂,hδ₂,hBall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min (min δ₁ δ₂) L⁻¹, lt_min (lt_min hδ₁ hδ₂) (inv_pos.mpr hL),K,hK,?_⟩
  intro Z hZ ε H hH hZHigh A
  obtain ⟨hFit,_,_,hA⟩ := hTaylor Z (hZ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hZ₂ : Z ∈ ball 0 δ₂ := by
    rw [mem_ball,dist_zero_right]
    exact hZ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨?_,?_⟩
  · refine (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans ?_
    rw [modeSourceNorm_sourceDensity,← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
    exact hA.trans ((mul_le_mul_of_nonneg_left (hZ.le.trans (min_le_right _ _)) hL.le).trans_eq
      (mul_inv_cancel₀ hL.ne'))
  · exact eLpNorm_carrierTaylorCoefficient_rescaled_le p hr hrp s Z hFit ε m enorm_lt_top hH
      (fun j => (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans (by
        rw [modeSourceNorm_sourceDensity]
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_le_pi_norm Z j))) hZHigh
      (by
        have hh : C * ‖Z‖ₑ ≤ (r : ℝ≥0∞) := hBall hZ₂
        simpa only [C,mul_assoc] using hh)

/-- The mass and every original undivided coefficient, including the
quadratic row coefficients, have a common finite linear bound in the
rescaled configuration norm. The constant depends only on the fixed
Taylor data, harmonic source order and derivative order. -/
theorem exists_rescaled_cylinderUndividedCoefficient_le_nearFlat {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (Z : ReducedComponent → HarmonicLp 1), ‖Z‖ < δ → ∀ (ε : ℝ) {H : ℝ≥0∞}, H < ∞ →
      (∀ j, carrierRescaledNorm ε m (sourceDensity s (Z j)) ≤ H) →
      ∀ k, carrierRescaledNorm ε m (fun l ξ => cylinderUndividedCoefficient P M s Z k (l,ξ)) ≤ K * H := by
  obtain ⟨δB,hδB,KB,hKB,hMass⟩ := exists_rescaled_normalizedTaylorTail_le s m M.series M.inner_pos
    (M.inner_lt.trans_le M.hasSeries.r_le)
  choose δ hδ K hK hC using fun i =>
    exists_rescaled_normalizedTaylorTail_le s m (P.series i) (P.inner_pos i)
      ((P.inner_lt i).trans_le (P.hasSeries i).r_le)
  classical
  let R : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)
  let F (i : ReducedCoefficient) := K i + ‖reducedCoefficient c i 0‖ₑ * KB + R * (K i + KB)
  have hR : R < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hF (i : ReducedCoefficient) : F i < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hK i,ENNReal.mul_lt_top enorm_lt_top hKB⟩,
      ENNReal.mul_lt_top hR (ENNReal.add_lt_top.mpr ⟨hK i,hKB⟩)⟩
  let price := KB + ∑ i, F i
  have hPrice : price < ∞ := ENNReal.add_lt_top.mpr ⟨hKB,ENNReal.sum_lt_top.mpr fun i _ => hF i⟩
  have hnear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0, ∀ i, ‖Z‖ < δ i := by
    apply eventually_all.mpr
    intro i
    have hi : ‖(0 : ReducedComponent → HarmonicLp 1)‖ < δ i := by simpa only [norm_zero] using hδ i
    exact continuous_norm.continuousAt.eventually (gt_mem_nhds hi)
  obtain ⟨δC,hδC,hBall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min δB δC,lt_min hδB hδC,price,hPrice,?_⟩
  intro Z hZ ε H hH hZHigh k
  let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum Z
  obtain ⟨hB₁,hB₂⟩ := hMass Z (hZ.trans_le (min_le_left _ _)) ε hH hZHigh
  cases k with
  | none =>
    exact hB₂.trans (mul_le_mul' (le_self_add : KB ≤ price) le_rfl)
  | some i =>
    let C := coefficientTail P s Z i
    have hZC : Z ∈ ball 0 δC := by
      rw [mem_ball,dist_zero_right]
      exact hZ.trans_le (min_le_right _ _)
    obtain ⟨hC₁,hC₂⟩ := hC i Z (hBall hZC i) ε hH hZHigh
    change modeSourceNorm 0 1 (sourceDensity s C) ≤ 1 at hC₁
    change carrierRescaledNorm ε m (fun l ξ => normalizedCylinderCoefficient s C (l,ξ)) ≤ K i * H at hC₂
    have hCFin : carrierRescaledNorm ε m (sourceDensity s C) < ∞ := by
      have h := hC₂.trans_lt (ENNReal.mul_lt_top (hK i) hH)
      rw [carrierRescaledNorm_normalizedCylinderCoefficient] at h
      by_contra! htop
      have hn : ‖(auxFourierNormalization : ℂ)‖ₑ ≠ 0 := enorm_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr (by unfold auxFourierNormalization; positivity))
      rw [top_le_iff.mp htop,ENNReal.mul_top hn] at h
      exact lt_irrefl _ h
    calc
      _ ≤ _ := carrierRescaledNorm_undividedCoefficientTail_le P M s Z i ε m hCFin
      _ ≤ (K i * H + ‖reducedCoefficient c i 0‖ₑ * (KB * H)) + R * ((K i * H) + KB * H) :=
        add_le_add (add_le_add hC₂ (mul_le_mul' le_rfl hB₂)) (mul_le_mul' le_rfl
          (add_le_add ((mul_le_mul' hB₁ hC₂).trans_eq (one_mul _))
            ((mul_le_mul' hC₁ hB₂).trans_eq (one_mul _))))
      _ = F i * H := by simp only [F,add_mul,mul_assoc]
      _ ≤ price * H := by
        have hi : F i ≤ ∑ j, F j := Finset.single_le_sum (f := F) (fun j _ => (zero_le : 0 ≤ F j))
          (Finset.mem_univ i)
        have hp : (∑ j, F j) ≤ price := by
          change (∑ j, F j) ≤ KB + ∑ j, F j
          exact le_add_of_nonneg_left (zero_le : 0 ≤ KB)
        exact mul_le_mul' (hi.trans hp) le_rfl

/-- The high price of the reached coefficient uses the sum of the
uncut entrance and the cutoff increment's high norms. -/
theorem exists_reached_cylinderUndividedCoefficient_rescaled_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
        let Z := configurationSources s n a u
        ‖Z‖ < δ → ∀ (ε : ℝ) {H₀ H₁ : ℝ≥0∞}, H₀ < ∞ → H₁ < ∞ →
        (∀ j, carrierRescaledNorm ε m (sourceDensity s (a j)) ≤ H₀) →
        (∀ j, carrierRescaledNorm ε m (fun l ξ => u (.inl j) (l,ξ)) ≤ H₁) →
        ∀ k, carrierRescaledNorm ε m (fun l ξ => cylinderUndividedCoefficient P M s Z k (l,ξ)) ≤
          K * (H₀ + H₁) := by
  obtain ⟨δ,hδ,K,hK,hBound⟩ := exists_rescaled_cylinderUndividedCoefficient_le_nearFlat P M s m
  refine ⟨δ,hδ,K,hK,?_⟩
  intro n a u Z hZ ε H₀ H₁ hH₀ hH₁ h₀ h₁ k
  apply hBound Z hZ ε (ENNReal.add_lt_top.mpr ⟨hH₀,hH₁⟩) _ k
  intro j
  exact (carrierRescaledNorm_configurationSources_le s n a u ε m j).trans (add_le_add (h₀ j) (h₁ j))

/-- At the manuscript envelope scaling, a coefficient of the same
quadratic size as the configuration bootstrap pays the lower-order
time-commutator absorption threshold. -/
theorem eventually_carrierTimeComm_absorption_small {K : ℝ≥0∞} (hK : K < ∞) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop,
      let ε := S ^ (-1/2000 : ℝ)
      let HT := C * (S ^ (1/100 : ℝ) * weakScale S ^ 2)
      (2 : ℝ≥0∞)^9 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT *
        (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) := by
  let D := (2 : ℝ≥0∞)^9 * K * (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)
  have hD : D < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hK) (ENNReal.natCast_lt_top _)
  let p (S : ℝ) := (D.toReal * C) * (S ^ (43/4000 : ℝ) * weakScale S)
  have hLim : Tendsto p atTop (𝓝 0) := by
    simpa only [p,mul_zero] using (tendsto_weakScale_power (b := 43/4000) (by norm_num)).const_mul (D.toReal * C)
  filter_upwards [eventually_gt_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    hLim.eventually_lt_const (show (0 : ℝ) < 1/16 by norm_num)] with S hS hμ hP
  intro ε HT
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ₀ := weakScale_nonneg hS.le
  have hHT : 0 ≤ HT := mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hS₀.le _) (sq_nonneg _))
  have hExp : ε ^ (-3/2 : ℝ) * S ^ (1/100 : ℝ) = S ^ (43/4000 : ℝ) := by
    dsimp [ε]
    rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
    norm_num
  have hLift : ε ^ (-3/2 : ℝ) * HT ≤ C * (S ^ (43/4000 : ℝ) * weakScale S) := by
    calc
      _ = C * ((ε ^ (-3/2 : ℝ) * S ^ (1/100 : ℝ)) * weakScale S ^ 2) := by dsimp [HT]; ring
      _ ≤ _ := by
        rw [hExp]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hμ₀ (sub_nonneg.mpr hμ.le)])
          (Real.rpow_nonneg hS₀.le _)) hC
  rw [show (2 : ℝ≥0∞)^9 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT *
        (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) =
        D * (ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT) by dsimp [D]; ac_rfl,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hS₀.le _) _),
    ← ENNReal.ofReal_toReal hD.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hLift ENNReal.toReal_nonneg).trans
    (by simpa only [p,mul_assoc] using hP.le))

end QG.Scalar.Geometry.AuxiliaryPrice
