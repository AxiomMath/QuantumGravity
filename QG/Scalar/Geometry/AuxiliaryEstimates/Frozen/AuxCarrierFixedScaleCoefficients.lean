import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient

/-! The literal mass and undivided principal coefficients satisfy
all fixed-scale estimates on the same low-order neighborhood. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_normalizedCylinderCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientHigh
open private exists_taylorSource_norm_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices

private theorem exists_normalizedTaylorTail_fixed_scale (s : ℕ)
    (p : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (Z : ReducedComponent → HarmonicLp 1), ‖Z‖ < δ → ∀ (ε : ℝ) {H : ℝ≥0∞}, H < ∞ →
        (∀ j, carrierRescaledNorm ε m (sourceDensity s (Z j)) ≤ H) →
        let A := (sourceTaylorExpansion s (coordinateTaylorCoefficient p)).sum Z
        modeSourceNorm 0 1 (sourceDensity s A) ≤ 1 ∧
          carrierRescaledNorm ε m (fun l ξ => normalizedCylinderCoefficient s A (l,ξ)) ≤ K * H := by
  obtain ⟨δ₁,L,hδ₁,hL,hTaylor⟩ := exists_taylorSource_norm_bound s p hr hrp
  let C := 3 * ‖(auxFourierNormalization : ℂ)‖ₑ * (Fintype.card ReducedComponent : ℝ≥0∞)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) enorm_ne_top) (ENNReal.natCast_lt_top _).ne
  have hnear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0, C * ‖Z‖ₑ ≤ (r : ℝ≥0∞) := by
    have hc := ((ENNReal.continuous_const_mul hC).comp continuous_enorm).continuousAt
      (x := (0 : ReducedComponent → HarmonicLp 1))
    have h0 : C * ‖(0 : ReducedComponent → HarmonicLp 1)‖ₑ < (r : ℝ≥0∞) := by simpa using hr
    exact (hc.eventually (gt_mem_nhds h0)).mono fun _ h => h.le
  obtain ⟨δ₂,hδ₂,hBall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min (min δ₁ δ₂) L⁻¹, lt_min (lt_min hδ₁ hδ₂) (inv_pos.mpr hL),?_⟩
  intro m
  obtain ⟨K,hK,hCoefficient⟩ := exists_eLpNorm_carrierTaylorCoefficient_fixed_scale p hr hrp m
  refine ⟨K,hK,?_⟩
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
  · exact hCoefficient s Z hFit ε enorm_lt_top hH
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
theorem exists_cylinderUndividedCoefficient_fixed_scale {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (Z : ReducedComponent → HarmonicLp 1), ‖Z‖ < δ → ∀ (ε : ℝ) {H : ℝ≥0∞}, H < ∞ →
      (∀ j, carrierRescaledNorm ε m (sourceDensity s (Z j)) ≤ H) →
      ∀ k, carrierRescaledNorm ε m (fun l ξ => cylinderUndividedCoefficient P M s Z k (l,ξ)) ≤ K * H := by
  obtain ⟨δB,hδB,hMass⟩ := exists_normalizedTaylorTail_fixed_scale s M.series M.inner_pos
    (M.inner_lt.trans_le M.hasSeries.r_le)
  choose δ hδ hC using fun i =>
    exists_normalizedTaylorTail_fixed_scale s (P.series i) (P.inner_pos i)
      ((P.inner_lt i).trans_le (P.hasSeries i).r_le)
  classical
  have hnear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0, ∀ i, ‖Z‖ < δ i := by
    apply eventually_all.mpr
    intro i
    have hi : ‖(0 : ReducedComponent → HarmonicLp 1)‖ < δ i := by simpa only [norm_zero] using hδ i
    exact continuous_norm.continuousAt.eventually (gt_mem_nhds hi)
  obtain ⟨δC,hδC,hBall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min δB δC,lt_min hδB hδC,?_⟩
  intro m
  obtain ⟨KB,hKB,hMass⟩ := hMass m
  choose Km hKm hCm using fun i => hC i m
  let R : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)
  let F (i : ReducedCoefficient) := Km i + ‖reducedCoefficient c i 0‖ₑ * KB + R * (Km i + KB)
  have hR : R < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hF (i : ReducedCoefficient) : F i < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hKm i,ENNReal.mul_lt_top enorm_lt_top hKB⟩,
      ENNReal.mul_lt_top hR (ENNReal.add_lt_top.mpr ⟨hKm i,hKB⟩)⟩
  let price := KB + ∑ i, F i
  have hPrice : price < ∞ := ENNReal.add_lt_top.mpr ⟨hKB,ENNReal.sum_lt_top.mpr fun i _ => hF i⟩
  refine ⟨price,hPrice,?_⟩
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
    obtain ⟨hC₁,hC₂⟩ := hCm i Z (hBall hZC i) ε hH hZHigh
    change modeSourceNorm 0 1 (sourceDensity s C) ≤ 1 at hC₁
    change carrierRescaledNorm ε m (fun l ξ => normalizedCylinderCoefficient s C (l,ξ)) ≤ Km i * H at hC₂
    have hCFin : carrierRescaledNorm ε m (sourceDensity s C) < ∞ := by
      have h := hC₂.trans_lt (ENNReal.mul_lt_top (hKm i) hH)
      rw [carrierRescaledNorm_normalizedCylinderCoefficient] at h
      by_contra! htop
      have hn : ‖(auxFourierNormalization : ℂ)‖ₑ ≠ 0 := enorm_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr (by unfold auxFourierNormalization; positivity))
      rw [top_le_iff.mp htop,ENNReal.mul_top hn] at h
      exact lt_irrefl _ h
    calc
      _ ≤ _ := carrierRescaledNorm_undividedCoefficientTail_le P M s Z i ε m hCFin
      _ ≤ (Km i * H + ‖reducedCoefficient c i 0‖ₑ * (KB * H)) + R * ((Km i * H) + KB * H) :=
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

end QG.Scalar.Geometry.AuxiliaryPrice
