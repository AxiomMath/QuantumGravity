import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCoefficientGradientHigh

/-! Fixed weighted Fourier L¹ and developed weighted Fourier L² prices
for the Fourier readout of one analytic map. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

set_option maxHeartbeats 2000000 in
theorem exists_analyticMode_frozen_split_readout {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : (ι → ℝ) → ℝ} (hg : AnalyticAt ℝ g 0) (hg₀ : g 0 = 0) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧ K < ∞ ∧
      ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ (f a : ι → ModeDensity) {h h₀ D : ℝ≥0∞},
      h ≤ δ → h₀ ≤ h → D < ∞ →
      (∀ i l, Measurable (f i l)) → (∀ i l, Measurable (a i l)) →
      (∀ i, modeSourceNorm 0 1 (f i) ≤ h) →
      (∀ i, modeSourceNorm (2*m) 1 (a i) ≤ h₀) →
      (∀ i, carrierRescaledNorm ε m (f i - a i) ≤ D) →
      ∃ F A : ModeDensity, (∀ l, Measurable (F l)) ∧ (∀ l, Measurable (A l)) ∧
        modeSourceNorm 0 1 F < ∞ ∧ modeSourceNorm (2*m) 1 A ≤ K * h₀ ∧
        carrierRescaledNorm ε m (F - A) ≤ K * D ∧
        (∀ Q t x (z : ι → ℝ),
          (∀ i, evalMode Q (f i) t x = (z i : ℂ)) → evalMode Q F t x = (g z : ℂ)) ∧
        (∀ Q t x (z : ι → ℝ),
          (∀ i, evalMode Q (a i) t x = (z i : ℂ)) → evalMode Q A t x = (g z : ℂ)) := by
  classical
  obtain ⟨p,R,hp⟩ := hg
  obtain ⟨r,hr₀,hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : 0 < r := by exact_mod_cast hr₀
  have hrp := hrR.trans_le hp.r_le
  let N : ℝ≥0∞ := Fintype.card ι
  let L := ‖(auxFourierNormalization : ℂ)‖ₑ
  let W := ENNReal.ofReal ((4 : ℝ)^m)
  let B := 6 * (L * W) * N
  have hB : B ≠ ∞ := by dsimp [B,L,W,N]; finiteness
  let K := N * ∑' n : ℕ, ‖p (n+1)‖ₑ * (r : ℝ≥0∞)^n
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top p hr hrp)
  let d : ℝ := (r : ℝ) / (B.toReal + 1)
  have hd : 0 < d := div_pos (by exact_mod_cast hr) (by positivity)
  have hfitD : B * ENNReal.ofReal d ≤ (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc
      B.toReal * d ≤ (B.toReal + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = r := by dsimp [d]; field_simp
  refine ⟨ENNReal.ofReal d,K,ENNReal.ofReal_pos.mpr hd,ENNReal.ofReal_lt_top,hK,?_⟩
  intro ε hε f a h h₀ D hh hh₀ hD hf ha hF hA hDiff
  have hhfin := hh.trans_lt ENNReal.ofReal_lt_top
  have hfit : 6 * (L * W) * (N * h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_right hh B).trans hfitD
  have hW : 1 ≤ W := ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
  have hN : 1 ≤ N := by
    change (1 : ℝ≥0∞) ≤ (Fintype.card ι : ℕ)
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hLW : L ≤ L * W := le_mul_of_one_le_right' hW
  have h6 : L * W ≤ 6 * (L * W) := le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 6)
  have hOne : L * (N * h) ≤ (r : ℝ≥0∞) := (mul_le_mul' (hLW.trans h6) le_rfl).trans hfit
  have hLh : L * h ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' le_rfl (le_mul_of_one_le_left' hN)).trans hOne
  have hFitA : L * ENNReal.ofReal ((2 : ℝ)^(2*m)) * (N * h₀) ≤ (r : ℝ≥0∞) := by
    rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    exact (mul_le_mul' h6 (mul_le_mul' le_rfl hh₀)).trans hfit
  let F := modeTaylorSeries (coordinateTaylorCoefficient p) f
  let A := modeTaylorSeries (coordinateTaylorCoefficient p) a
  have hSeries {b : ι → ModeDensity} (hb : ∀ i l, Measurable (b i l))
      (hLow : ∀ i, modeSourceNorm 0 1 (b i) ≤ h) :
      modeSourceNorm 0 1 (modeTaylorSeries (coordinateTaylorCoefficient p) b) < ∞ ∧
      ∀ (Q t : ℝ) (x : Space3) (z : ι → ℝ),
        (∀ i, evalMode Q (b i) t x = (z i : ℂ)) →
        evalMode Q (modeTaylorSeries (coordinateTaylorCoefficient p) b) t x = (g z : ℂ) := by
    have hMajor := coordinateTaylorMajorant_lt_top 0 p hLow hhfin
      (by simpa only [pow_zero, ENNReal.ofReal_one, mul_one,L,N] using hOne) hr hrp
    refine ⟨(modeTaylorSeries_L1 0 _ hb).trans_lt hMajor,?_⟩
    intro Q t x z hz
    have hz' (i : ι) : ‖z i‖ ≤ (r : ℝ) := by
      apply ENNReal.ofReal_le_coe.mp
      rw [← Complex.norm_real, ofReal_norm, ← hz i]
      exact (evalMode_enorm_le (s := 0) Q t x (fun l => (hb i l).aestronglyMeasurable)).trans
        ((mul_le_mul_right (hLow i) _).trans hLh)
    have hzBall : z ∈ eball (0 : ι → ℝ) R := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr ((pi_norm_le_iff_of_nonneg r.coe_nonneg).mpr hz')).trans_lt hrR
    simpa only [hg₀, Complex.ofReal_zero, zero_add] using
      (evalMode_formalTaylor 0 hp hzBall Q t x hb (fun i => (hLow i).trans_lt hhfin) hz hMajor)
  have hfs := hSeries hf hF
  have has := hSeries ha (fun i => (modeSourceNorm_order_mono (Nat.zero_le (2*m)) 1 (a i)).trans
    ((hA i).trans hh₀))
  refine ⟨F,A,modeTaylorSeries_measurable _ hf,modeTaylorSeries_measurable _ ha,hfs.1,?_,?_,hfs.2,has.2⟩
  · refine (modeTaylorSeries_L1 (2*m) _ ha).trans
      ((modeTaylorMajorant_bound (2*m) _ (fun n => ‖p (n+1)‖ₑ) hA
        (fun n w => coordinateTaylorCoefficient_bound p ⟨n,w⟩) hFitA).trans_eq ?_)
    dsimp only [K, N]
    ac_rfl
  · exact carrierRescaledNorm_modeTaylorSeries_frozen_difference_le p hr hrp hε m hhfin hD hf ha
      hF (fun i => (hA i).trans hh₀) hDiff hfit

end QG.Scalar.Geometry.AuxiliaryPrice
