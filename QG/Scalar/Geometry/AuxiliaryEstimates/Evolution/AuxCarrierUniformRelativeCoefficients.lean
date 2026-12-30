import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRowBounds

/-! All original undivided coefficients have a common ordinary L²
Lipschitz constant on a fixed small harmonic ball. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeL2 from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2
open private formalTaylorTail_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

private theorem modeSourceNorm_sourceDensity_zero_le (s : ℕ) (u : HarmonicLp 1) :
    modeSourceNorm 0 1 (sourceDensity s u) ≤ ‖u‖ₑ :=
  (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_eq (modeSourceNorm_sourceDensity s u)

private theorem normalizedProductConstant_double_le (s : ℕ) (hs : 0 < s) :
    2 * ‖(auxFourierNormalization : ℂ)‖ₑ ≤ normalizedProductConstant s := by
  rw [normalizedProductConstant, mul_comm 2]
  apply mul_le_mul' le_rfl
  have h : (2 : ℝ) ≤ (2 : ℝ)^s := by
    simpa only [pow_one] using pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  simpa using ENNReal.ofReal_le_ofReal h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
/-- The same chart radius and finite Lipschitz constant work for every
coefficient of the full undivided Einstein–scalar system. The input
difference is the cylindrical L² norm of the original configurations. -/
theorem exists_cylinderUndividedCoefficient_sub_lipschitz {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (hs : 0 < s) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
      ∀ (A B : ReducedComponent → HarmonicLp 1), ‖A‖ < δ → ‖B‖ < δ →
        ∀ {d : ℝ≥0∞}, d < ∞ →
        (∀ j, modeL2 (sourceDensity s (A j) - sourceDensity s (B j)) ≤ d) →
        ∀ k, eLpNorm (⇑(cylinderUndividedCoefficient P M s A k - cylinderUndividedCoefficient P M s B k))
          2 phaseFrequencyMeasure ≤ ENNReal.ofReal L * d := by
  let E := ReducedComponent → HarmonicLp 1
  let K := ‖(auxFourierNormalization : ℂ)‖ₑ
  let N := (Fintype.card ReducedComponent : ℝ≥0∞)
  let T := N * ∑' n : ℕ, ‖M.series (n+1)‖ₑ * (M.inner : ℝ≥0∞)^n
  let R i := N * ∑' n : ℕ, ‖P.series i (n+1)‖ₑ * (P.inner i : ℝ≥0∞)^n
  let m (A : E) := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
  let p (A : E) i := coefficientTail P s A i
  have hNear := eventually_cylinderCompressed_nearFlat P M s
  obtain ⟨hP,hM,_⟩ := hNear.self_of_nhds
  have hMr := M.inner_lt.trans_le M.hasSeries.r_le
  have hPr (i : ReducedCoefficient) := (P.inner_lt i).trans_le (P.hasSeries i).r_le
  have hm : ContinuousAt m 0 :=
    (sourceTaylorSum_smooth_and_density s M.series 0 M.inner_pos hMr hM).1.continuousAt
  have hp (i : ReducedCoefficient) : ContinuousAt (fun z => p z i) 0 :=
    (sourceTaylorSum_smooth_and_density s (P.series i) 0 (P.inner_pos i) (hPr i) (hP i)).1.continuousAt
  let D := max ‖m 0‖ (∑ i, ‖p 0 i‖) + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hm' : ∀ᶠ A : E in 𝓝 0, ‖m A‖ < D := hm.norm.eventually
    (gt_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hp' : ∀ᶠ A : E in 𝓝 0, ∀ i, ‖p A i‖ < D := by
    apply eventually_all.mpr
    intro i
    refine (hp i).norm.eventually (gt_mem_nhds ?_)
    have h := Finset.single_le_sum (f := fun i => ‖p 0 i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact (h.trans (le_max_right _ _)).trans_lt (lt_add_one _)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hNear.and (hm'.and hp'))
  let W i := R i + ‖(reducedCoefficient c i 0 : ℂ)‖ₑ * T +
    K * (ENNReal.ofReal D * R i + T * ENNReal.ofReal D)
  let L₀ := K * (T + ∑ i, W i)
  have hT : T < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top M.series M.inner_pos hMr)
  have hR (i : ReducedCoefficient) : R i < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (formalTaylorTail_lt_top (P.series i) (P.inner_pos i) (hPr i))
  have hL : L₀ < ∞ := by
    apply ENNReal.mul_lt_top enorm_lt_top
    refine ENNReal.add_lt_top.mpr ⟨hT, ENNReal.sum_lt_top.mpr (fun i _ => ?_)⟩
    dsimp only [W]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hR i, ENNReal.mul_lt_top enorm_lt_top hT⟩,
      ENNReal.mul_lt_top enorm_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hR i), ENNReal.mul_lt_top hT ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨δ,L₀.toReal,hδ,ENNReal.toReal_nonneg,?_⟩
  intro A B hA hB d hd hDsub k
  obtain ⟨⟨hPA,hMA,_⟩,hmA,hpA⟩ := hball (show A ∈ ball 0 δ by simpa [mem_ball, dist_zero_right])
  obtain ⟨⟨hPB,hMB,_⟩,_hmB,hpB⟩ := hball (show B ∈ ball 0 δ by simpa [mem_ball, dist_zero_right])
  let h := max ‖A‖ₑ ‖B‖ₑ
  have hh : h < ∞ := max_lt enorm_lt_top enorm_lt_top
  have hfit {r : ℝ≥0∞} (ha : normalizedProductConstant s * (N * ‖A‖ₑ) < r)
      (hb : normalizedProductConstant s * (N * ‖B‖ₑ) < r) :
      2 * K * (N * h) ≤ r := by
    refine (mul_le_mul' (normalizedProductConstant_double_le s hs) le_rfl).trans ?_
    rcases le_total ‖A‖ₑ ‖B‖ₑ with hAB | hBA
    · simpa only [h,max_eq_right hAB] using hb.le
    · simpa only [h,max_eq_left hBA] using ha.le
  have hF j := ((modeSourceNorm_sourceDensity_zero_le s (A j)).trans
    (show ‖A j‖ₑ ≤ ‖A‖ₑ from ENNReal.coe_le_coe.mpr (nnnorm_le_pi_nnnorm A j))).trans (le_max_left ‖A‖ₑ ‖B‖ₑ)
  have hG j := ((modeSourceNorm_sourceDensity_zero_le s (B j)).trans
    (show ‖B j‖ₑ ≤ ‖B‖ₑ from ENNReal.coe_le_coe.mpr (nnnorm_le_pi_nnnorm B j))).trans (le_max_right ‖A‖ₑ ‖B‖ₑ)
  have hCoeff := eLpNorm_cylinderUndividedCoefficient_sub_le P M s A B hPA hPB hMA hMB hh hd
    hF hG hDsub (hfit hMA hMB) (fun i => hfit (hPA i) (hPB i)) k
  rw [ENNReal.ofReal_toReal hL.ne]
  refine hCoeff.trans (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
  cases k with
  | none => exact le_add_of_nonneg_right bot_le
  | some i =>
    have hmA' : modeSourceNorm 0 1 (sourceDensity s (m A)) ≤ ENNReal.ofReal D :=
      (modeSourceNorm_sourceDensity_zero_le s _).trans (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hmA.le)
    have hpB' : modeSourceNorm 0 1 (sourceDensity s (p B i)) ≤ ENNReal.ofReal D :=
      (modeSourceNorm_sourceDensity_zero_le s _).trans (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hpB i).le)
    exact (show R i + ‖(reducedCoefficient c i 0 : ℂ)‖ₑ * T +
      K * (modeSourceNorm 0 1 (sourceDensity s (m A)) * R i +
        T * modeSourceNorm 0 1 (sourceDensity s (p B i))) ≤ W i from
      add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (mul_le_mul' hmA' le_rfl) (mul_le_mul' le_rfl hpB'))))
        |>.trans ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left bot_le))

end QG.Scalar.Geometry.AuxiliaryPrice
