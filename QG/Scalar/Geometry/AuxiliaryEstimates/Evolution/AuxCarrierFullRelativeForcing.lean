import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformRelativeCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierQuadraticDifference

/-! The exact relative forcing of the lifted Einstein–scalar cutoff
equations has a single Lipschitz price on the same affine chart. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeL2 from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2

private theorem eLpNorm_cylinderL1_zero_two :
    eLpNorm (⇑(0 : CylinderL1)) 2 phaseFrequencyMeasure = 0 :=
  (eLpNorm_congr_ae (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure)).trans eLpNorm_zero

private theorem eLpNorm_carrierRateBlock_sub_le (A B : Index → Index → CylinderL1)
    {D : ℝ≥0∞}
    (h : ∀ i j, eLpNorm (⇑(A i j - B i j)) 2 phaseFrequencyMeasure ≤ D)
    (a b : ReducedState) :
    eLpNorm (⇑(carrierRateBlock A a b - carrierRateBlock B a b)) 2 phaseFrequencyMeasure ≤ D := by
  have hzero : eLpNorm (⇑(0 : CylinderL1)) 2 phaseFrequencyMeasure ≤ D := by
    rw [eLpNorm_cylinderL1_zero_two]
    exact zero_le
  rcases a with j | ⟨i,j⟩ <;> rcases b with l | ⟨k,l⟩
  · simpa only [carrierRateBlock, sub_zero] using hzero
  · simpa only [carrierRateBlock, sub_zero] using hzero
  · simpa only [carrierRateBlock, sub_zero] using hzero
  · by_cases hl : l = j
    · simpa [carrierRateBlock, hl] using h i k
    · simpa only [carrierRateBlock, ite_eq_right hl, sub_zero] using hzero

open private contDiffAt_cylinderUndividedCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
open private cylinderUndividedCoefficient_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRowBounds

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2200000 in
/-- Uniform Lipschitz price for the exact two-cutoff forcing. The
undivided coefficient differences and the quadratic differences both
use the ordinary cylindrical L² distance between the full states. The
prices in the two arguments are ordinary Fourier L¹ prices. -/
theorem exists_norm_carrierFullCutoffForcing_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (hs : 0 < s) :
    ∃ δ > 0, ∀ B D V : ℝ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ (Q : ℝ) (n m : ℕ) (a : ReducedComponent → HarmonicLp 1)
        (u w v : CylinderReducedState),
        let Z := configurationSources s n a u
        let W := configurationSources s m a w
        ‖Z‖ < δ → ‖W‖ < δ →
        (∀ k, cylinderCut n (u k) = u k) →
        (∀ k, cylinderCut m (w k) = w k) →
        (∀ k : ReducedRate, eLpNorm (⇑(u (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal B) →
        (∀ k : ReducedRate, eLpNorm (⇑(w (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal B) →
        (∀ i k, eLpNorm (⇑(cylinderCutDerivative Q m i (w k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal D) →
        (∀ k, eLpNorm (⇑(v k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal V) →
        ∀ k, ‖cylinderMatrixCutoffForcing Q m
          (fun i => carrierRateBlock (cylinderUndividedSpaceFlat i))
          (fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i))
          (fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s W i))
          (carrierRateBlock (cylinderUndividedTimeTail P M s Z))
          (carrierRateBlock (cylinderUndividedTimeTail P M s W))
          w v (cylinderCarrierFullForcing P M s n a u) (cylinderCarrierFullForcing P M s m a w) k‖ ≤
          L * ‖u-w‖ := by
  obtain ⟨δ₀,L₀,hδ₀,_,hDiff⟩ := exists_cylinderUndividedCoefficient_sub_lipschitz P M s hs
  obtain ⟨hP,hM,_⟩ := (eventually_cylinderCompressed_nearFlat P M s).self_of_nhds
  have hNear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0,
      ∀ q, ‖cylinderUndividedCoefficient P M s Z q‖ < 1 := by
    apply eventually_all.mpr
    intro q
    refine (contDiffAt_cylinderUndividedCoefficient P M s 0 hP hM q).continuousAt.norm.eventually
      (gt_mem_nhds ?_)
    simpa only [cylinderUndividedCoefficient_zero, norm_zero] using
      (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨δ₁,hδ₁,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro B D V
  let B₁ := ENNReal.ofReal B
  let K := ENNReal.ofReal L₀
  let J := ‖(auxFourierNormalization : ℂ)‖ₑ * (B₁ * B₁)
  let G := ∑ j : ReducedComponent, ∑ k : ReducedRate, ∑ l : ReducedRate,
    ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ
  let N := (Fintype.card ReducedState : ℝ≥0∞)
  let R := 1 + (Fintype.card ReducedRate : ℝ≥0∞)^2 *
    ((G+1) * (‖(auxFourierNormalization : ℂ)‖ₑ * (2*B₁)) + K*J)
  let L := R + (Fintype.card Axis : ℝ≥0∞) * N * K * ENNReal.ofReal D +
    N * K * ENNReal.ofReal V
  have hG : G < ∞ := ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  have hJ : J < ∞ := ENNReal.mul_lt_top enorm_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hR : R < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hG,ENNReal.one_lt_top⟩)
        (ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ∞) ENNReal.ofReal_lt_top)),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ⟩)⟩
  have hN : N < ∞ := ENNReal.natCast_lt_top _
  have hL : L < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hR,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hN)
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top⟩,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hN ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top⟩
  refine ⟨L.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro Q n m a u w v Z W hZ hW hu hw hU hW₁ hD hV k
  have hComp : ∀ j, modeL2 (sourceDensity s (Z j) - sourceDensity s (W j)) ≤ ‖u-w‖ₑ := by
    intro j
    rw [eLpNorm_configurationSources_sub_eq s n m a u w j (hu _) (hw _)]
    exact enorm_le_iff_norm_le.mpr (norm_le_pi_norm (u-w) (.inl j))
  have hCoeff := hDiff Z W (hZ.trans_le (min_le_left ..)) (hW.trans_le (min_le_left ..))
    enorm_lt_top hComp
  have hFlat j k l : ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ ≤ G :=
    calc
      _ ≤ ∑ l : ReducedRate, ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ :=
        Finset.single_le_sum (f := fun l : ReducedRate => ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ)
          (fun _ _ => bot_le) (Finset.mem_univ l)
      _ ≤ ∑ k : ReducedRate, ∑ l : ReducedRate, ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ :=
        Finset.single_le_sum
          (f := fun k : ReducedRate => ∑ l : ReducedRate, ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ)
          (fun _ _ => bot_le) (Finset.mem_univ k)
      _ ≤ G := Finset.single_le_sum
        (f := fun j : ReducedComponent => ∑ k : ReducedRate, ∑ l : ReducedRate,
          ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ)
        (fun _ _ => bot_le) (Finset.mem_univ j)
  have hSize k : ‖cylinderUndividedCoefficient P M s Z k‖ₑ ≤ (1 : ℝ≥0∞) := by
    have h := (hBall (show Z ∈ ball 0 δ₁ by
      simpa only [mem_ball, dist_zero_right] using hZ.trans_le (min_le_right δ₀ δ₁)) k).le
    simpa only [ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
  have hLower k :
      ‖cylinderCarrierFullForcing P M s n a u k - cylinderCarrierFullForcing P M s m a w k‖ₑ ≤
        R * ‖u-w‖ₑ :=
    enorm_cylinderCarrierFullForcing_sub_le P M s n m a u w
      (fun k => hu _) (fun k => hw _) ENNReal.ofReal_lt_top hU hW₁ hFlat
      (fun j k l => hSize _) (fun j k l => hCoeff _)
      (fun k l => (eLpNorm_cylinderRateProduct_one_le s m w k l (fun k => hw _)).trans
        (mul_le_mul' le_rfl (mul_le_mul' (hW₁ k) (hW₁ l)))) k
  have hSpace i b j : eLpNorm (⇑(cylinderUndividedSpaceTail P M s Z i b j -
      cylinderUndividedSpaceTail P M s W i b j)) 2 phaseFrequencyMeasure ≤ K * ‖u-w‖ₑ := by
    induction b using Fin.cases <;> induction j using Fin.cases
    · exact hCoeff (some (.inl (i,0)))
    · exact hCoeff (some (.inl (i,_)))
    · exact hCoeff (some (.inl (i,_)))
    · rw [show cylinderUndividedSpaceTail P M s Z i _ _ = 0 from rfl,
        show cylinderUndividedSpaceTail P M s W i _ _ = 0 from rfl, sub_zero,
        eLpNorm_cylinderL1_zero_two]
      exact zero_le
  have hTime b j : eLpNorm (⇑(cylinderUndividedTimeTail P M s W b j -
      cylinderUndividedTimeTail P M s Z b j)) 2 phaseFrequencyMeasure ≤ K * ‖u-w‖ₑ := by
    have hCoeff' q : eLpNorm (⇑(cylinderUndividedCoefficient P M s W q -
        cylinderUndividedCoefficient P M s Z q)) 2 phaseFrequencyMeasure ≤ K * ‖u-w‖ₑ := by
      rw [← neg_sub (cylinderUndividedCoefficient P M s Z q),
        eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
      exact hCoeff q
    induction b using Fin.cases <;> induction j using Fin.cases
    · exact hCoeff' none
    · change eLpNorm (⇑((0 : CylinderL1) - 0)) 2 phaseFrequencyMeasure ≤ _
      rw [sub_zero, eLpNorm_cylinderL1_zero_two]
      exact zero_le
    · change eLpNorm (⇑((0 : CylinderL1) - 0)) 2 phaseFrequencyMeasure ≤ _
      rw [sub_zero, eLpNorm_cylinderL1_zero_two]
      exact zero_le
    · exact hCoeff' (some (.inl (_,_)))
  have h := enorm_cylinderMatrixCutoffForcing_le Q m
    (fun i => carrierRateBlock (cylinderUndividedSpaceFlat i))
    (fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i))
    (fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s W i))
    (carrierRateBlock (cylinderUndividedTimeTail P M s Z))
    (carrierRateBlock (cylinderUndividedTimeTail P M s W))
    w v (cylinderCarrierFullForcing P M s n a u) (cylinderCarrierFullForcing P M s m a w) k
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp
  rw [ofReal_norm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hL.ne,
    ofReal_norm]
  refine h.trans ?_
  calc
    _ ≤ R * ‖u-w‖ₑ +
      (∑ _i : Axis, ∑ _b : ReducedState, K * ‖u-w‖ₑ * ENNReal.ofReal D) +
      (∑ _b : ReducedState, K * ‖u-w‖ₑ * ENNReal.ofReal V) := by
      refine add_le_add (add_le_add (hLower k) ?_) ?_
      · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul' (eLpNorm_carrierRateBlock_sub_le _ _ (hSpace i) k b) (hD i b)
      · exact Finset.sum_le_sum fun b _ =>
          mul_le_mul' (eLpNorm_carrierRateBlock_sub_le _ _ hTime k b) (hV b)
    _ = L * ‖u-w‖ₑ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L, N]
      ring

end QG.Scalar.Geometry.AuxiliaryPrice
