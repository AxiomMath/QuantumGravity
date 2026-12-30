import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedSignedGenerator
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticShift
import QG.Scalar.Scattering.Collision.Mixed.MixedTaylorAngular

/-! Timed weight prices for the finite signed generator along the shifted trial path. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint quarticRestWickCut
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private timedSignedWeight_add from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedSignedGenerator

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future)

private local instance mixedShiftContinuousSMul : ContinuousSMul ℝ (RestSum →L[ℂ] RestSum) :=
  ⟨show Continuous (fun p : ℝ × (RestSum →L[ℂ] RestSum) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem timedShiftWeight_sub {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b}
    {T U : Op₀} {C D : ℝ} (hT : FixedTotalTimedJetWeightBound a b ha hb T C)
    (hU : FixedTotalTimedJetWeightBound a b ha hb U D) :
    FixedTotalTimedJetWeightBound a b ha hb (T-U) (C+D) := by
  obtain ⟨V,hV,hVn⟩ := hT
  obtain ⟨W,hW,hWn⟩ := hU
  refine ⟨V-W, ?_, (norm_sub_le _ _).trans (add_le_add hVn hWn)⟩
  rw [mul_sub, sub_mul, hV, hW]

private theorem timedShiftWeight_smul {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b}
    {T : Op₀} {C E d : ℝ} (hT : FixedTotalTimedJetWeightBound a b ha hb T C) (hd : |d| ≤ E) :
    FixedTotalTimedJetWeightBound a b ha hb (d • T) (E*C) := by
  obtain ⟨V,hV,hVn⟩ := hT
  refine ⟨(d : ℂ) • V, ?_, ?_⟩
  · change fixedTotalWeightDecode b hb ∘L ((d : ℂ) • V) =
      ((d : ℂ) • T) ∘L fixedTotalWeightDecode a ha
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    exact congrArg ((d : ℂ) • ·) hV
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hd hVn (norm_nonneg _) ((abs_nonneg _).trans hd)

private theorem timedShiftWeight_sum {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b}
    {T : ℕ → Op₀} {C : ℕ → ℝ} (I : Finset ℕ)
    (h : ∀ i ∈ I, FixedTotalTimedJetWeightBound a b ha hb (T i) (C i)) :
    FixedTotalTimedJetWeightBound a b ha hb (∑ i ∈ I, T i) (∑ i ∈ I, C i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, by simp, by simp⟩
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact timedSignedWeight_add (h i (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem mixedAdjustmentShiftCoeff_smooth (i : ℕ) :
    ContDiff ℝ ∞ (mixedAdjustmentShiftCoeff i) := by
  unfold mixedAdjustmentShiftCoeff
  fun_prop

private theorem mixedAdjustmentShiftCoeff_bound (i k : ℕ) :
    ∃ E ≥ (0 : ℝ), ∀ h, |h| ≤ 1 → ‖iteratedDeriv k (mixedAdjustmentShiftCoeff i) h‖ ≤ E := by
  have hc : Continuous (fun h => ‖iteratedDeriv k (mixedAdjustmentShiftCoeff i) h‖) :=
    ((mixedAdjustmentShiftCoeff_smooth i).continuous_iteratedDeriv k (by simp)).norm
  obtain ⟨E,hE⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).bddAbove_image hc.continuousOn
  have hBound (h : ℝ) (hh : |h| ≤ 1) :
      ‖iteratedDeriv k (mixedAdjustmentShiftCoeff i) h‖ ≤ E :=
    hE ⟨h, abs_le.mp hh, rfl⟩
  exact ⟨E, (norm_nonneg _).trans (hBound 0 (by norm_num)), hBound⟩

set_option maxHeartbeats 2200000 in
/-- On the common mass chart, the shifted generator inherits timed prices
from the zero profile and the finitely many fixed lower-jet directions.
The prices are uniform in the cut, shift centre, and admissible trial. -/
theorem exists_mixedShiftGenerator_prices
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (s : Set ℝ) (hs : IsOpen s)
    (hChart : ∀ y ∈ s, Real.exp y ≤ fixedTotalTimedQuarticCap A ∧ y < 0)
    (hOrd : ∀ y ∈ s, ∀ M, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ)
      (restTrialPoint c y) (restTrialPoint c y).property M)
    (T : (ℝ → ℝ) → ∀ y : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert
      (restTrialPoint c y) (restTrialPoint c y).property))
    (hT : ∀ β : ℝ → ℝ, Measurable β → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) →
      ∀ y ∈ s, ∀ N u v, ⟪v,T β y N u⟫_ℂ =
        fixedTotalLiftElement (trialPrescribedBlock A c β) (restTrialPoint c y) N
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v))
    (C : ℕ → ℝ → ℝ → ℝ) (hC : ∀ k b η, 0 ≤ C k b η)
    (hPrices : ∀ β : ℝ → ℝ, Measurable β → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) →
      (∀ k : ℕ, ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio 0)) →
      ∀ M : ℕ → ℝ, (∀ k, 0 ≤ M k) →
      (∀ k l, l ≤ k → ∀ y < 0, ‖iteratedDeriv l (fun z => β (Real.exp z)) y‖ ≤ M k) →
      ∀ y ∈ s, ∀ N (k : ℕ),
        ContDiffAt ℝ k (fixedTotalTimedSignedGenerator c (T β) N) y ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
            (iteratedDeriv k (fixedTotalTimedSignedGenerator c (T β) N) y) (C k (M k) η))
    (j : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ P : ℕ → ℝ → ℝ, (∀ k η, 0 ≤ P k η) ∧
      ∀ {T₀ : ℝ}, T₀ < 1 → ∀ (r : MixedAdjustmentTrial T₀), MixedLogRegular r →
        (∀ i < j, ∀ y, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) y‖ ≤ D) →
        ∀ x ∈ s, ∀ V : Set ℝ, IsOpen V → V ⊆ s →
          (∀ y ∈ V, |y-x| < 1 ∧ ∀ t > 0, |mixedAdjustmentShift r j (y-x) t| ≤ 1) →
          ∀ y ∈ V, ∀ N (k : ℕ),
            ContDiffAt ℝ k
              (fun z => fixedTotalTimedSignedGenerator c (T (mixedAdjustmentShift r j (z-x))) N z) y ∧
            ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
              FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
                (iteratedDeriv k
                  (fun z => fixedTotalTimedSignedGenerator c (T (mixedAdjustmentShift r j (z-x))) N z) y)
                (P k η) := by
  choose E hE hEBound using mixedAdjustmentShiftCoeff_bound
  let P (k : ℕ) (η : ℝ) := C k 0 η +
    ∑ i ∈ Finset.range j, E i k * (C 0 D η + C 0 0 η)
  have hP (k : ℕ) (η : ℝ) : 0 ≤ P k η :=
    add_nonneg (hC k 0 η) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hE i k) (add_nonneg (hC 0 D η) (hC 0 0 η)))
  refine ⟨P,hP,?_⟩
  intro T₀ hT₀ r hr hLow x hx V hV hVs hGerm y hy N k
  let G (β : ℝ → ℝ) (z : ℝ) : Op₀ := fixedTotalTimedSignedGenerator c (T β) N z
  let β (i : ℕ) := mixedAdjustmentDirection r i
  let γ (z : ℝ) := mixedAdjustmentShift r j (z-x)
  have hZero : ∀ t > 0, |(0 : ℝ → ℝ) t| ≤ 0 := by simp
  have hZeroSmooth : ∀ l : ℕ, ContDiffOn ℝ l (fun z => (0 : ℝ → ℝ) (Real.exp z)) (Iio 0) :=
    fun _ => contDiff_const.contDiffOn
  have hZeroPrices (z : ℝ) (hz : z ∈ s) (l : ℕ) :=
    hPrices 0 measurable_const hZero hZeroSmooth 0 (by simp) (by simp) z hz N l
  have hβMeas (i : ℕ) : Measurable (β i) :=
    mixedLogLift_measurable (hr.contDiff_jet i).continuous
  have hβBound (i : ℕ) (hi : i < j) : ∀ t > 0, |β i t| ≤ D :=
    mixedAdjustmentDirection_bound r hT₀.le hD (hLow i hi)
  have hβSmooth (i : ℕ) (l : ℕ) :
      ContDiffOn ℝ l (fun z => β i (Real.exp z)) (Iio 0) :=
    (contDiff_infty.mp (mixedLogLift_smooth (hr.contDiff_jet i)) l).contDiffOn
  have hβPrices (i : ℕ) (hi : i < j) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 2)
      (η : ℝ) (hη : 0 < η) (hgap : η ≤ a-b) :
      FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (G (β i) x) (C 0 D η) := by
    choose B hB hJet using hr.estimate_jet i
    let L (l : ℕ) := if l = 0 then D else B l
    have hL (l : ℕ) : 0 ≤ L l := by
      by_cases hl : l = 0
      · simpa only [L, ite_eq_left hl] using hD
      · simpa only [L, ite_eq_right hl] using hB l
    have hBound (l d : ℕ) (hd : d ≤ l) (z : ℝ) :
        ‖iteratedDeriv d (iteratedDeriv i (mixedAdjustmentLogProfile r)) z‖ ≤ L l := by
      by_cases hl : l = 0
      · have hd₀ : d = 0 := Nat.le_zero.mp (hl ▸ hd)
        simpa only [hd₀, iteratedDeriv_zero, L, ite_eq_left hl] using hLow i hi z
      · simpa only [L, ite_eq_right hl] using hJet l d hd z
    let M (l : ℕ) := (5/2 : ℝ)^l * L l
    have hM (l : ℕ) : 0 ≤ M l := mul_nonneg (by positivity) (hL l)
    have hβJet (l d : ℕ) (hd : d ≤ l) (z : ℝ) (hz : z < 0) :
        ‖iteratedDeriv d (fun t => β i (Real.exp t)) z‖ ≤ M l := by
      have he : Real.exp ((3/2 : ℝ)*z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz.le)
      exact ((mixedLogLift_jets (hr.contDiff_jet i) l (hL l) (hBound l) d hd z).1).trans
        (mul_le_of_le_one_right (hM l) he)
    have hw := (hPrices (β i) (hβMeas i) (hβBound i hi) (hβSmooth i) M hM hβJet x hx N 0).2
      hb hba ha η hη hgap
    simpa [M, L, G] using hw
  have hPair (χ : ℝ → ℝ) (hχ : Measurable χ) {B : ℝ} (hB : ∀ t > 0, |χ t| ≤ B)
      (hSmooth : ContDiffOn ℝ 0 (fun z => χ (Real.exp z)) (Iio 0))
      (z : ℝ) (hz : z ∈ s) (u v : RestSum) :
      ⟪v,(G χ z - G 0 z) u⟫_ℂ =
        Complex.I * (quarticRestWickCut A c χ N u v z - quarticRestWickCut A c 0 N u v z) := by
    obtain ⟨hq,hz₀⟩ := hChart z hz
    simp only [sub_apply, inner_sub_right, G]
    rw [fixedTotalTimedSignedGenerator_pairing A c hCharge χ hχ hB hRatio hRs hR hSmooth
        hq hz₀ N (T χ) (hT χ hχ hB z hz N) (hOrd z hz) u v,
      fixedTotalTimedSignedGenerator_pairing A c hCharge 0 measurable_const hZero hRatio hRs hR
        (hZeroSmooth 0) hq hz₀ N (T 0) (hT 0 measurable_const hZero z hz N) (hOrd z hz) u v,
      fixedTotalTimedQuarticFiniteLogJet_zero A c hCharge χ hχ hSmooth hq hz₀ N u v,
      fixedTotalTimedQuarticFiniteLogJet_zero A c hCharge 0 measurable_const (hZeroSmooth 0)
        hq hz₀ N u v]
    ring
  let U (i : ℕ) := G (β i) x - G 0 x
  let f (i : ℕ) (z : ℝ) : Op₀ := mixedAdjustmentShiftCoeff i (z-x) • U i
  have hValue (z : ℝ) (hz : z ∈ V) : G (γ z) z = G 0 z + ∑ i ∈ Finset.range j, f i z := by
    have hγMeas : Measurable (γ z) := mixedLogLift_measurable (hr.shift_continuous j (z-x))
    have hγSmooth : ContDiffOn ℝ 0 (fun t => γ z (Real.exp t)) (Iio 0) := by
      apply contDiffOn_zero.mpr
      apply Continuous.continuousOn
      simp only [γ, mixedAdjustmentShift, mixedLogLift_exp]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hr.shift_continuous j (z-x))
    have hChange : G (γ z) z - G 0 z = ∑ i ∈ Finset.range j, f i z := by
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_left ℂ
      intro v
      have hShift := quarticRestWickCut_shiftedSum A c (γ z) β
        (fun i => mixedAdjustmentShiftCoeff i (z-x)) j (z-x)
        hγMeas (fun i _ => hβMeas i) (B := max 1 D)
        (fun t ht => ((hGerm z hz).2 t ht).trans (le_max_left _ _))
        (fun i hi t ht => (hβBound i hi t ht).trans (le_max_right _ _))
        (mixedAdjustmentShift_exp r j (z-x)) N u v x
      rw [show x + (z-x) = z by ring] at hShift
      rw [hPair (γ z) hγMeas (hGerm z hz).2 hγSmooth z (hVs hz) u v, hShift, Finset.mul_sum]
      simp only [sum_apply, inner_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change Complex.I * ((mixedAdjustmentShiftCoeff i (z-x) : ℂ) *
        (quarticRestWickCut A c (β i) N u v x - quarticRestWickCut A c 0 N u v x)) =
        ⟪v,((mixedAdjustmentShiftCoeff i (z-x) : ℂ) • U i) u⟫_ℂ
      simp only [smul_apply, inner_smul_right, U]
      rw [  hPair (β i) (hβMeas i) (hβBound i (Finset.mem_range.mp hi)) (hβSmooth i 0) x hx u v]
      ring
    rw [← hChange]
    abel
  have hNear : (fun z => G (γ z) z) =ᶠ[𝓝 y]
      (fun z => G 0 z + ∑ i ∈ Finset.range j, f i z) :=
    (show ∀ᶠ z in 𝓝 y, z ∈ V ∩ s from (hV.inter hs).mem_nhds ⟨hy,hVs hy⟩).mono
      fun z hz => hValue z hz.1
  have hCoeff (i : ℕ) : ContDiff ℝ ∞ (fun z : ℝ => mixedAdjustmentShiftCoeff i (z-x)) :=
    (mixedAdjustmentShiftCoeff_smooth i).comp (contDiff_id.sub contDiff_const)
  have hCoeffAt (i : ℕ) : ContDiffAt ℝ k (fun z : ℝ => mixedAdjustmentShiftCoeff i (z-x)) y :=
    (contDiff_infty.mp (hCoeff i) k).contDiffAt
  have hDiff (i : ℕ) : ContDiffAt ℝ k (f i) y := (hCoeffAt i).smul contDiffAt_const
  have hDiffSum : ContDiffAt ℝ k (fun z => ∑ i ∈ Finset.range j, f i z) y :=
    ContDiffAt.sum (fun i _ => hDiff i)
  have hBase : ContDiffAt ℝ k (G 0) y := (hZeroPrices y (hVs hy) k).1
  refine ⟨(hBase.add hDiffSum).congr_of_eventuallyEq hNear,?_⟩
  intro a b hb hba ha η hη hgap
  change FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
    (iteratedDeriv k (fun z => G (γ z) z) y) (P k η)
  rw [hNear.iteratedDeriv_eq k, iteratedDeriv_fun_add hBase hDiffSum,
    iteratedDeriv_fun_sum (fun i _ => hDiff i)]
  apply timedSignedWeight_add ((hZeroPrices y (hVs hy) k).2 hb hba ha η hη hgap)
  apply timedShiftWeight_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h0 := (hZeroPrices x hx 0).2 hb hba ha η hη hgap
  have hU : FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (U i) (C 0 D η + C 0 0 η) :=
    timedShiftWeight_sub (hβPrices i hi' hb hba ha η hη hgap)
      (by simpa only [iteratedDeriv_zero, Pi.zero_apply, G] using h0)
  dsimp only [f]
  rw [iteratedDeriv_smul_const (hCoeffAt i), iteratedDeriv_comp_sub_const]
  exact timedShiftWeight_smul hU (hEBound i k (y-x) (hGerm y hy).1.le)

end QG.Scalar.Scattering
