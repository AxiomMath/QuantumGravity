import QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogSmooth
import QG.Scalar.Scattering.Collision.Mixed.TrialAngularLogJetBounds
import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitLogJetBounds
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalLogProfile
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! One finite-order product estimate for the physical signed dressed exits. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private markedExitMass continuous_markedExitMass from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private physicalRestLogCentre exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal
open private isOpen_dressedExitLogChart exitOperatorRestrictScalars
  from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogSmooth

private abbrev ExitOperator := ExitColumn →L[ℂ] ExitColumn

private theorem iteratedDeriv_eq_prescribed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : IsOpen S) (J : ℕ → ℝ → E) (m : ℕ)
    (hD : ∀ k < m, ∀ x ∈ S, HasDerivAt (J k) (J (k+1) x) x) :
    ∀ k ≤ m, ∀ x ∈ S, iteratedDeriv k (J 0) x = J k x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk x hx
    have hN : iteratedDeriv k (J 0) =ᶠ[𝓝 x] J k :=
      (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => ih (by omega) y hy
    rw [iteratedDeriv_succ, hN.deriv_eq]
    exact (hD k hk x hx).deriv

private theorem exists_exp_deriv_bound {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (m : ℕ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ k ≤ m, ∀ z : 𝔸, ‖z‖ < ε →
      ‖iteratedFDeriv ℝ k (exp : 𝔸 → 𝔸) z‖ ≤ C := by
  have hexp (n : ℕ) : ContDiff ℝ n (exp : 𝔸 → 𝔸) :=
    (show AnalyticOnNhd ℝ (exp : 𝔸 → 𝔸) univ from fun z _ => exp_analytic z).contDiff
  have hOne (k : ℕ) : ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ z : 𝔸, ‖z‖ < ε →
      ‖iteratedFDeriv ℝ k (exp : 𝔸 → 𝔸) z‖ ≤ C := by
    let g := iteratedFDeriv ℝ k (exp : 𝔸 → 𝔸)
    have hc : Continuous g := (hexp k).continuous_iteratedFDeriv le_rfl
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp
      (hc.norm.continuousAt.eventually (Iio_mem_nhds (lt_add_one ‖g 0‖)))
    refine ⟨ε,hε,‖g 0‖+1,add_nonneg (norm_nonneg _) zero_le_one,?_⟩
    intro z hz
    have hZ : z ∈ Metric.ball 0 ε := by rwa [Metric.mem_ball, dist_zero_right]
    have hLt : ‖g z‖ < ‖g 0‖+1 := hBall hZ
    exact hLt.le
  induction m with
  | zero =>
    obtain ⟨ε,hε,C,hC,h⟩ := hOne 0
    refine ⟨ε,hε,C,hC,?_⟩
    intro k hk
    have hZero := Nat.eq_zero_of_le_zero hk
    subst k
    exact h
  | succ m ih =>
    obtain ⟨ε,hε,C,hC,h⟩ := ih
    obtain ⟨δ,hδ,D,hD,h'⟩ := hOne (m+1)
    refine ⟨min ε δ,lt_min hε hδ,max C D,hC.trans (le_max_left _ _),?_⟩
    intro k hk z hz
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact (h' z (hz.trans_le (min_le_right _ _))).trans (le_max_right _ _)
    · exact (h k (Nat.lt_succ_iff.mp hk) z (hz.trans_le (min_le_left _ _))).trans (le_max_left _ _)

private theorem norm_iteratedDeriv_exp_of_prescribed {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {S : Set ℝ} (hS : IsOpen S) (m : ℕ) (V : ℕ → ℝ → 𝔸)
    (hV : ContDiffOn ℝ m (V 0) S)
    (hVD : ∀ k < m, ∀ x ∈ S, HasDerivAt (V k) (V (k+1) x) x)
    {ε F : ℝ} (hε : 0 < ε)
    (hF : ∀ k ≤ m, ∀ z : 𝔸, ‖z‖ < ε →
      ‖iteratedFDeriv ℝ k (exp : 𝔸 → 𝔸) z‖ ≤ F)
    (hSmall : ∀ k ≤ m, ∀ x ∈ S, ‖V k x‖ ≤ min (ε/2) 1)
    {n : ℕ} (hn : n ≤ m) (x : ℝ) (hx : x ∈ S) :
    ‖iteratedDeriv n (fun y => exp (V 0 y)) x‖ ≤ (n.factorial : ℝ) * F := by
  have hexp : ContDiff ℝ m (exp : 𝔸 → 𝔸) :=
    (show AnalyticOnNhd ℝ (exp : 𝔸 → 𝔸) univ from fun z _ => exp_analytic z).contDiff
  have hBound (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k (exp : 𝔸 → 𝔸) (V 0 x)‖ ≤ F :=
    hF k (hk.trans hn) _ ((hSmall 0 (Nat.zero_le _) x hx).trans_lt
      ((min_le_left _ _).trans_lt (by linarith)))
  have hInner (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k (V 0) S x‖ ≤ (1 : ℝ)^k := by
    rw [iteratedFDerivWithin_of_isOpen k hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_prescribed hS V m hVD k (hk.trans hn) x hx, one_pow]
    exact (hSmall k (hk.trans hn) x hx).trans (min_le_right _ _)
  have h := norm_iteratedFDerivWithin_comp_le hexp.contDiffOn hV
    (by exact_mod_cast hn) uniqueDiffOn_univ hS.uniqueDiffOn (mapsTo_univ _ _) hx
    (by simpa only [iteratedFDerivWithin_univ] using hBound) hInner
  rw [iteratedFDerivWithin_of_isOpen n hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one] at h
  exact h

private theorem exists_norm_iteratedDeriv_signedAngularExp (m : ℕ) :
    ∃ ε > (0 : ℝ), ∃ F ≥ (0 : ℝ),
      ∀ {S : Set ℝ} (_ : IsOpen S) (J : ℕ → ℝ → ExitOperator), ContDiffOn ℝ m (J 0) S →
        (∀ k < m, ∀ x ∈ S, HasDerivAt (J k) (J (k+1) x) x) →
        (∀ k ≤ m, ∀ x ∈ S, ‖J k x‖ ≤ min (ε/2) 1) →
        ∀ (s : ℝ), |s| ≤ 1 → ∀ n ≤ m, ∀ x ∈ S,
          ‖iteratedDeriv n (fun y => exp (s • (Complex.I • J 0 y))) x‖ ≤ (n.factorial : ℝ) * F := by
  obtain ⟨ε,hε,F,hF,hExp⟩ := exists_exp_deriv_bound (𝔸 := ExitOperator) m
  refine ⟨ε,hε,F,hF,?_⟩
  intro S hS J hJ hD hSmall s hs n hn x hx
  let L : ExitOperator →L[ℝ] ExitOperator :=
    (((s : ℂ) • (Complex.I • ContinuousLinearMap.id ℂ ExitOperator))).restrictScalars ℝ
  let V (k : ℕ) (y : ℝ) := L (J k y)
  have hV : ContDiffOn ℝ m (V 0) S := L.contDiff.comp_contDiffOn hJ
  have hVD : ∀ k < m, ∀ y ∈ S, HasDerivAt (V k) (V (k+1) y) y :=
    fun k hk y hy => L.hasFDerivAt.comp_hasDerivAt y (hD k hk y hy)
  have hNorm (k : ℕ) (hk : k ≤ m) (y : ℝ) (hy : y ∈ S) : ‖V k y‖ ≤ min (ε/2) 1 := by
    change ‖(s : ℂ) • (Complex.I • J k y)‖ ≤ _
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by rwa [Real.norm_eq_abs])).trans (hSmall k hk y hy)
  exact norm_iteratedDeriv_exp_of_prescribed hS m V hV hVD hε hExp hNorm hn x hx

private theorem norm_iteratedDeriv_signedExit_product {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {S : Set ℝ} (hS : IsOpen S)
    (m : ℕ) (U : ℝ → E →L[ℂ] E) (J : ℝ → E)
    (hU : ContDiffOn ℝ m U S) (hJ : ContDiffOn ℝ m J S)
    (x : ℝ) (hx : x ∈ S) {n : ℕ} (hn : n ≤ m) {F P : ℝ} (hF : 0 ≤ F) (_hP : 0 ≤ P)
    (hUj : ∀ k ≤ n, ‖iteratedDeriv k U x‖ ≤ F) (hJj : ∀ k ≤ n, ‖iteratedDeriv k J x‖ ≤ P) :
    ‖iteratedDeriv n (fun y => U y (J y)) x‖ ≤ (2 : ℝ)^n * F * P := by
  let Res : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) := exitOperatorRestrictScalars
  have hRes : ‖Res‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    change ‖u.restrictScalars ℝ‖ ≤ 1 * ‖u‖
    rw [ContinuousLinearMap.norm_restrictScalars, one_mul]
  have hReal : ContDiffOn ℝ m (Res ∘ U) S := Res.contDiff.comp_contDiffOn hU
  have hJu (k : ℕ) (hk : k ≤ n) : ‖iteratedFDerivWithin ℝ k J S x‖ ≤ P := by
    rw [iteratedFDerivWithin_of_isOpen k hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hJj k hk
  have hUu (k : ℕ) (hk : k ≤ n) : ‖iteratedFDerivWithin ℝ k (Res ∘ U) S x‖ ≤ F := by
    refine (Res.norm_iteratedFDerivWithin_comp_left (hU x hx) hS.uniqueDiffOn hx
      (by exact_mod_cast hk.trans hn)).trans ?_
    rw [iteratedFDerivWithin_of_isOpen k hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hRes).trans (hUj k hk)
  have h := norm_iteratedFDerivWithin_clm_apply hReal hJ hS.uniqueDiffOn hx (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen n hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * F * P := by
      apply Finset.sum_le_sum
      intro k hk
      gcongr
      · exact hUu k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      · exact hJu (n-k) (Nat.sub_le _ _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num

private theorem markedExitMass_cubic_logPrice (c : Constants) (b : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ x, markedExitMass c x < 1 →
      markedExitMass c x ^ 3 * (1 + Real.log (1 / markedExitMass c x))^b ≤
        M * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
  let k := c.vertex * Real.exp (-(Real.log (c.G / c.hbar)/2))
  have hk : 0 < k := mul_pos (vertex_pos c) (Real.exp_pos _)
  have he (x : ℝ) : markedExitMass c x = k * Real.exp (x/2) := by
    rw [markedExitMass, logMassOfLogCollision, sub_eq_add_neg, add_comm, Real.exp_add]
    exact (mul_assoc _ _ _).symm
  refine ⟨k^3 * (1+|Real.log k|)^b,by positivity,?_⟩
  intro x hx
  have hz : 0 < markedExitMass c x := by rw [he]; positivity
  have hL : 0 ≤ 1+Real.log (1 / markedExitMass c x) :=
    zero_le_one.trans (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hz).2 hx.le)))
  have hl : 1+Real.log (1 / markedExitMass c x) ≤ (1+|Real.log k|)*(1+|x|) := by
    rw [he, one_div, Real.log_inv, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
    nlinarith [neg_le_abs (Real.log k), neg_le_abs x, abs_nonneg x, mul_nonneg (abs_nonneg (Real.log k)) (abs_nonneg x)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hl _) (pow_nonneg hz.le _)).trans_eq ?_
  rw [he, mul_pow k, ← Real.exp_nat_mul, mul_pow (1+|Real.log k|),
    show (3 : ℕ) * (x / 2) = (3/2 : ℝ)*x by norm_num; ring]
  ring

/-- A bounded finite jet of the normalized Picard profile supplies the
small linear profile coefficient used by the angular operator estimate. -/
theorem exists_mixedAdjustmentDressingCoefficient_bound {T : ℝ} (r : MixedAdjustmentTrial T)
    (m : ℕ) (hr : ContDiff ℝ m (mixedAdjustmentLogProfile r))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ≤ m, ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ B) :
    ContDiff ℝ m (fun x => mixedAdjustmentProfile r (Real.exp x)) ∧
      ∃ C ≥ (0 : ℝ), ∀ j ≤ m, ∀ x, x < 0 →
        ‖iteratedDeriv j (fun y => Real.exp y * mixedAdjustmentProfile r (Real.exp y)) x‖ ≤
          C * Real.exp x := by
  refine ⟨(exists_mixedAdjustmentPhysicalLogJet_bound r m hr hB h).1,
    B * (7/2 : ℝ)^m,by positivity,?_⟩
  intro j hj x hx
  have he : (fun y => Real.exp y * mixedAdjustmentProfile r (Real.exp y)) =
      fun y => Real.exp ((5/2 : ℝ)*y) * mixedAdjustmentLogProfile r y := by
    have hp := congrFun (mixedAdjustmentProfile_comp_exp_eq r)
    funext y
    rw [hp y, ← mul_assoc, ← Real.exp_add, show y + (3/2 : ℝ) * y = (5/2)*y by ring]
  rw [he]
  have hE : ContDiff ℝ m (fun y => Real.exp ((5/2 : ℝ)*y)) := by fun_prop
  have hj' : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
  rw [iteratedDeriv_fun_mul (hE.of_le hj').contDiffAt (hr.of_le hj').contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ((5/2 : ℝ)^i * Real.exp ((5/2 : ℝ)*x)) * B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show iteratedDeriv i (fun y => Real.exp ((5/2 : ℝ)*y)) x =
          (5/2 : ℝ)^i * Real.exp ((5/2 : ℝ)*x) from congrFun (iteratedDeriv_exp_const_mul i _) x]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ (5/2 : ℝ)^i * Real.exp ((5/2 : ℝ)*x))]
      exact mul_le_mul_of_nonneg_left (h _ (by omega) x) (by positivity)
    _ = (B * (7/2 : ℝ)^j) * Real.exp ((5/2 : ℝ)*x) := by
      have hBin := add_pow (5/2 : ℝ) 1 j
      simp only [one_pow, mul_one] at hBin
      rw [show (7/2 : ℝ) = (5/2 : ℝ) + 1 by norm_num, hBin, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hB)
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)

private theorem contDiffOn_timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {S : Set ℝ} {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ m F (Prod.fst ⁻¹' S)) (s : ℝ) :
    ContDiffOn ℝ m (fun y => F (y,s)) S := by
  let f (y : ℝ) : ℝ × ℝ := (y,s)
  have hf : ContDiffOn ℝ m f S := (contDiff_id.prodMk contDiff_const).contDiffOn
  exact hF.comp hf (fun _ hy => hy)

set_option maxHeartbeats 800000 in
/-- Every prescribed finite log jet of the exact signed dressed exit on
the weighted column costs the physical factor exp(3x/2), times a power
of the logarithm. The estimate covers either endpoint of the original
time triangle and any fixed nonnegative occupation weight. -/
theorem exists_exact_dressedPhysicalExit_logJet_bound (A₀ : CollisionData) (m : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants), OrderedChargeEquation c A →
        ∀ (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)),
          ContDiff ℝ m (fun y => β (Real.exp y)) →
        ∀ B ≥ (0 : ℝ), (∀ k ≤ m, ∀ x, x < 0 →
          ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) →
        ∃ a ∈ Ioc (0 : ℝ) 1, ∀ (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
          ∃ (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)) (C : ℝ), 0 ≤ C ∧ ∃ b : ℕ,
          let S := {x | Real.exp x < a ∧ markedExitMass c x < 1}
          let J := weightedPhysicalExitLogJet A c α hA hR
          let U := signedPhysicalAngularDressing A c β hβ
          (∀ x ∈ S, ∀ s, (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
            fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s) ∧
          ∀ j ≤ m, ∀ x ∈ S, ∀ s : ℝ, |s| ≤ 1 →
            ‖iteratedDeriv j (fun y => U y s (J 0 y)) x‖ ≤
              C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b ∧
            ‖iteratedDeriv j (fun y => fixedTotalDressedPhysicalMixedColumn A c β hβ
                (physicalRestLogCentre c y) s) x‖ ≤
              C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
  obtain ⟨Q,_,hQp,hQc,h⟩ := exists_exact_dressedPhysicalExit_contDiff A₀ m cap hcap
  obtain ⟨R,hRa,hRp,hRc,hBare⟩ := exists_weightedPhysicalExitLogJet_cubic_through A₀ m Q hQp
  obtain ⟨ε,hε,F,hF,hExp⟩ := exists_norm_iteratedDeriv_signedAngularExp m
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (hQc d),?_⟩
  intro A hχ hR c hCharge β hβ hβLog B hB hProfile
  obtain ⟨a₀,ha₀,hDress⟩ := h A hχ (fun d => (hR d).trans (hRc d)) c hCharge β hβ hβLog
  obtain ⟨a₁,ha₁,K,hZero,hKD,hSmall,hK⟩ :=
    exists_trialAngularOperatorLogJets_small A c hCharge β hβ m hβLog
      hB (lt_min (half_pos hε) zero_lt_one) hProfile
  let a := min a₀ a₁
  refine ⟨a,⟨lt_min ha₀.1 ha₁.1,(min_le_left _ _).trans ha₀.2⟩,?_⟩
  intro α hα hA
  obtain ⟨hCut,hJ,hDecode,hU,hWeighted,_⟩ := hDress α hα hA
  obtain ⟨D,hD,b,hCubic⟩ := hBare A hχ hR c α hα hA hCut
  obtain ⟨M,hM,hPrice⟩ := markedExitMass_cubic_logPrice c b
  refine ⟨hCut,(2 : ℝ)^m * ((m.factorial : ℝ)*F) * (D*M),by positivity,b,?_⟩
  intro S J U
  have hS := isOpen_dressedExitLogChart c a
  have hS₀ : S ⊆ {x | Real.exp x < a₀ ∧ markedExitMass c x < 1} :=
    fun x hx => ⟨hx.1.trans_le (min_le_left _ _),hx.2⟩
  have hS₁ : S ⊆ {x | Real.exp x < a₁} := fun x hx => hx.1.trans_le (min_le_right _ _)
  have hJet : ∀ k ≤ m, ∀ x ∈ S, HasDerivAt (J k) (J (k+1) x) x :=
    fun k hk x hx => hJ k hk x (hS₀ hx)
  have hJ₀ : ContDiffOn ℝ m (J 0) S :=
    contDiffOn_of_prescribed_logJets hS J m (fun k hk x hx =>
      (hJet k hk x hx).continuousAt.continuousWithinAt) (fun k hk => hJet k hk.le)
  let V (k : ℕ) (x : ℝ) := (K k x).columnOperator (H := RestHilbert.E) angularPhase
  have hV : ContDiffOn ℝ m (V 0) S := hK.mono hS₁
  have hVD : ∀ k < m, ∀ x ∈ S, HasDerivAt (V k) (V (k+1) x) x :=
    fun k hk x hx => hKD k hk x (hS₁ hx)
  have hVS : ∀ k ≤ m, ∀ x ∈ S, ‖V k x‖ ≤ min (ε/2) 1 :=
    fun k hk x hx => hSmall k hk x (hS₁ hx)
  refine ⟨fun x hx => hDecode x (hS₀ hx),?_⟩
  intro j hj x hx s hs
  have hAtTime : ContDiffOn ℝ m (fun y => U y s) S := (contDiffOn_timeSlice hU s).mono hS₀
  have hUJ (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (fun y => U y s) x‖ ≤ (m.factorial : ℝ) * F := by
    have he : (fun y => U y s) = fun y => exp (s • (Complex.I • V 0 y)) := by
      funext y
      simp only [U,V,hZero,signedPhysicalAngularDressing]
    rw [he]
    exact (hExp hS V hV hVD hVS s hs k (hk.trans hj) x hx).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (hk.trans hj)) hF)
  let P := (D*M)*Real.exp ((3/2 : ℝ)*x)*(1+|x|)^b
  have hJP (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (J 0) x‖ ≤ P := by
    rw [iteratedDeriv_eq_prescribed hS J m (fun i hi => hJet i hi.le) k (hk.trans hj) x hx]
    exact (hCubic k (hk.trans hj) x hx.2).trans (by
      rw [mul_assoc D, show P = D * (M * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b) by dsimp [P]; ring]
      exact mul_le_mul_of_nonneg_left (hPrice x hx.2) hD)
  have hPaid : ‖iteratedDeriv j (fun y => U y s (J 0 y)) x‖ ≤
      (2 : ℝ)^m * ((m.factorial : ℝ)*F) * (D*M) * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
    refine (norm_iteratedDeriv_signedExit_product hS m _ (J 0)
      hAtTime hJ₀ x hx hj (by positivity) (by dsimp [P]; positivity) hUJ hJP).trans ?_
    calc
      _ ≤ (2 : ℝ)^m * ((m.factorial : ℝ)*F) * P := by
        gcongr
        norm_num
      _ = _ := by dsimp [P]; ring
  refine ⟨hPaid,?_⟩
  let f (y : ℝ) := U y s (J 0 y)
  let g (y : ℝ) := fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c y) s
  let E := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα
  let dec : ExitColumn →L[ℝ] ExitColumn := (E.compLpL 2 angularPhase).restrictScalars ℝ
  have hDec : ‖dec‖ ≤ 1 := by
    rw [show dec = (E.compLpL 2 angularPhase).restrictScalars ℝ from rfl,
      ContinuousLinearMap.norm_restrictScalars]
    refine (ContinuousLinearMap.norm_compLpL_le E).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_)
    simpa only [one_mul] using norm_fixedTotalWeightDecode_apply_le α hα u
  have hf : ContDiffOn ℝ m f S := (contDiffOn_timeSlice hWeighted s).mono hS₀
  have he : g =ᶠ[𝓝 x] dec ∘ f :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => (hDecode y (hS₀ hy) s).symm
  have he' := (he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  have hNorm := dec.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hS.mem_nhds hx))
    (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ m)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hNorm
  change ‖iteratedDeriv j g x‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, he', norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hNorm.trans ((mul_le_of_le_one_left (norm_nonneg _) hDec).trans hPaid)

end QG.Scalar.Scattering
