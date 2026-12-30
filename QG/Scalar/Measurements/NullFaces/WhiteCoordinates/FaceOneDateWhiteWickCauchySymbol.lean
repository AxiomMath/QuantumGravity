import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyPair
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickExteriorKernel

noncomputable section

open Filter Set QG.Boson QG.ScalarModel
open scoped ContDiff Topology
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Evaporation.TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

open QG.Boson.TensorTests (screenCoordinate contDiffAt_screenCoordinate)
open QG.Scalar.Evaporation.TerminalCottonInverse
open QG.Scalar.Evaporation.TerminalContractedPotentials (inverseWhiteFactor)
open QG.Scalar.Evaporation.TerminalCauchySymbolBounds (Homogeneous homogeneous_mul slotWeight_homogeneous slotDegree)
open QG.Scalar.Evaporation.TerminalOutgoingTensorSymbolRates
open private homogeneous_jet_bound screenCoordinate_scale from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMovingGateHomogeneous
open private slotWeight_contDiffAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open private tensorSurvivingCoefficient_smooth preCottonTensor_eq_scalarWeight
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingTensorSymbolRates

set_option maxHeartbeats 900000

private theorem wick_radial_inverse_le {u r w : ℝ} (hu : 1 ≤ u) (hr : u⁻¹ ≤ r)
    (hr₂ : r ≤ 2) (hw₁ : -5 ≤ w) (hw₂ : w ≤ 1) (n : ℕ) :
    r ^ (w-n) ≤ 2 * u^5 * u^n := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hr₀ : 0 < r := (inv_pos.mpr hu₀).trans_le hr
  have hn : 0 ≤ (n : ℝ) := by positivity
  by_cases h : r ≤ 1
  · calc
      _ ≤ r ^ (-5-n : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr₀ h (by linarith)
      _ ≤ u⁻¹ ^ (-5-n : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hu₀) hr (by linarith)
      _ = u^5 * u^n := by
        rw [Real.inv_rpow hu₀.le, ← Real.rpow_neg hu₀.le,
          show -(-5-(n:ℝ)) = (5:ℝ)+(n:ℝ) by ring, Real.rpow_add hu₀, Real.rpow_natCast]
        norm_num
      _ ≤ _ := by nlinarith [show 0 ≤ u^5*u^n by positivity]
  · calc
      _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)
      _ = r := Real.rpow_one r
      _ ≤ 2 := hr₂
      _ ≤ _ := by
        have hpow : 1 ≤ u^5 * u^n :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hu)
        linarith only [mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 2)]

private theorem wick_inverse_fderiv_le (c : Constants) (i j : Component) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧ ∀ (n : ℕ) {u : ℝ} (k : Space3), 1 ≤ u →
      u⁻¹ ≤ ‖k‖ → ‖k‖ ≤ 2 →
      ContDiffAt ℝ ∞ (whiteWickCauchyInverseEntry c.hbar i j) k ∧
      ‖iteratedFDeriv ℝ n (whiteWickCauchyInverseEntry c.hbar i j) k‖ ≤ D n * u^5 * u^n := by
  let F := whiteWickCauchyInverseEntry c.hbar i j
  let w := if i = sc then (1/2 : ℝ) else -7/2
  have hWhite : ∀ k : Space3, k ≠ 0 → ContDiffAt ℝ ∞ (inverseWhiteFactor c.hbar sc) k :=
    fun _ hk => slotWeight_contDiffAt c.quantum true hk
  have hWhiteH : Homogeneous (1/2 : ℝ) (inverseWhiteFactor c.hbar sc) := by
    have he : inverseWhiteFactor c.hbar sc = fun k => (slotWeight c.hbar true k : ℂ) :=
      funext fun _ => by simp [inverseWhiteFactor]
    rw [he]
    exact slotWeight_homogeneous c.hbar true
  have hPair :
      (∀ k, k ≠ 0 → ContDiffAt ℝ ∞ F k) ∧ Homogeneous w F := by
    rcases i with ⟨a,b⟩ | ⟨⟩
    · have he : F = fun k => inverseWhiteFactor c.hbar sc k * tensorSurvivingCoefficient j a b k := by
        funext k
        exact preCottonTensor_eq_scalarWeight c.hbar (screenCoordinate j k) k a b
      rw [he]
      refine ⟨fun k hk => (hWhite k hk).mul (tensorSurvivingCoefficient_smooth j a b hk), ?_⟩
      have hh := homogeneous_mul hWhiteH (tensorSurvivingCoefficient_homogeneous j a b)
      convert hh using 1
      norm_num [w, sc]
    · have he : F = fun k => inverseWhiteFactor c.hbar sc k * screenCoordinate j k sc := by
        funext k
        exact inverseCotton_sc k _
      rw [he]
      have hScreen : Homogeneous 0 (fun k => screenCoordinate j k sc) := by
        intro r hr k hk
        simpa only [Real.rpow_zero, one_smul] using screenCoordinate_scale j sc k hr.ne' hk
      refine ⟨fun k hk => (hWhite k hk).mul (contDiffAt_screenCoordinate j sc hk), ?_⟩
      simpa [w, sc] using homogeneous_mul hWhiteH hScreen
  choose B hB hJet using fun n => homogeneous_jet_bound hPair.1 hPair.2 n
  refine ⟨fun n => 2 * B n, fun n => mul_nonneg (by norm_num) (hB n), fun n u k hu hk hk₂ => ?_⟩
  have hw : -5 ≤ w ∧ w ≤ 1 := by
    by_cases hi : i = sc <;> norm_num [w, hi]
  have hk₀ : k ≠ 0 := norm_pos_iff.mp
    ((inv_pos.mpr (zero_lt_one.trans_le hu)).trans_le hk)
  refine ⟨hPair.1 k hk₀, (hJet n k hk₀).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (wick_radial_inverse_le hu hk hk₂ hw.1 hw.2 n) (hB n)).trans_eq
    (by ring)

private theorem wick_product_fderiv_le (q : Plane) (n : ℕ) {F G : Plane → ℂ}
    (hF : ContDiffAt ℝ ∞ F q) (hG : ContDiffAt ℝ ∞ G q) {p a b : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) {A B : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j)
    (h₁ : ∀ j, ‖iteratedFDeriv ℝ j F q‖ ≤ A j * a * p^j)
    (h₂ : ∀ j, ‖iteratedFDeriv ℝ j G q‖ ≤ B j * b * p^j) :
    ‖iteratedFDeriv ℝ n (fun z => F z * G z) q‖ ≤ leibnizConstant A B n * (a*b) * p^n := by
  refine (wick_fderiv_mul_le q n hF hG hp (fun j => mul_nonneg (hA j) ha) h₁ h₂).trans_eq ?_
  congr 1
  unfold leibnizConstant
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Simultaneous jets for the literal two-leg Wick symbol after the two inverse
Cauchy entries and an incoming gate. The gate supplies its own smooth
Cartesian budget; the annulus and the losses of both inverse entries follow
from the active dyadic windows of the original symbol. -/
theorem whiteWickCauchyPair_gated_fderiv_le (c : Constants) (cut : ShearCut) (a : Spins 3)
    (i₁ i₂ : Component) {D : ℕ → ℝ} (hD : ∀ j, 0 ≤ D j) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {t P V : ℝ}, 0 < t → 0 ≤ V →
        let S := 2/t
        let U := S * Real.sqrt (Real.log (2+S))
        1 ≤ U → 2*U ≤ P → ∀ (G : Plane → ℂ),
          ContDiff ℝ ∞ G →
          (∀ q, ‖q.1+q.2‖ < t → G q = 0) →
          (∀ n q, ‖iteratedFDeriv ℝ n G q‖ ≤ D n * V * P^n) →
          let M := fun q : Plane =>
            whiteWickCauchyInverseEntry c.hbar i₁ (a 1) q.1 *
            whiteWickCauchyInverseEntry c.hbar i₂ (a 2) q.2 *
              (whiteWickPairSymbol c cut a q.1 q.2 * G q)
          ContDiff ℝ ∞ M ∧ HasCompactSupport M ∧
          ∀ n q, ‖iteratedFDeriv ℝ n M q‖ ≤
            C n * ((U^5 * U^5) * ((S ^ (1/2 : ℝ) * Real.log (2+S))*V)) * P^n := by
  obtain ⟨E, hE, hShear⟩ := oneDate_whiteWick_pair_fderiv_le c cut
  obtain ⟨A, hA, hLeft⟩ := wick_inverse_fderiv_le c i₁ (a 1)
  obtain ⟨B, hB, hRight⟩ := wick_inverse_fderiv_le c i₂ (a 2)
  let AB := leibnizConstant A B
  let ED := leibnizConstant E D
  have hAB := leibnizConstant_nonneg hA hB
  have hED := leibnizConstant_nonneg hE hD
  refine ⟨leibnizConstant AB ED, leibnizConstant_nonneg hAB hED, ?_⟩
  intro t P V ht hV S U hU hP G hG hBelow hGate M
  have hS : 0 < S := div_pos (by norm_num) ht
  have hLog := Real.log_nonneg (show 1 ≤ 2+S by linarith)
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hP₀ : 0 ≤ P := (mul_nonneg (by norm_num) hU₀.le).trans hP
  have hUP : U ≤ P := by linarith
  let Z : Set Plane := {q | t ≤ ‖q.1+q.2‖ ∧
    (U⁻¹ ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 2) ∧ (U⁻¹ ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ 2)}
  have hZ : IsClosed Z :=
    (isClosed_le continuous_const (continuous_fst.add continuous_snd).norm).inter
      (((isClosed_le continuous_const continuous_fst.norm).inter
        (isClosed_le continuous_fst.norm continuous_const)).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const)))
  have hFloor : t / (2 * Real.sqrt (Real.log (2+2/t))) = U⁻¹ := by
    dsimp [U, S]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hSupp : Function.support M ⊆ Z := by
    intro q hq
    have hg : G q ≠ 0 := fun hz => hq (by simp [M, hz])
    have ha : whiteWickPairSymbol c cut a q.1 q.2 ≠ 0 := fun hz => hq (by simp [M, hz])
    have hIn : t ≤ ‖q.1+q.2‖ := le_of_not_gt (fun hz => hg (hBelow q hz))
    have hBand := oneDate_whiteWick_outgoingBand c cut a ht q.1 q.2 hIn ha
    exact ⟨hIn,
      ⟨(hFloor ▸ hBand.1.1).le, hBand.1.2.le⟩,
      ⟨(hFloor ▸ hBand.2.1).le, hBand.2.2.le⟩⟩
  have hComp : HasCompactSupport M := by
    apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset (isClosed_tsupport M)
    intro q hq
    have hqZ := (closure_minimal hSupp hZ) hq
    exact mem_closedBall_zero_iff.mpr (max_le hqZ.2.1.2 hqZ.2.2.2)
  have hAt (n : ℕ) (q : Plane) :
      ContDiffAt ℝ ∞ M q ∧ ‖iteratedFDeriv ℝ n M q‖ ≤
        leibnizConstant AB ED n * ((U^5 * U^5) * ((S^(1/2:ℝ) * Real.log (2+S))*V)) * P^n := by
    by_cases hq : q ∈ Z
    · have hq₁ := hq.2.1
      have hq₂ := hq.2.2
      let F₁ := whiteWickCauchyInverseEntry c.hbar i₁ (a 1)
      let F₂ := whiteWickCauchyInverseEntry c.hbar i₂ (a 2)
      let F := fun w : Plane => whiteWickPairSymbol c cut a w.1 w.2
      let Q₁ := ContinuousLinearMap.fst ℝ Space3 Space3
      let Q₂ := ContinuousLinearMap.snd ℝ Space3 Space3
      have hQ₁ : ‖Q₁‖ ≤ 1 := Q₁.opNorm_le_bound zero_le_one (fun w => by
        rw [one_mul]; exact le_max_left _ _)
      have hQ₂ : ‖Q₂‖ ≤ 1 := Q₂.opNorm_le_bound zero_le_one (fun w => by
        rw [one_mul]; exact le_max_right _ _)
      have ha₁ : ContDiffAt ℝ ∞ (F₁ ∘ Q₁) q :=
        ((hLeft 0 q.1 hU hq₁.1 hq₁.2).1).comp q Q₁.contDiff.contDiffAt
      have ha₂ : ContDiffAt ℝ ∞ (F₂ ∘ Q₂) q :=
        ((hRight 0 q.2 hU hq₂.1 hq₂.2).1).comp q Q₂.contDiff.contDiffAt
      have hAff {f : Space3 → ℂ} {L : Plane →L[ℝ] Space3} (hL : ‖L‖ ≤ 1)
          (hs : ContDiffAt ℝ ∞ f (L q)) (j : ℕ) :
          ‖iteratedFDeriv ℝ j (fun w => f (L w)) q‖ ≤ ‖iteratedFDeriv ℝ j f (L q)‖ := by
        have h := wick_fderiv_affine_le L 0 q j (f := f) (by simpa only [zero_add] using hs)
        simp only [zero_add] at h
        exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))
      have h₁ (j : ℕ) : ‖iteratedFDeriv ℝ j (fun w : Plane => F₁ w.1) q‖ ≤ A j * U^5 * P^j := by
        obtain ⟨hs, hh⟩ := hLeft j q.1 hU hq₁.1 hq₁.2
        exact (hAff hQ₁ hs j).trans (hh.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hU₀.le hUP _) (mul_nonneg (hA j) (pow_nonneg hU₀.le _))))
      have h₂ (j : ℕ) : ‖iteratedFDeriv ℝ j (fun w : Plane => F₂ w.2) q‖ ≤ B j * U^5 * P^j := by
        obtain ⟨hs, hh⟩ := hRight j q.2 hU hq₂.1 hq₂.2
        exact (hAff hQ₂ hs j).trans (hh.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hU₀.le hUP _) (mul_nonneg (hB j) (pow_nonneg hU₀.le _))))
      let W := S^(1/2:ℝ) * Real.log (2+S)
      have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hS.le _) hLog
      have hF : ContDiffAt ℝ ∞ F q := (hShear 0 q a ht hq.1).1
      have hF' (j : ℕ) : ‖iteratedFDeriv ℝ j F q‖ ≤ E j * W * P^j := by
        refine (hShear j q a ht hq.1).2.trans ?_
        change E j * S^(1/2:ℝ) * Real.log (2+S) * (2*U)^j ≤ E j * W * P^j
        rw [mul_assoc (E j) (S^(1/2:ℝ)) (Real.log (2+S))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hP _)
          (mul_nonneg (hE j) hW)
      have hAB' (j : ℕ) := wick_product_fderiv_le q j ha₁ ha₂ hP₀
        (pow_nonneg hU₀.le _) hA h₁ h₂
      have hED' (j : ℕ) := wick_product_fderiv_le q j hF hG.contDiffAt hP₀ hW hE hF'
        (fun l => hGate l q)
      exact ⟨(ha₁.mul ha₂).mul (hF.mul hG.contDiffAt),
        wick_product_fderiv_le q n (ha₁.mul ha₂) (hF.mul hG.contDiffAt) hP₀
          (mul_nonneg (pow_nonneg hU₀.le _) (pow_nonneg hU₀.le _)) hAB hAB' hED'⟩
    · have he : M =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hZ.isOpen_compl.mem_nhds hq] with w hw
        by_contra hn
        exact hw (hSupp hn)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
      have hz : iteratedFDeriv ℝ n M q = 0 := by
        rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
        cases n with
        | zero => ext v; simp
        | succ n => simp
      rw [hz, norm_zero]
      exact mul_nonneg (mul_nonneg (leibnizConstant_nonneg hAB hED _) (by positivity)) (pow_nonneg hP₀ _)
  exact ⟨contDiff_iff_contDiffAt.mpr (fun q => (hAt 0 q).1), hComp, fun n q => (hAt n q).2⟩

end QG.Scalar.Laboratory
