import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedTangentJets
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Rates and homogeneous values of the actual selected ADM tangent. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow

set_option backward.isDefEq.respectTransparency false

open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

namespace RadialValueJets

theorem mono {B G : ℝ} {f : Function3} (h : RadialValueJets B f) (hBG : B ≤ G) :
    RadialValueJets G f :=
  ⟨h.smooth, fun x => (h.value x).trans hBG,
    fun l h₀ hl => ⟨(h.bound l h₀ hl).1, (h.bound l h₀ hl).2.trans hBG⟩⟩

theorem add {B G : ℝ} {f g : Function3} (hf : RadialValueJets B f) (hg : RadialValueJets G g) :
    RadialValueJets (B + G) (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n),
    fun x => (norm_add_le _ _).trans (add_le_add (hf.value x) (hg.value x)), fun l h₀ hl => ?_⟩
  rw [radial_word_add hf.smooth hg.smooth]
  obtain ⟨hfm, hfb⟩ := hf.bound l h₀ hl
  obtain ⟨hgm, hgb⟩ := hg.bound l h₀ hl
  exact ⟨hfm.add hgm, (lpNorm_add_le (g := spatialDerivative g l) hfm (by norm_num)).trans
    (add_le_add hfb hgb)⟩

theorem scale {G : ℝ} {f : Function3} (hf : RadialValueJets G f) (c : ℝ) :
    RadialValueJets (‖c‖ * G) (c • f) := by
  refine ⟨fun n => (hf.smooth n).const_smul c, fun x => ?_, fun l h₀ hl => ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hf.value x) (norm_nonneg _)
  · rw [radial_word_scale]
    obtain ⟨hm, hb⟩ := hf.bound l h₀ hl
    refine ⟨hm.const_smul c, ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end RadialValueJets

private theorem radial_gradient_jet_price {f : Function3} {G : ℝ}
    (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (h : ∀ l : List Axis, 0 < l.length → l.length ≤ 7 →
      MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ G)
    (i : Axis) : RadialRateJets G (partialD f i) := by
  refine ⟨fun n => partialD_smooth (hf (n + 1)) i, fun l hl => ?_⟩
  simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
    h (l ++ [i]) (by simp) (by simp only [List.length_append, List.length_singleton]; omega)

private theorem radial_free_variation_prices :
    ∃ F ≥ (0 : ℝ), ∀ w : Amp, SmoothEnergy w → ∀ i : Component,
      RadialValueJets (F * xNorm 6 w) (position w i) ∧
      (∀ k, RadialRateJets (2 * xNorm 6 w) (partialD (position w i) k)) ∧
      RadialRateJets (2 * xNorm 6 w) (velocity w i) := by
  obtain ⟨F,hF,hEval⟩ := positionDerivativeEvaluation_bound (m := 6) (a := []) (by decide)
  refine ⟨max F 2, zero_le_two.trans (le_max_right _ _), fun w hw i => ?_⟩
  have hQ : ∀ n : ℕ, ContDiff ℝ n (position w i) := position_smooth_order hw i
  have hQ' (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :=
    radial_position_word_l2 (m := 6) l (by omega) hl hw i
  refine ⟨⟨hQ, fun x => ?_, fun l h₀ hl => ?_⟩,
    radial_gradient_jet_price hQ hQ',
    ⟨velocity_smooth_order hw i, fun l hl => radial_velocity_word_l2 l hl hw i⟩⟩
  · rw [← positionEvaluation_eq (by decide : 2 ≤ 6) (hw 6) i x]
    apply ((positionEvaluation 6 i x).le_opNorm _).trans
    exact mul_le_mul ((hEval i x).trans (le_max_left _ _))
      (coordinates_norm_le_xNorm (hw 6)) (norm_nonneg _)
      (zero_le_two.trans (le_max_right _ _))
  · exact ⟨(hQ' l h₀ (by omega)).1, (hQ' l h₀ (by omega)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (xNorm_nonneg _ _))⟩

/-- The actual branch derivative supplies a value estimate and all the
positive $L^2$ words through order seven. Its bound is uniform on compact
date sets and linear in the unnormalized free direction. -/
theorem continuation_selected_auxiliary_variation_prices
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C) :
    ∃ G ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w →
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t+s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      ∀ q : AuxiliarySlot,
        let f := auxiliarySlot (nativeAuxiliaryIncrement v) q
        RadialValueJets (G * xNorm 6 w) f ∧
          ∀ i, RadialRateJets (G * xNorm 6 w) (partialD f i) := by
  obtain ⟨D,hD,hGradient⟩ := continuation_selected_tangent_gradient_jets A hK
  let E := ‖dirichletValue 4‖ * C
  have hE : 0 ≤ E := mul_nonneg (dirichletValue 4).opNorm_nonneg hC
  refine ⟨max E D, hE.trans (le_max_left _ _), fun t ht w hw v hv hV q => ?_⟩
  have hzero (hw₀ : xNorm 6 w = 0) : v = 0 := by
    rw [hw₀, mul_zero] at hv
    exact norm_le_zero_iff.mp hv
  have hs := continuation_selected_tangent_smooth A t w hw v hV q
  have hb (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
      let f := spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ max E D * xNorm 6 w := by
    obtain ⟨hm, hn⟩ := hGradient t ht w hw v hzero hV q l h₀ hl
    exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right (le_max_right E D) (xNorm_nonneg _ _))⟩
  refine ⟨⟨hs, fun x => ?_, fun l h₀ hl => hb l h₀ (by omega)⟩, radial_gradient_jet_price hs hb⟩
  rw [nativeAuxiliaryIncrement_slot]
  exact ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
    (((dirichletValue 4).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm v q).trans hv) (norm_nonneg _)))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (xNorm_nonneg _ _))

/-- Coordinate prices for the actual selected metric, its first spatial jet,
the momentum, and the free matter rates. -/
theorem continuation_selected_variation_prices
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C) :
    ∃ G ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w →
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t+s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      let J := G * xNorm 6 w
      (∀ i j, RadialValueJets J (fun x => radialMetricVariationJet units w v [] x i j)) ∧
      (∀ k i j, RadialRateJets J (fun x => radialMetricVariationJet units w v [k] x i j)) ∧
      (∀ i j, RadialRateJets J (fun x => radialMomentumVariation units w v x i j)) ∧
      RadialRateJets J (velocity w sc) ∧
      (∀ k, RadialRateJets J (partialD (position w sc) k)) := by
  obtain ⟨B,hB,hAux⟩ := continuation_selected_auxiliary_variation_prices A hK hC
  obtain ⟨F,hF,hFree⟩ := radial_free_variation_prices
  let L := B + B + ‖(2 / 3 : ℝ)‖ * (3 * B) + 2 * ‖units.kappa⁻¹‖
  let M := B + ‖units.kappa‖ * max F 2
  refine ⟨L + M + 2, by dsimp [L,M]; positivity, fun t ht w hw v hv hV => ?_⟩
  let N := xNorm 6 w
  have hN : 0 ≤ N := xNorm_nonneg _ _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBoundL : L * N ≤ (L + M + 2) * N :=
    mul_le_mul_of_nonneg_right (by linarith) hN
  have hBoundM : M * N ≤ (L + M + 2) * N :=
    mul_le_mul_of_nonneg_right (by linarith) hN
  have hBound2 : 2 * N ≤ (L + M + 2) * N :=
    mul_le_mul_of_nonneg_right (by linarith) hN
  have hKr (i j : Axis) : ‖kr i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [kr, h]
  have hVA := hAux t ht w hw v hv hV
  have hVF := hFree w hw
  refine ⟨fun i j => ?_, fun k i j => ?_, fun i j => ?_,
    (hVF sc).2.2.mono hBound2, fun k => ((hVF sc).2.1 k).mono hBound2⟩
  · have h := ((hVA (false,none)).1.scale (kr i j)).add
      ((hVF (tt i j)).1.scale units.kappa)
    have he : kr i j • auxiliarySlot (nativeAuxiliaryIncrement v) (false, none) +
        units.kappa • position w (tt i j) =
        (fun x => radialMetricVariationJet units w v [] x i j) := by
      funext x
      simp only [radialMetricVariationJet, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, spatialDerivative, List.foldr_nil]
      change kr i j * (nativeAuxiliaryIncrement v).1.1 x + _ = _
      ring
    rw [he] at h
    refine (h.mono ?_).mono hBoundM
    dsimp only [M, N]
    rw [add_mul]
    exact add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hKr i j) (mul_nonneg hB hN))
      (by rw [mul_assoc]; gcongr; exact le_max_left _ _)
  · have h := (((hVA (false,none)).2 k).scale (kr i j)).add
      (((hVF (tt i j)).2.1 k).scale units.kappa)
    have he : kr i j • partialD (auxiliarySlot (nativeAuxiliaryIncrement v) (false, none)) k +
        units.kappa • partialD (position w (tt i j)) k =
        (fun x => radialMetricVariationJet units w v [k] x i j) := by
      funext x
      simp only [radialMetricVariationJet, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, spatialDerivative, List.foldr_cons, List.foldr_nil]
      change kr i j * partialD (nativeAuxiliaryIncrement v).1.1 k x + _ = _
      ring
    rw [he] at h
    refine (h.mono ?_).mono hBoundM
    dsimp only [M, N]
    rw [add_mul]
    exact add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hKr i j) (mul_nonneg hB hN))
      (by rw [mul_assoc]; gcongr; exact le_max_right _ _)
  · have hDiv := RadialRateJets.sum Finset.univ fun k _ => (hVA (false,some k)).2 k
    let W := fun x => radialMomentumVariation units w v x i j
    have hp := (hVF (tt i j)).2.2.scale units.kappa⁻¹
    have h1 := hp.add ((hVA (false,some j)).2 i)
    have h2 := h1.add ((hVA (false,some i)).2 j)
    have h3 := h2.sub (hDiv.scale ((2 / 3 : ℝ) * kr i j))
    have he : (velocity w (tt i j) |> (units.kappa⁻¹ • ·)) +
          partialD ((nativeAuxiliaryIncrement v).1.2 j) i +
          partialD ((nativeAuxiliaryIncrement v).1.2 i) j -
          ((2 / 3 : ℝ) * kr i j) • divergence (nativeAuxiliaryIncrement v).1.2 = W := by
      funext x
      simp only [W, radialMomentumVariation, Matrix.of_apply, longitudinal, divergence,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    change RadialRateJets _ ((units.kappa⁻¹ • velocity w (tt i j)) +
      partialD ((nativeAuxiliaryIncrement v).1.2 j) i +
      partialD ((nativeAuxiliaryIncrement v).1.2 i) j -
      ((2 / 3 : ℝ) * kr i j) • divergence (nativeAuxiliaryIncrement v).1.2) at h3
    rw [he] at h3
    refine (h3.mono ?_).mono hBoundL
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, norm_mul]
    have h := mul_le_mul_of_nonneg_right (hKr i j) (mul_nonneg (norm_nonneg (2 / 3 : ℝ))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hB hN)))
    dsimp only [L, N]
    nlinarith only [h]

end QG.Scalar.Geometry.Dirichlet
