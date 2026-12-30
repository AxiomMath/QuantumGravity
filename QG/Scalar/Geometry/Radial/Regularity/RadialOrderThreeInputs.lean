import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossInputs
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarJetRays
import QG.Scalar.Geometry.ForwardRates.ForwardThreeSelectedTangent
import QG.Scalar.Geometry.ForwardRates.ForwardSecondOrderTwoTangent
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress
import QG.Scalar.Geometry.Radial.Regularity.RadialHighSourceAlgebra

/-! Compact-date coefficient and tangent inputs at the same order as the prescribed energy norm. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientRay RateRay CoefficientJets RateJets ValueJets coefficient_det negative_power_jet_price)
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open QG.Canonical.BH.RegularFlow
open private compact_profile_spatial_decay profile_smooth bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private centre_word_price tt_gradient_ray from QG.Scalar.Geometry.Radial.Regularity.RadialNoLossInputs
export HighScalar.NoLoss (free_scalar_profile_ray frozen_negative_power)

open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

abbrev weight (m : ℕ) (r : SelectedScalarDirection A K C) : ℝ := xNorm m r.w

theorem weight_nonneg (m : ℕ) (r : SelectedScalarDirection A K C) : 0 ≤ weight m r :=
  xNorm_nonneg _ _

theorem restrict_base_rate {ι : Type*} {m n : ℕ} {f : ScalarRay ι} (hmn : m ≤ n)
    (h : HighScalar.BaseRate n f) : HighScalar.BaseRate m f := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun a => ⟨⟨(h a).1.smooth,fun l hl => (h a).1.bound l (hl.trans hmn)⟩,
    ⟨(h a).2.smooth,fun l hl => (h a).2.bound l (hl.trans hmn)⟩⟩⟩

private theorem selected_tangent_relative_jets (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t + s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      ∀ q : AuxiliarySlot,
        let f := auxiliarySlot (nativeAuxiliaryIncrement v) q
        (∀ x, ‖f x‖ ≤ D * xNorm m w) ∧
        ∀ l : List Axis, 0 < l.length → l.length ≤ m + 1 →
          MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ D * xNorm m w := by
  rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
  · exact continuation_selected_tangent_orderTwo_jets A hK
  · exact continuation_selected_tangent_orderThree_jets A hK

private theorem aux_variation_prices (hK : IsCompact K) (_hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ G ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (q : AuxiliarySlot),
      let f := auxiliarySlot (nativeAuxiliaryIncrement r.v) q
      ValueJets m (G * weight m r) f ∧ ∀ i, RateJets m (G * weight m r) (partialD f i) := by
  obtain ⟨D,hD,hJets⟩ := selected_tangent_relative_jets (A := A) hK hm
  refine ⟨D,hD,fun r q => ?_⟩
  have hV := fun q x => r.jet q [] (by simp) x
  have hs := continuation_selected_tangent_smooth A r.t r.w r.hw r.v hV q
  obtain ⟨hValue,hGrad⟩ := hJets r.t r.ht r.w r.hw r.v hV q
  exact ⟨⟨hs,hValue,fun l h₀ hl => hGrad l h₀ (hl.trans (Nat.le_succ _))⟩,
    fun i => ⟨spatial_smooth hs [i], fun l hl => by
      simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
        using hGrad (l ++ [i]) (by simp) (by simp only [List.length_append, List.length_singleton]; omega)⟩⟩

theorem aux_value_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (q : AuxiliarySlot) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s => auxiliarySlot (r.aux s) q) := by
  obtain ⟨B,hB,hCentre⟩ := centre_word_price (A := A) hK m
  obtain ⟨G,hG,hVar⟩ := aux_variation_prices (A := A) hK hC hm
  refine ⟨max B G, hB.trans (le_max_left _ _), fun r => auxiliarySlot (nativeAuxiliaryIncrement r.v) q,
    fun r => ⟨r.jet q [] (by simp), ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [] (by simp)).1).mono (le_max_left _ _)
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [] (by simp)).2.1).mono (le_max_left _ _)
  · exact (hVar r q).1.mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg m r))

theorem aux_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3)
    (q : AuxiliarySlot) (i : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s => partialD (auxiliarySlot (r.aux s) q) i) := by
  obtain ⟨B,hB,hCentre⟩ := centre_word_price (A := A) hK m
  obtain ⟨G,hG,hVar⟩ := aux_variation_prices (A := A) hK hC hm
  refine ⟨max B G, hB.trans (le_max_left _ _), fun r => partialD (auxiliarySlot (nativeAuxiliaryIncrement r.v) q) i,
    fun r => ⟨r.jet q [i] (by simp), ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [i] (by simp)).1).mono (le_max_left _ _)
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [i] (by simp)).2.2 (by simp)).mono (le_max_left _ _)
  · exact ((hVar r q).2 i).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg m r))

private theorem tt_position_ray {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s => position (r.free s) (tt i j)) := by
  obtain ⟨F,hF,h⟩ := positionDerivativeEvaluation_bound (m := m) (a := []) hm.1
  obtain ⟨Z,hZ,_,h0⟩ := CoefficientRay.const (ι := SelectedScalarDirection A K C)
    (m := m) (N := weight m) (weight_nonneg m) 0
  let B := max (max F Z) 2
  have h₂ : 2 ≤ B := le_max_right _ _
  have hZ' : Z ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B, hZ.trans hZ', fun r => position r.w (tt i j), fun r => ⟨
    r.free_position_word (tt i j) [], ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1]
    exact (h0 r).2.1.mono hZ'
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1]
    exact (h0 r).2.2.1.mono hZ'
  · refine ⟨position_smooth_order r.hw _, fun x => ?_, fun l h₀ hl => ?_⟩
    · change ‖position r.w (tt i j) x‖ ≤ B * weight m r
      rw [← positionEvaluation_eq hm.1 (r.hw m) (tt i j) x]
      exact ((positionEvaluation m (tt i j) x).le_opNorm _).trans
        (mul_le_mul ((h (tt i j) x).trans ((le_max_left _ _).trans (le_max_left _ _)))
          (coordinates_norm_le_xNorm (r.hw m)) (norm_nonneg _) (zero_le_two.trans h₂))
    · obtain ⟨h,hb⟩ := radial_position_word_l2 (m := m) l (by omega) (by omega) r.hw (tt i j)
      exact ⟨h,hb.trans (mul_le_mul_of_nonneg_right h₂ (weight_nonneg m r))⟩

theorem metric_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => r.metric s x i j) := by
  have hu := aux_value_ray (A := A) hK hC hm (false,none)
  have h := ((CoefficientRay.const (weight_nonneg m) 1).add hu).scale (kr i j)
  apply (h.add ((tt_position_ray hm i j).scale units.kappa)).eventuallyEq
  exact fun r x => Filter.Eventually.of_forall fun s => by
    change kr i j * (1 + (r.aux s).1.1 x) + units.kappa * position (r.free s) (tt i j) x =
      (1 + (r.aux s).1.1 x) * kr i j + units.kappa * position (r.free s) (tt i j) x
    ring

theorem metric_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3)
    (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => matD (r.metric s) k x i j) := by
  have h := ((aux_gradient_ray (A := A) hK hC hm (false,none) k).scale (kr i j)).add
    ((tt_gradient_ray m i j k).scale units.kappa)
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (congrFun (r.metric_word_of_pos s [k] (by simp)
    (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x).symm

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
