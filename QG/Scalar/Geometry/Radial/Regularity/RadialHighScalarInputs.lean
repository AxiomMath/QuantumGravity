import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarJetRays
import QG.Scalar.Geometry.Radial.Regularity.RadialHighSelectedTangentJets

/-! Compact-date coefficient and tangent inputs for the literal scalar rows. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_free_variation_prices from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedVariationPrice
open private compact_profile_spatial_decay profile_smooth bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

abbrev weight (m : ℕ) (r : SelectedScalarDirection A K C) : ℝ := xNorm (m+1) r.w

theorem weight_nonneg (m : ℕ) (r : SelectedScalarDirection A K C) : 0 ≤ weight m r :=
  xNorm_nonneg _ _

private theorem weight_order {m : ℕ} (hm : 6 ≤ m) (r : SelectedScalarDirection A K C) :
    xNorm 6 r.w ≤ weight m r := (lower_X (hm.trans m.le_succ) (r.hw (m+1))).2

private theorem centre_word_price (hK : IsCompact K) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 1 →
      let f := spatialDerivative (auxiliarySlot (A.a t) q) l
      CoefficientJets m B f ∧ ValueJets m B f ∧
        (0 < l.length → RateJets m B f) := by
  obtain ⟨B, hB, h⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK (m+1)
  refine ⟨B, hB, fun t ht q l hl => ?_⟩
  let f := spatialDerivative (auxiliarySlot (A.a t) q) l
  have hf : ∀ n : ℕ, ContDiff ℝ n f :=
    spatial_smooth (((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1) l
  have hb (a : List Axis) (ha : a.length ≤ m) :
      (∀ x, ‖spatialDerivative f a x‖ ≤ B) ∧
        (0 < (a ++ l).length → MemLp (spatialDerivative f a) 2 volume ∧
          lpNorm (spatialDerivative f a) 2 volume ≤ B) := by
    rw [show spatialDerivative f a = spatialDerivative (auxiliarySlot (A.a t) q) (a ++ l) from
      spatialDerivative_append_word _ _ _]
    have h := h t ht q (a ++ l) (by simp only [List.length_append]; omega)
    exact ⟨h.1, fun hp => (h.2.2 hp).1⟩
  exact ⟨⟨hf, fun a ha => (hb a ha).1⟩,
    ⟨hf,(hb [] (by simp)).1, fun a ha hb' => (hb a hb').2 (by simp; omega)⟩,
    fun hp => ⟨hf, fun a ha => (hb a ha).2 (by simp; omega)⟩⟩

private theorem aux_variation_prices (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    ∃ G ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (q : AuxiliarySlot),
      let f := auxiliarySlot (nativeAuxiliaryIncrement r.v) q
      ValueJets m (G * weight m r) f ∧ ∀ i, RateJets m (G * weight m r) (partialD f i) := by
  obtain ⟨D,hD,hGradient⟩ := continuation_selected_tangent_high_gradient_jets A hK m hm
  let E := ‖dirichletValue 4‖ * C
  have hE : 0 ≤ E := mul_nonneg (dirichletValue 4).opNorm_nonneg hC
  refine ⟨max E D, hE.trans (le_max_left _ _), fun r q => ?_⟩
  have hV := fun q x => r.jet q [] (by simp) x
  have hs := continuation_selected_tangent_smooth A r.t r.w r.hw r.v hV q
  have hb (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ m+1) :
      let f := spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement r.v) q) l
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ max E D * weight m r := by
    obtain ⟨hf, hn⟩ := hGradient r.t r.ht r.w r.hw r.v hV q l h₀ hl
    exact ⟨hf, hn.trans (mul_le_mul (le_max_right E D)
      (lower_X m.le_succ (r.hw (m+1))).2 (xNorm_nonneg _ _) (hE.trans (le_max_left _ _)))⟩
  refine ⟨⟨hs, fun x => ?_, fun l h₀ hl => hb l h₀ (hl.trans m.le_succ)⟩, fun i => ?_⟩
  · rw [nativeAuxiliaryIncrement_slot]
    exact ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      (((dirichletValue 4).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm r.v q).trans r.hv) (norm_nonneg _)))).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul (le_max_left _ _) (weight_order hm r)
          (xNorm_nonneg _ _) (hE.trans (le_max_left _ _)))
  · exact ⟨spatial_smooth hs [i], fun l hl => by
      simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
        using hb (l ++ [i]) (by simp) (by simpa using hl)⟩

theorem aux_value_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (q : AuxiliarySlot) :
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

theorem aux_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m)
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

private theorem slice_profile_l2 {m : ℕ} {w : Amp} (hw : SmoothEnergy w) (q : Option Axis)
    (l : List Axis) (hl : l.length ≤ m) :
    MemLp (spatialDerivative (sliceProfile w q) l) 2 volume ∧
      lpNorm (spatialDerivative (sliceProfile w q) l) 2 volume ≤ 2 * xNorm m w := by
  cases q with
  | none => exact radial_velocity_word_l2 l hl hw sc
  | some i =>
    simpa only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      radial_position_word_l2 (m := m) (l ++ [i]) (by simp) (by simpa using hl) hw sc

theorem free_scalar_profile_ray (hK : IsCompact K) (m : ℕ) (q : Option Axis)
    (l : List Axis) (hl : l.length ≤ 1) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => spatialDerivative (sliceProfile (r.free s) q) l) := by
  choose D hD hDecay using fun n => compact_profile_spatial_decay A hK n
  obtain ⟨E,hE,hNorm⟩ := continuation_compact_xNorm_bound A hK (m+1)
  let B := ∑ n ∈ Finset.range (m+2), D n
  let F := max B (max (2*E) 2)
  have h₂ : 2 ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨F, (by norm_num : 0 ≤ (2 : ℝ)).trans h₂, fun r => spatialDerivative (sliceProfile r.w q) l,
    fun r => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · cases q with
    | none => exact r.free_velocity_word sc l x
    | some i =>
      simpa only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
        using r.free_position_word sc (l ++ [i]) x
  · dsimp only
    rw [r.free_zero]
    refine ⟨spatial_smooth (fun n => (profile_smooth (A.lift r.t).2.1 q).of_le (by simp)) l, fun u hu x => ?_⟩
    rw [spatialDerivative_append_word, Real.norm_eq_abs]
    have h := hDecay (u ++ l).length r.t r.ht q (u ++ l) rfl x
    have hg : 1 ≤ ScalarModel.bracket x ^ (4 + (u ++ l).length) := one_le_pow₀ (bracket_ge_one x)
    have hp : (u ++ l).length ∈ Finset.range (m+2) := by
      simp only [Finset.mem_range, List.length_append]; omega
    exact h.trans ((div_le_self (hD _) hg).trans
      ((Finset.single_le_sum (fun n _ => hD n) hp).trans (le_max_left _ _)))
  · dsimp only
    rw [r.free_zero]
    refine ⟨spatial_smooth (fun n => (profile_smooth (A.lift r.t).2.1 q).of_le (by simp)) l, fun u hu => ?_⟩
    rw [spatialDerivative_append_word]
    obtain ⟨h,hb⟩ := slice_profile_l2 (A.lift r.t).2.1 q (u ++ l)
      (m := m+1) (by simp only [List.length_append]; omega)
    exact ⟨h, hb.trans ((mul_le_mul_of_nonneg_left (hNorm r.t r.ht) (by norm_num)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · refine ⟨spatial_smooth (fun n => (profile_smooth r.hw q).of_le (by simp)) l, fun u hu => ?_⟩
    rw [spatialDerivative_append_word]
    obtain ⟨h,hb⟩ := slice_profile_l2 r.hw q (u ++ l)
      (m := m+1) (by simp only [List.length_append]; omega)
    exact ⟨h,hb.trans (mul_le_mul_of_nonneg_right h₂ (weight_nonneg m r))⟩

private theorem tt_position_ray {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s => position (r.free s) (tt i j)) := by
  obtain ⟨F,hF,h⟩ := radial_free_variation_prices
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
    · exact ((h r.w r.hw (tt i j)).1.value x).trans
        (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (weight_order hm r)
          (xNorm_nonneg _ _) (hZ.trans hZ'))
    · obtain ⟨h,hb⟩ := radial_position_word_l2 (m := m+1) l (by omega) (by omega) r.hw (tt i j)
      exact ⟨h,hb.trans (mul_le_mul_of_nonneg_right h₂ (weight_nonneg m r))⟩

private theorem tt_gradient_ray (m : ℕ) (i j k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (position (r.free s) (tt i j)) k) := by
  refine ⟨2, by norm_num, fun r => partialD (position r.w (tt i j)) k, fun r => ⟨
    r.free_position_word (tt i j) [k], ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1, partialD_zero]
    refine ⟨fun _ => contDiff_const, fun l _ x => ?_⟩
    rw [spatialDerivative_zero, Pi.zero_apply, norm_zero]; norm_num
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1, partialD_zero]
    exact ⟨fun _ => contDiff_const, fun l _ => by
      simp only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and]; norm_num⟩
  · refine ⟨spatial_smooth (position_smooth_order r.hw (tt i j)) [k], fun l hl => ?_⟩
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      radial_position_word_l2 (m := m+1) (l ++ [k]) (by simp)
        (by simp only [List.length_append, List.length_singleton]; omega) r.hw (tt i j)

theorem metric_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => r.metric s x i j) := by
  have hu := aux_value_ray (A := A) hK hC hm (false,none)
  have h := ((CoefficientRay.const (weight_nonneg m) 1).add hu).scale (kr i j)
  apply (h.add ((tt_position_ray hm i j).scale units.kappa)).eventuallyEq
  exact fun r x => Filter.Eventually.of_forall fun s => by
    change kr i j * (1 + (r.aux s).1.1 x) + units.kappa * position (r.free s) (tt i j) x =
      (1 + (r.aux s).1.1 x) * kr i j + units.kappa * position (r.free s) (tt i j) x
    ring

theorem metric_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m)
    (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => matD (r.metric s) k x i j) := by
  have h := ((aux_gradient_ray (A := A) hK hC hm (false,none) k).scale (kr i j)).add
    ((tt_gradient_ray m i j k).scale units.kappa)
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (congrFun (r.metric_word_of_pos s [k] (by simp)
    (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x).symm

theorem frozen_negative_power (hK : IsCompact K) (m : ℕ) (p : ℝ) (hp : p ≤ 0) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C),
      CoefficientJets m B (fun x => r.frozenConformal x ^ p) ∧
      ValueJets m B (fun x => r.frozenConformal x ^ p) := by
  obtain ⟨B,hB,h⟩ := centre_word_price (A := A) hK m
  have hs (r : SelectedScalarDirection A K C) (n : ℕ) : ContDiff ℝ n r.frozenConformal :=
    contDiff_const.add (((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (false,none))).1 n)
  have hd (r : SelectedScalarDirection A K C) (i : Axis) : partialD r.frozenConformal i =
      partialD (auxiliarySlot (A.a r.t) (false,none)) i := by
    funext x
    change partialD (fun x => 1 + (A.a r.t).1.1 x) i x =
      partialD (auxiliarySlot (A.a r.t) (false,none)) i x
    simp only [partialD, fderiv_const_add]
    rfl
  exact negative_power_jet_price hB hs SelectedScalarDirection.frozenConformal_ge_one
    (fun r i => by rw [hd]; exact (h r.t r.ht _ [i] (by simp)).1)
    (fun r i => by rw [hd]; exact (h r.t r.ht _ [i] (by simp)).2.2 (by simp)) p hp

end QG.Scalar.Geometry.Dirichlet.HighScalar
