import QG.Scalar.Geometry.Radial.Evolution.RadialScalarSourceEquations

/-! Uniform coefficient and rate prices for the native auxiliary slots
of a selected stationary ray. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option backward.isDefEq.respectTransparency false

open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets

variable {ι : Type*} {N : ι → ℝ}

theorem CoefficientRay.eventuallyEq {f g : ScalarRay ι} (hf : CoefficientRay N f)
    (he : ∀ a x, (fun s => f a s x) =ᶠ[𝓝 0] fun s => g a s x) : CoefficientRay N g := by
  obtain ⟨B, hB, d, h⟩ := hf
  refine ⟨B, hB, d, fun a => ⟨fun x => ((h a).1 x).congr_of_eventuallyEq (he a x).symm, ?_⟩⟩
  have hzero : f a 0 = g a 0 := funext fun x => (he a x).eq_of_nhds
  rw [← hzero]
  exact (h a).2

theorem BaseRate.eventuallyEq {f g : ScalarRay ι} (hf : BaseRate f)
    (he : ∀ a x, (fun s => f a s x) =ᶠ[𝓝 0] fun s => g a s x) : BaseRate g := by
  obtain ⟨B, hB, h⟩ := hf
  exact ⟨B, hB, fun a => (show f a 0 = g a 0 from funext fun x => (he a x).eq_of_nhds) ▸ h a⟩

theorem RateRay.base {f : ScalarRay ι} (hf : RateRay N f) : BaseRate f := by
  obtain ⟨B, hB, _, h⟩ := hf
  exact ⟨B, hB, fun a => ⟨(h a).2.1, (h a).2.2.1⟩⟩

theorem BaseRate.add {f g : ScalarRay ι} (hf : BaseRate f) (hg : BaseRate g) : BaseRate (f+g) := by
  obtain ⟨B, hB, h⟩ := hf
  obtain ⟨C, hC, k⟩ := hg
  exact ⟨B+C, add_nonneg hB hC, fun a => ⟨(h a).1.add (k a).1, (h a).2.add (k a).2⟩⟩

theorem BaseRate.scale {f : ScalarRay ι} (hf : BaseRate f) (c : ℝ) : BaseRate (c • f) := by
  obtain ⟨B,hB,h⟩ := hf
  exact ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, fun a => ⟨(h a).1.scale c, (h a).2.scale c⟩⟩

structure SelectedScalarDirection {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) (K : Set ℝ) (C : ℝ) where
  t : ℝ
  ht : t ∈ K
  w : Amp
  hw : SmoothEnergy w
  v : AuxiliarySlot → ScalarCompletion 6
  hv : ‖v‖ ≤ C * xNorm 6 w
  jet : ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 4 → ∀ x : Space3,
    HasDerivAt (fun s : ℝ => spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
      (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

def weight (r : SelectedScalarDirection A K C) : ℝ := xNorm 6 r.w

theorem weight_nonneg (r : SelectedScalarDirection A K C) : 0 ≤ r.weight :=
  xNorm_nonneg _ _

def free (r : SelectedScalarDirection A K C) (s : ℝ) : Amp := A.y r.t+s • r.w

def aux (r : SelectedScalarDirection A K C) (s : ℝ) : Aux := A.solve r.t (r.free s)

theorem free_smooth (r : SelectedScalarDirection A K C) (s : ℝ) : SmoothEnergy (r.free s) :=
  fun m => x_add ((A.lift r.t).2.1 m) (x_smul s (r.hw m))

@[simp] theorem free_zero (r : SelectedScalarDirection A K C) : r.free 0 = A.y r.t := by
  simp [free]

theorem stationary (hK : IsCompact K) (r : SelectedScalarDirection A K C) :
    r.aux 0 = A.a r.t ∧ ∀ᶠ s : ℝ in 𝓝 0, Energy.Stationary units (r.free s) 0 (r.aux s) := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨S, hS⟩, _⟩ := A.moves K hK
  refine ⟨by simp [aux, (hS r.t (hKI r.ht)).1], ?_⟩
  have hc : Continuous (fun s : ℝ => |s| * r.weight) := continuous_abs.mul continuous_const
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd)] with s hs
  apply ((hS r.t (hKI r.ht)).2 _ (r.free_smooth s) ?_).1
  dsimp only [free]
  rwa [add_comm (A.y r.t), add_sub_cancel_right, xNorm_smul s (r.hw 6)]

theorem centre_word_price (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 2 →
      let f := spatialDerivative (auxiliarySlot (A.a t) q) l
      RadialCoefficientJets B f ∧ RadialValueJets B f ∧
        (0 < l.length → RadialRateJets B f) := by
  obtain ⟨B, hB, h⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 8
  refine ⟨B, hB, fun t ht q l hl => ?_⟩
  let f := spatialDerivative (auxiliarySlot (A.a t) q) l
  have hf : ∀ n : ℕ, ContDiff ℝ n f :=
    spatial_smooth (((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1) l
  have hb (a : List Axis) (ha : a.length ≤ 6) :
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

theorem aux_value_ray (hK : IsCompact K) (hC : 0 ≤ C) (q : AuxiliarySlot) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r s => auxiliarySlot (r.aux s) q) := by
  obtain ⟨B, hB, hCentre⟩ := centre_word_price (A := A) hK
  obtain ⟨G, hG, hVariation⟩ := continuation_selected_auxiliary_variation_prices A hK hC
  refine ⟨max B G, hB.trans (le_max_left _ _), fun r => auxiliarySlot (nativeAuxiliaryIncrement r.v) q,
    fun r => ⟨r.jet q [] (by simp), ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [] (by simp)).1).mono (le_max_left _ _)
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [] (by simp)).2.1).mono (le_max_left _ _)
  · exact ((hVariation r.t r.ht r.w r.hw r.v r.hv (fun q x => r.jet q [] (by simp) x) q).1).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) r.weight_nonneg)

theorem aux_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (q : AuxiliarySlot) (i : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s => partialD (auxiliarySlot (r.aux s) q) i) := by
  obtain ⟨B, hB, hCentre⟩ := centre_word_price (A := A) hK
  obtain ⟨G, hG, hVariation⟩ := continuation_selected_auxiliary_variation_prices A hK hC
  refine ⟨max B G, hB.trans (le_max_left _ _),
    fun r => partialD (auxiliarySlot (nativeAuxiliaryIncrement r.v) q) i,
    fun r => ⟨r.jet q [i] (by simp), ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [i] (by simp)).1).mono (le_max_left _ _)
  · dsimp only
    rw [(r.stationary hK).1]
    exact ((hCentre r.t r.ht q [i] (by simp)).2.2 (by simp)).mono (le_max_left _ _)
  · exact ((hVariation r.t r.ht r.w r.hw r.v r.hv (fun q x => r.jet q [] (by simp) x) q).2 i).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) r.weight_nonneg)

theorem aux_hessian_base (hK : IsCompact K) (q : AuxiliarySlot) (i j : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s => partialD (partialD (auxiliarySlot (r.aux s) q) j) i) := by
  obtain ⟨B,hB,hCentre⟩ := centre_word_price (A := A) hK
  refine ⟨B,hB,fun r => ?_⟩
  dsimp only
  rw [(r.stationary hK).1]
  obtain ⟨h, _, k⟩ := hCentre r.t r.ht q [i,j] (by simp)
  exact ⟨h,k (by simp)⟩

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
