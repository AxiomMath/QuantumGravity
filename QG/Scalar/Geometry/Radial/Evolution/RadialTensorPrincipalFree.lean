import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct
import QG.Scalar.Geometry.Radial.Evolution.RadialAuxiliaryScreenCommutator
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalSpectrum
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalFreeEnergy

/-! The six projected principal products come from the actual compact-date
shift and wave coefficients acting on the original ordered free words. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields QG.Boson QG.Boson.TensorTests

open private radial_momentum_word_spectrum radial_gradient_word_spectrum
  radial_spatialWeight_preserves_hermitian radial_momentum_hermitian radial_gradient_hermitian
  from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalFreeEnergy
open private radialMomentumSpectrum radialPositionGradientSpectrum radial_spatialWeight_product
  from QG.Scalar.Geometry.Radial.Evolution.RadialFreeNormSymbol
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

/-- The actual free tensor momentum or configuration-gradient word. -/
def radialFreeTensorWord (y : Amp) (l : List Axis) (b : Option Axis)
    (a : RadialTensorIndex) : Function3 :=
  spatialDerivative (match b with
    | none => velocity y (tensorEntry a)
    | some j => partialD (position y (tensorEntry a)) j) l

private def freeSpectrum (y : Amp) (l : List Axis) (b : Option Axis)
    (a : RadialTensorIndex) : Space3 → ℂ :=
  spatialWeight l (match b with
    | none => radialMomentumSpectrum y (tensorEntry a)
    | some j => radialPositionGradientSpectrum y (tensorEntry a) j)

private theorem screen_of_tensor_entries {k : Space3} {u v : Fibre}
    (h : ∀ a b, v (tt a b) = u (tt a b)) (hu : Screen k u) : Screen k v := by
  constructor
  · intro a b
    rw [h, h, hu.1]
  · constructor
    · simp_rw [h]; exact hu.2.1
    · intro b
      simp_rw [h]; exact hu.2.2 b

private theorem free_word_spectrum_prices {m : ℕ} {y : Amp} (hy : SmoothEnergy y)
    (l : List Axis) (hl : l.length ≤ m) (b : Option Axis) :
    ∃ H : ∀ a, SpatialLpJets 2 3 (radialFreeTensorWord y l b a),
      ∃ u : RadialTensorIndex → Space3 → ℂ, (∀ a, Measurable (u a)) ∧
        (∀ a, u a =ᵐ[volume] slotFourier (radialFreeTensorWord y l b a) (H a).value) ∧
        (∀ᵐ k ∂volume, Screen k (fromTensorSpectrum u k)) ∧
        ∀ a, MemLp (u a) 2 volume ∧ lpNorm (u a) 2 volume ≤ 2 * xNorm m y := by
  let g := radialFreeTensorWord y l b
  let p := freeSpectrum y l b
  let H (a : RadialTensorIndex) : SpatialLpJets 2 3 (g a) := by
    cases b with
    | none =>
        refine ⟨spatial_smooth (velocity_smooth_order hy _) l, fun w hw => ?_⟩
        change MemLp (spatialDerivative (spatialDerivative (velocity y (tensorEntry a)) l) w) 2 volume
        rw [spatialDerivative_append_word]
        exact (radial_velocity_word_l2 (m := l.length+3) (w ++ l)
          (by simp only [List.length_append]; omega) hy _).1
    | some j =>
        refine ⟨spatial_smooth (fun n => partialD_smooth (position_smooth_order hy _ (n+1)) j) l,
          fun w hw => ?_⟩
        change MemLp (spatialDerivative (spatialDerivative (partialD (position y (tensorEntry a)) j) l) w) 2 volume
        rw [spatialDerivative_append_word]
        simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
          (radial_position_word_l2 (m := l.length+3) (w ++ l ++ [j])
            (by simp only [List.length_append, List.length_singleton]; omega)
            (by simp only [List.length_append, List.length_singleton]; omega) hy (tensorEntry a)).1
  have hp (a : RadialTensorIndex) : Integrable (p a) ∧ MemLp (p a) 2 volume ∧ g a = inverseReal (p a) := by
    cases b with
    | none => exact radial_momentum_word_spectrum hy (tensorEntry a) l
    | some j => exact radial_gradient_word_spectrum hy (tensorEntry a) l j
  have hHerm (a : RadialTensorIndex) (k : Space3) : conj (p a (-k)) = p a k := by
    cases b with
    | none => exact radial_spatialWeight_preserves_hermitian (radial_momentum_hermitian y (tensorEntry a)) l k
    | some j => exact radial_spatialWeight_preserves_hermitian (radial_gradient_hermitian y (tensorEntry a) j) l k
  let u (a : RadialTensorIndex) := ((hp a).2.1.aestronglyMeasurable).mk (p a)
  have hu (a : RadialTensorIndex) : p a =ᵐ[volume] u a := (hp a).2.1.aestronglyMeasurable.ae_eq_mk
  have hScreen : ∀ᵐ k ∂volume, Screen k (fromTensorSpectrum u k) := by
    have hy₀ := (amplitude_norm_of_X (hy 2)).1
    filter_upwards [eventually_all.mpr hu, hy₀.2, (mate_valid hy₀).2] with k hk hs hm
    let W := (l.map fun i => (k i : ℂ) * Complex.I).prod
    cases b with
    | none =>
      apply screen_of_tensor_entries (u := (W * velocityFourierWeight k) • (y k + (-1 : ℂ) • realMate y k))
      · intro a b
        change u (a,b) k = _
        rw [← hk (a,b)]
        simp only [p, freeSpectrum, radial_spatialWeight_product, radialMomentumSpectrum, W, tensorEntry,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_assoc, neg_one_mul, sub_eq_add_neg]
      · exact screen_smul _ (screen_add hs (screen_smul (-1 : ℂ) hm))
    | some j =>
      apply screen_of_tensor_entries (u := (W * spatialWeight [j] positionFourierWeight k) • (y k + realMate y k))
      · intro a b
        change u (a,b) k = _
        rw [← hk (a,b)]
        simp only [p, freeSpectrum, radial_spatialWeight_product, radialPositionGradientSpectrum,
          W, tensorEntry, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc]
      · exact screen_smul _ (screen_add hs hm)
  refine ⟨H, u, fun a => (hp a).2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    fun a => ?_, hScreen, fun a => ?_⟩
  · have he : slotFourier (g a) (H a).value =ᵐ[volume] p a := by
      have hs : MemLp (inverseReal (p a)) 2 volume := (radial_inverseReal_lpNorm_eq
        (hp a).1 (hp a).2.1 (hHerm a)).1
      rw [slotFourier_congr (H a).value hs (hp a).2.2]
      exact angularFourierL2_inverseReal (hp a).1 (hp a).2.1 (.of_forall (hHerm a)) hs
    exact (hu a).symm.trans he.symm
  · refine ⟨(hp a).2.1.ae_eq (hu a), ?_⟩
    have hLp : lpNorm (u a) 2 volume = lpNorm (p a) 2 volume := by
      simp only [lpNorm, eLpNorm_congr_ae (hu a).symm]
    rw [hLp, ← (radial_inverseReal_lpNorm_eq
      (hp a).1 (hp a).2.1 (hHerm a)).2, ← (hp a).2.2]
    cases b with
    | none => exact (radial_velocity_word_l2 l hl hy _).2
    | some j =>
      simpa only [g, radialFreeTensorWord, spatialDerivative, List.foldr_append, List.foldr_cons,
        List.foldr_nil] using (radial_position_word_l2 (m := m) (l ++ [j]) (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega) hy (tensorEntry a)).2

private theorem tensor_principal_product_of_coefficient {m : ℕ} {y : Amp} (hy : SmoothEnergy y)
    (l : List Axis) (hl : l.length ≤ m) (b : Option Axis) (i : Axis)
    (a : Function3) (c : ℝ) {d : Space3 → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hd : Measurable d) (hd₁ : Integrable d) (hEq : a = fun x => c + inverseReal d x)
    (hPrice : ∀ (u : Space3 → ℂ) (p q : Component), Measurable u → MemLp u 2 volume →
      let E := fun k => (radialAngularFactor : ℂ) *
        ∫ z, radialScreenCommutatorKernel false d u p q i k z
      MemLp E 2 volume ∧ lpNorm E 2 volume ≤ D * lpNorm u 2 volume) :
    let F : Metric3 := fun x => Matrix.of fun p q => a x * partialD (radialFreeTensorWord y l b (p,q)) i x
    ∃ hF : ∀ p q, MemLp (fun x => F x p q) 2 volume,
      ∀ s : RadialTensorIndex, ‖(spatialTT.starProjection (spatialTensorL2 F hF) -
        spatialTensorL2 F hF) s‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * (2 * xNorm m y)) := by
  obtain ⟨H, u, hu, he, hs, hNorm⟩ := free_word_spectrum_prices hy l hl b
  rw [hEq]
  exact radial_tensor_principal_product_commutator (radialFreeTensorWord y l b) u d i c
    hd hd₁ hu H he hs fun p q => by
      obtain ⟨hm, hb⟩ := hPrice (u p) (tensorEntry p) (tensorEntry q) (hu p) (hNorm p).1
      exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_left (hNorm p).2 hD)⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The physical TT commutator of each of the three actual momentum
advection products and each of the three actual wave products is
bounded by the input phase norm at the same fixed order on compact dates. The term one in the
wave coefficient commutes exactly. -/
theorem radial_tensor_momentum_principal_commutators_at_order
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ {y : Amp}, SmoothEnergy y →
      ∀ (l : List Axis), l.length ≤ m → ∀ i : Axis, ∀ advection : Bool,
      let b := if advection then none else some i
      let a : Function3 := if advection then (A.a t).2.2 i
        else fun x => radialPrincipalWeight A t x (tt i i) (some i)
      let F : Metric3 := fun x => Matrix.of fun p q =>
        a x * partialD (radialFreeTensorWord y l b (p,q)) i x
      ∃ hF : ∀ p q, MemLp (fun x => F x p q) 2 volume,
        ∀ s : RadialTensorIndex, ‖(spatialTT.starProjection (spatialTensorL2 F hF) -
          spatialTensorL2 F hF) s‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * (2 * xNorm m y)) := by
  obtain ⟨D₁, hD₁, hShift⟩ := radial_auxiliary_screen_commutator_on_compact A hK 0
  obtain ⟨D₂, hD₂, hWave⟩ := radial_wave_coefficient_commutator_on_compact A hK (-3 / 2)
  let D := max D₁ D₂
  refine ⟨D, hD₁.trans (le_max_left _ _), fun t ht y hy l hl i b => ?_⟩
  cases b with
  | false =>
    obtain ⟨d, hd, hd₁, he, hP⟩ := hWave t ht
    have ha : (fun x => radialPrincipalWeight A t x (tt i i) (some i)) =
        fun x => 1 + inverseReal d x := by
      funext x
      have h := congrFun he x
      rw [(radial_wave_coefficient_physical_readout A t x).2] at h
      change (1 + (A.a t).2.1 x) * (conf (A.D t) ‖x‖ ^ 6)⁻¹ = _
      linarith only [h]
    apply tensor_principal_product_of_coefficient hy l hl (some i) i _ 1
      (hD₂.trans (le_max_right _ _)) hd hd₁ ha
    intro u p q hu hMem
    obtain ⟨hMem', hBound⟩ := hP u p q i false hu hMem
    exact ⟨hMem', hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)⟩
  | true =>
    obtain ⟨d, hd, hd₁, he, hP⟩ := hShift t ht (true,some i)
    have ha : (A.a t).2.2 i = fun x => 0 + inverseReal d x := by
      simpa only [auxiliarySlot, zero_add] using he
    apply tensor_principal_product_of_coefficient hy l hl none i _ 0
      (hD₁.trans (le_max_left _ _)) hd hd₁ ha
    intro u p q hu hMem
    have hP' := hP u p q i false hu
    simp only [radialScreenWeight, pow_zero, Complex.ofReal_one, one_mul] at hP'
    obtain ⟨hMem', hBound⟩ := hP' hMem
    exact ⟨hMem', hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg)⟩

theorem radial_tensor_momentum_principal_commutators_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ {y : Amp}, SmoothEnergy y →
      ∀ (l : List Axis), l.length ≤ 6 → ∀ i : Axis, ∀ advection : Bool,
      let b := if advection then none else some i
      let a : Function3 := if advection then (A.a t).2.2 i
        else fun x => radialPrincipalWeight A t x (tt i i) (some i)
      let F : Metric3 := fun x => Matrix.of fun p q =>
        a x * partialD (radialFreeTensorWord y l b (p,q)) i x
      ∃ hF : ∀ p q, MemLp (fun x => F x p q) 2 volume,
        ∀ s : RadialTensorIndex, ‖(spatialTT.starProjection (spatialTensorL2 F hF) -
          spatialTensorL2 F hF) s‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * (2 * xNorm 6 y)) :=
  radial_tensor_momentum_principal_commutators_at_order A hK 6

end QG.Scalar.Geometry.Dirichlet
