import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumScreened
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumWords
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumSigned
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

/-! From the single uncommuted physical momentum identification to the
tensor rows of the signed order-six symmetrized equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private def slotWord (i : RadialEnergySlotSix) : List Axis := List.ofFn i.1.1.2

private theorem slotWord_len (i : RadialEnergySlotSix) : (slotWord i).length ≤ 6 := by
  simpa only [slotWord, List.length_ofFn] using Nat.le_of_lt_succ i.1.1.1.isLt

private abbrev momentumSlot (l : RadialSpatialWordSix) (p q : Axis) : RadialEnergySlotSix :=
  ((l, tt p q), none)

private theorem tensor_raw_principal_row (r : SelectedScalarDirection A K C)
    (l : RadialSpatialWordSix) (p q : Axis) (x : Space3) :
    (∑ k, ∑ j, radialRawPrincipalSix A r.t k x (momentumSlot l p q) j *
      partialD (rawRadialProfileSix r.w j) k x) =
    ∑ k, (radialTensorMomentumPrincipal A r.t r.w (List.ofFn l.2) true k x p q +
      radialTensorMomentumPrincipal A r.t r.w (List.ofFn l.2) false k x p q) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (l, tt p q)]
  · rw [Fintype.sum_option, Finset.sum_eq_single k]
    · simp [radialRawPrincipalSix, radialTensorMomentumPrincipal, radialFreeTensorWord,
        rawRadialProfileSix, tensorEntry,
        show radialPrincipalWeight A r.t x (tt p q) (some k) =
          radialPrincipalWeight A r.t x (tt k k) (some k) from rfl]
    · intro a _ ha
      simp [radialRawPrincipalSix, ha]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro a _
    simp [radialRawPrincipalSix, Ne.symm hj]
  · simp

private theorem rawProfile_prices {y : Amp} (hy : SmoothEnergy y) (j : RadialEnergySlotSix) :
    ContDiff ℝ 1 (rawRadialProfileSix y j) ∧
      MemLp (rawRadialProfileSix y j) 2 volume ∧ lpNorm (rawRadialProfileSix y j) 2 volume ≤ 2 * xNorm 6 y := by
  have hl := slotWord_len j
  rcases j with ⟨⟨l,c⟩,a⟩
  cases a with
  | none =>
    exact ⟨spatial_smooth (velocity_smooth_order hy c) _ 1,
      radial_velocity_word_l2 _ hl hy c⟩
  | some i =>
    refine ⟨spatial_smooth (fun n => partialD_smooth (position_smooth_order hy c (n+1)) i) _ 1, ?_⟩
    have hp := radial_position_word_l2 (m := 6) (List.ofFn l.2 ++ [i])
      (by simp) (by simpa only [slotWord, List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hl) hy c
    simpa only [rawRadialProfileSix, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using hp

/-- The tensor momentum rows of a signed physical profile satisfy the
symmetrized equation and their simultaneous relative remainder bound.
Only the order-zero projected identification of the mixed rate is required
from the dynamics. The order-six words follow from the completed phase.
The profile rate premise is the strong product-rule readout. -/
theorem radial_tensor_momentum_signed_price (hK : IsCompact K) (hC : 0 ≤ C)
    {D m : ℝ} (hD : 0 ≤ D) (hm : 0 < m) :
    ∃ L ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (a : Amp)
      (v : Phase) (Hdot : RadialEnergySlotSix → Function3)
      (state rate : RadialEnergySlotSix → SpatialL2Real),
      r.w = toEnergy units a →
      (∀ X : Axis → Axis → Function3, ∀ hX : ∀ p q, SpatialLpJets 2 6 (X p q),
        (∀ p q x, HasDerivAt (fun s => units.kappa * (r.gen s x).momentum p q) (X p q x) 0) →
        radialTensorMomentumCLM [] (by simp) v = spatialTT.starProjection
          (spatialTensorL2 (fun x => Matrix.of fun p q => X p q x) (fun p q => (hX p q).value))) →
      (m * r.weight ^ 2 ≤ ∑ j, ‖state j‖ ^ 2) →
      (∀ j, AEStronglyMeasurable (Hdot j) volume ∧ ∀ x, ‖Hdot j x‖ ≤ D) →
      (∀ c a x, 0 ≤ radialPrincipalWeight A r.t x c a) →
      (∀ j : RadialEnergySlotSix,
        let H := fun x => Real.sqrt (radialPrincipalWeight A r.t x j.1.2 j.2)
        ContDiff ℝ 1 H ∧ (∀ x, ‖H x‖ ≤ D) ∧ ∀ k x, ‖partialD H k x‖ ≤ D) →
      (∀ k i j, Continuous (fun x => radialSymmetricPrincipalSix A r.t k x i j) ∧
        ∀ x, ‖radialSymmetricPrincipalSix A r.t k x i j‖ ≤ D) →
      (∀ l p q, let i := momentumSlot l p q
        ⇑(rate i) =ᵐ[volume] fun x =>
          Real.sqrt (radialPrincipalWeight A r.t x (tt p q) none) *
            radialTensorMomentumCLM (slotWord i) (slotWord_len i) v (p,q) x +
          Hdot i x * rawRadialProfileSix r.w i x) →
      ∃ remainder : RadialEnergySlotSix → SpatialL2Real,
        (∀ i, ¬ IsRadialTensorMomentum i → remainder i = 0) ∧
        (∀ i, IsRadialTensorMomentum i → ⇑(rate i) =ᵐ[volume] fun x =>
          remainder i x + ∑ k, ∑ j, radialSymmetricPrincipalSix A r.t k x i j *
            partialD (radialSymmetrizedProfileSix A r.t a j) k x) ∧
        (∑ i, ‖remainder i‖ ^ 2) ≤ L * ∑ i, ‖state i‖ ^ 2 := by
  obtain ⟨B, hB, X, hX, hDeriv, hPrice⟩ := radial_tensor_momentum_screened_price (A := A) hK hC
  let L := 4 * ((Fintype.card RadialEnergySlotSix : ℝ) *
    (D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2) ^ 2 / m)
  refine ⟨L, by positivity, fun r a v Hdot state rate hEnergy hZero hNorm hTime hMargin hWeight
    hPrincipal hRate => ?_⟩
  let U := rawRadialProfileSix r.w
  have hWords := radial_tensor_momentum_phase_projected_words v
    (fun p q => X r (p,q)) (fun p q => hX r (p,q)) (hZero (fun p q => X r (p,q)) (fun p q => hX r (p,q)) (hDeriv r))
  choose R hR hRE using hPrice r
  let f (i : RadialEnergySlotSix) : SpatialL2Real :=
    match i.1.2, i.2 with
    | .inl (p,q), none => R (slotWord i) (slotWord_len i) (p,q)
    | _, _ => 0
  have hBN : 0 ≤ B * (2 * r.weight) := mul_nonneg hB (mul_nonneg (by norm_num) r.weight_nonneg)
  have hf (i : RadialEnergySlotSix) : ‖f i‖ ≤ B * (2 * r.weight) := by
    rcases i with ⟨⟨l,c⟩,o⟩
    rcases c with ⟨p,q⟩ | ⟨⟩ <;> cases o
    · exact (hR _ _ (p,q)).trans (by nlinarith [r.weight_nonneg])
    all_goals exact (norm_zero (E := SpatialL2Real)).trans_le hBN
  have hF (i : RadialEnergySlotSix) : MemLp (f i : Function3) 2 volume ∧
      lpNorm (f i : Function3) 2 volume ≤ B * (2 * r.weight) := by
    exact ⟨Lp.memLp _, by change (eLpNorm (f i : Function3) 2 volume).toReal ≤ _;
                          rw [← Lp.norm_def]; exact hf i⟩
  have hRate' (i : RadialEnergySlotSix) (hi : IsRadialTensorMomentum i) :
      ⇑(rate i) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A r.t x i.1.2 i.2) *
          (f i x + ∑ k, ∑ j, radialRawPrincipalSix A r.t k x i j * partialD (U j) k x) +
        Hdot i x * U i x := by
    rcases i with ⟨⟨l,c⟩,o⟩
    obtain ⟨⟨p,q,hc⟩,ho⟩ := hi
    change c = tt p q at hc
    change o = none at ho
    subst c
    subst o
    let i := momentumSlot l p q
    have he := hRE (slotWord i) (slotWord_len i) p q
    have hv := hWords (slotWord i) (slotWord_len i)
    filter_upwards [hRate l p q, he] with x hs hx
    change rate i x = _
    change _ = _ at hs
    have hRaw := (congrArg (fun S : TensorL2 => S (p,q) x) hv).trans hx
    rw [hs, hRaw]
    rw [show (∑ k, ∑ j, radialRawPrincipalSix A r.t k x i j *
      partialD (U j) k x) = _ from tensor_raw_principal_row r l p q x]
    rfl
  have hState (i : RadialEnergySlotSix) : radialSymmetrizedProfileSix A r.t a i =
      fun x => Real.sqrt (radialPrincipalWeight A r.t x i.1.2 i.2) * U i x := by
    funext x
    change _ * rawRadialProfileSix (toEnergy units a) i x =
      _ * rawRadialProfileSix r.w i x
    rw [hEnergy]
  have hNorm' : (m / 4) * (2 * r.weight) ^ 2 ≤ ∑ i, ‖state i‖ ^ 2 := by
    convert hNorm using 1
    ring
  obtain ⟨remainder, hEq, hBound⟩ := radial_tensor_momentum_signed_equation A r.t a U Hdot
    (fun i => f i) state rate hD (show 0 < m / 4 by positivity)
    (fun j => (rawProfile_prices r.hw j).2) (fun j => (rawProfile_prices r.hw j).1)
    hF hNorm' hState hTime hMargin hWeight hPrincipal hRate'
  let R₀ (i : RadialEnergySlotSix) := if IsRadialTensorMomentum i then remainder i else 0
  refine ⟨R₀, fun i hi => ite_eq_right hi, fun i hi => ?_, ?_⟩
  · simpa only [R₀, ite_eq_left hi] using hEq i hi
  · have hRestrict : (∑ i, ‖R₀ i‖ ^ 2) ≤ ∑ i, ‖remainder i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : IsRadialTensorMomentum i
      · simp [R₀, hi]
      · simp [R₀, hi]
    refine hRestrict.trans (hBound.trans_eq ?_)
    dsimp only [L]
    ring

end QG.Scalar.Geometry.Dirichlet
