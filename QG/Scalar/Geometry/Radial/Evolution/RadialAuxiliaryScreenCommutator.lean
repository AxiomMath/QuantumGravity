import QG.Scalar.Geometry.Radial.Evolution.RadialConformalSpectrum
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutedPrice

/-! Weighted commutators for the actual selected shift transport and
other native auxiliary slots. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- For either derivative placement, each actual auxiliary slot, including
every shift coefficient in the transport rows, supplies a common order-m
commutator constant on compact dates. The output is the normalized
angular kernel and both frequency norms are for Lebesgue measure. -/
theorem radial_auxiliary_screen_commutator_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ q : AuxiliarySlot, ∃ d : Space3 → ℂ,
      Measurable d ∧ Integrable d ∧ auxiliarySlot (A.a t) q = inverseReal d ∧
      ∀ (u : Space3 → ℂ) (a b : Component) (i : Axis) (outputDerivative : Bool),
        Measurable u →
        let U := fun k => (radialScreenWeight m k : ℂ) * u k
        MemLp U 2 volume →
        let H := fun k => (radialScreenWeight m k : ℂ) * ((radialAngularFactor : ℂ) *
          ∫ z, radialScreenCommutatorKernel outputDerivative d u a b i k z)
        MemLp H 2 volume ∧ lpNorm H 2 volume ≤ C * lpNorm U 2 volume := by
  obtain ⟨B, hB, hSlots⟩ := radial_auxiliary_spectrum_on_compact A hK m
  obtain ⟨D, hD, hCoeff⟩ := radial_screen_coefficient_integrable
  obtain ⟨F, hF, hKernel⟩ := radial_screen_commutator_weighted_L2
  refine ⟨‖(radialAngularFactor : ℂ)‖ * (F * (D.toReal * B)), by positivity, fun t ht q => ?_⟩
  obtain ⟨d, hd, hd₁, _, hEq, hPrice, hPriceBound⟩ := hSlots t ht q
  let w := radialScreenWeight m
  let dW (k : Space3) := (w k : ℂ) * d k
  let p (k : Space3) := w k * (‖k‖ * ‖d k‖)
  have hDw : Measurable dW := by
    dsimp only [dW, w, radialScreenWeight]
    fun_prop
  have hPriceEq (k : Space3) : ‖k‖ * ‖dW k‖ = p k := by
    change ‖k‖ * ‖(w k : ℂ) * d k‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ w k by
      dsimp only [w, radialScreenWeight]; positivity)]
    dsimp only [p]
    ring
  obtain ⟨_, hP, hp⟩ := hCoeff hDw (by simpa only [hPriceEq, p, w, radialScreenWeight] using hPrice)
  rw [show (fun k => ‖k‖ * ‖dW k‖) = p from funext hPriceEq] at hP hp
  have hpReal : lpNorm p 1 volume ≤ D.toReal * B := by
    simp only [hPriceEq] at hp
    have hFin := (ENNReal.mul_lt_top hD hPrice.eLpNorm_lt_top).ne
    have h := ENNReal.toReal_mono hFin hp
    rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm] at h
    exact
      h.trans (mul_le_mul_of_nonneg_left hPriceBound ENNReal.toReal_nonneg)
  refine ⟨d, hd, hd₁, hEq, ?_⟩
  intro u a b i outputDerivative hu U hU H
  let V := fun k => (w k : ℂ) * ∫ z, radialScreenCommutatorKernel outputDerivative d u a b i k z
  have hFactor : H = (radialAngularFactor : ℂ) • V := by
    funext k
    change (w k : ℂ) * ((radialAngularFactor : ℂ) *
      ∫ z, radialScreenCommutatorKernel outputDerivative d u a b i k z) =
      (radialAngularFactor : ℂ) * ((w k : ℂ) *
      ∫ z, radialScreenCommutatorKernel outputDerivative d u a b i k z)
    ring
  have hV : MemLp V 2 volume ∧ eLpNorm V 2 volume ≤ ‖F‖ₑ * eLpNorm p 1 volume * eLpNorm U 2 volume :=
    hKernel m d u a b i outputDerivative hd hu hP hU
  have hFin := (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top hP.eLpNorm_lt_top)
    hU.eLpNorm_lt_top : ‖F‖ₑ * eLpNorm p 1 volume * eLpNorm U 2 volume < ∞).ne
  have hReal : lpNorm V 2 volume ≤ F * lpNorm p 1 volume * lpNorm U 2 volume := by
    have h := ENNReal.toReal_mono hFin hV.2
    simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hF, toReal_eLpNorm] using h
  rw [hFactor]
  refine ⟨hV.1.const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm]
  calc
    _ ≤ ‖(radialAngularFactor : ℂ)‖ * ((F * (D.toReal * B)) * lpNorm U 2 volume) :=
      mul_le_mul_of_nonneg_left (hReal.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpReal hF) lpNorm_nonneg)) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Geometry.Dirichlet
