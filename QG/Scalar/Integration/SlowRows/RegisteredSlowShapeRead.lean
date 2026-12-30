import QG.Scalar.Integration.SlowRows.RegisteredSlowShape
import QG.Scalar.Fields.Occupation.OccupiedCreationCoefficient

/-! Exact scaling of the occupied three-creation coefficient on the template rings. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields.OccupiedSandwich Scattering QG.Scalar.Evaporation.TerminalActualShearJets
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private symbolCoefficient from QG.Boson.Symbol
open private rawCubic_eq_symbol from QG.Scalar.Fields.Transfers.MovingOrderedWaitPrincipalCanonical
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private radius scale radialTerm weightTerm from QG.Boson.Dyadic
open private apertureProfile radialProfile radius_smul_of_nonneg
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private shapeSymbol scaleLegs uncutWhiteSymbol_scaleLegs from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets

set_option autoImplicit false

private theorem slow_uncut_read (c : Constants) (q : Shell 3)
    (hq : ∀ j, q j ≠ 0) (hi : Function.Injective q) (a : Spins 3) :
    (legScale c q : ℂ) * trialEinsteinCubicCoefficient c q a = uncutWhiteSymbol c q a := by
  have hLeg (σ : Equiv.Perm (Fin 3)) : legScale c (q ∘ σ) = legScale c q :=
    Equiv.prod_comp σ (fun j => Real.sqrt (c.hbar * ‖q j‖ / 2))
  have hRaw (σ : Equiv.Perm (Fin 3)) :
      trialRawEinsteinCubic c (q ∘ σ) (a ∘ σ) = symbolCoefficient c (q ∘ σ) (a ∘ σ) :=
    rawCubic_eq_symbol c (q ∘ σ) (fun j => hq (σ j)) (hi.comp σ.injective) (a ∘ σ)
  simp only [trialEinsteinCubicCoefficient, uncutWhiteSymbol, WhiteSymbol.average,
    WhiteSymbol.rotate, hLeg, hRaw, ← Finset.mul_sum]
  ring

private theorem slow_weight_read (cut : ShearCut) {k : ℕ} (hk : cut.first ≤ k)
    (ρ : Fin 3 → ℝ) (hρ : ∀ j, 0 < ρ j) (p : Shell 3) (hp : ∀ j, 1 ≤ ‖p j‖) :
    let w := slowShapeParameters (r k) ρ
    (weightTerm cut (-(fun j => ρ j • p j)) (k - cut.first) : ℂ) =
      radialProfile cut (fun j => w.2.1 j • p j) * ∏ j, apertureProfile cut (w.2.2 j • p j) := by
  intro w
  let q : Shell 3 := fun j => ρ j • p j
  have hs : scale cut (k - cut.first) = r k := by
    rw [scale, Nat.sub_add_cancel hk, r]
  have hr : 0 ≤ r k := by unfold r; positivity
  have hRadius : radius (fun j => w.2.1 j • p j) = r k * radius (-q) := by
    have hScale : (fun j => w.2.1 j • p j) = r k • q := by
      funext j
      change (r k * ρ j) • p j = r k • (ρ j • p j)
      rw [smul_smul]
    rw [hScale, radius_smul_of_nonneg _ hr]
    simp [radius]
  have hAperture (j : Fin 3) :
      (cut.mu (r k * Real.sqrt (Real.log (2 + r k)) * ‖(-q) j‖) : ℂ) =
        apertureProfile cut (w.2.2 j • p j) := by
    let t := r k * Real.sqrt (Real.log (2 + r k)) * ρ j
    have ht : 0 ≤ t := mul_nonneg (mul_nonneg hr (Real.sqrt_nonneg _)) (hρ j).le
    have hq : ‖(-q) j‖ = ρ j * ‖p j‖ := by
      simp [q, norm_smul, Real.norm_of_nonneg (hρ j).le]
    rw [hq, ← mul_assoc, apertureProfile]
    change (cut.mu (t * ‖p j‖) : ℂ) = (cut.mu ‖min 2 t • p j‖ : ℂ)
    rw [norm_smul, Real.norm_of_nonneg (le_min (by norm_num) ht)]
    by_cases h : t ≤ 2
    · rw [min_eq_right h]
    · have h₂ : 2 ≤ t := (lt_of_not_ge h).le
      rw [min_eq_left h₂, cut.step.2.2 _ (h₂.trans (le_mul_of_one_le_right ht (hp j))),
        cut.step.2.2 _ (le_mul_of_one_le_right (by norm_num) (hp j))]
  change ((weightTerm cut (-q) (k - cut.first) : ℝ) : ℂ) = _
  simp only [weightTerm, radialTerm, hs, Complex.ofReal_mul, Complex.ofReal_prod,
    hAperture, radialProfile, hRadius]

/-- The exact white coefficient, including the physical creation phases, factors
through the three-ring shape and the ratio of radial weights. -/
theorem slow_shape_read (c : Constants) (cut : ShearCut) {k : ℕ} (hk : cut.first ≤ k)
    (a : Spins 3) (ρ : Fin 3 → ℝ) (hρ : ∀ j, 0 < ρ j) (p : Shell 3)
    (hp : ∀ j, 1 ≤ ‖p j‖) (hi : Function.Injective (fun j => ρ j • p j)) :
    cubicLabCreationRaw c cut k (fun j => ρ j • p j) a =
      slowShapeFactor ρ • slowShape c cut a (slowShapeParameters (r k) ρ) p := by
  let q : Shell 3 := fun j => ρ j • p j
  have hp₀ (j : Fin 3) : p j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hp j))
  have hq₀ (j : Fin 3) : (-q) j ≠ 0 :=
    neg_ne_zero.mpr (smul_ne_zero (hρ j).ne' (hp₀ j))
  have hqInj : Function.Injective (-q) := fun _ _ h => hi (neg_injective h)
  have hScale : scaleLegs ρ (-p) = -q := by
    funext j
    change ρ j • (-p j) = -(ρ j • p j)
    rw [smul_neg]
  have hSymbol := uncutWhiteSymbol_scaleLegs c a ρ hρ (-p) (fun j => neg_ne_zero.mpr (hp₀ j))
  rw [hScale] at hSymbol
  change cubicLabCreationRaw c cut k q a = _
  simp only [cubicLabCreationRaw, cubicLabWhiteShell, ite_eq_left hk, Complex.ofReal_mul]
  rw [mul_assoc _ _ (trialEinsteinCubicCoefficient c (-q) a),
    slow_uncut_read c (-q) hq₀ hqInj a, hSymbol, slow_weight_read cut hk ρ hρ p hp]
  simp only [slowShape, slowShapeParameters, slowShapeFactor, Complex.real_smul]
  ring

end QG.Scalar.Integration.RegisteredSplitting
