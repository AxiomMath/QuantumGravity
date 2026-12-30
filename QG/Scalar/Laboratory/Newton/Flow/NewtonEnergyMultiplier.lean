import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyReading
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! The bounded strong multiplier and its scalar laboratory reading. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.BH.RegularFlow Geometry.Dirichlet Fields Scattering

open private mulAmp_X mulPhase_apply from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm symmetric_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

private abbrev E := ↥freeSpace

private theorem realSymbol_measurable {s : Space3 → ℝ} (hs : Measurable s) :
    Measurable (fun k => (s k : ℂ)) := Complex.continuous_ofReal.measurable.comp hs

private theorem realSymbol_bound {s : Space3 → ℝ} {C : ℝ} (hC : ∀ k, |s k| ≤ C) :
    ∀ k, ‖(s k : ℂ)‖ ≤ C := fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC k

private theorem weighted_X {s : Space3 → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ k, |s k| ≤ C) {y : Amp} (hy : X 2 y) : X 2 (weightAmp s y) :=
  mulAmp_X hy (realSymbol_measurable hs) (realSymbol_bound hC)

private theorem multiplier_range {s : Space3 → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ k, |s k| ≤ C) (x : E) :
    mulPhase (realSymbol_measurable hs) (realSymbol_bound hC) (x : Phase) ∈ freeSpace := by
  obtain ⟨y, hy, hxy⟩ := freeSpace_realize x.property
  rw [← hxy, mulPhase_apply _ _ hy]
  exact coordinates_mem_freeSpace (weighted_X hs hC hy)

private def realMultiplier {s : Space3 → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ k, |s k| ≤ C) : E →L[ℝ] E :=
  ((mulPhase (realSymbol_measurable hs) (realSymbol_bound hC)) ∘L freeSpace.subtypeL).codRestrict
    freeSpace (multiplier_range hs hC)

private theorem realMultiplier_physical {s : Space3 → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ k, |s k| ≤ C) {y : Amp} (hy : X 2 y) :
    realMultiplier hs hC (trialStrongPoint hy) = trialStrongPoint (weighted_X hs hC hy) :=
  Subtype.ext (mulPhase_apply (realSymbol_measurable hs) (realSymbol_bound hC) hy)

private theorem realMultiplier_norm_le {s : Space3 → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ k, |s k| ≤ C) : ‖realMultiplier hs hC‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hC 0)) fun x => ?_
  change ‖mulPhase (realSymbol_measurable hs) (realSymbol_bound hC) (x : Phase)‖ ≤ C * ‖x‖
  exact ((mulPhase (realSymbol_measurable hs) (realSymbol_bound hC)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (mulPhase_opNorm _ _) (norm_nonneg _))

private theorem pair_weight_move (s : Space3 → ℝ) (u v : Amp) :
    pairAmp (weightAmp s u) v = pairAmp u (weightAmp s v) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun j _ => ?_
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem realMultiplier_symmetric {s : Space3 → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ k, |s k| ≤ C) (x z : E) :
    trialWeakPhasePair (realMultiplier hs hC x) z = trialWeakPhasePair (realMultiplier hs hC z) x := by
  obtain ⟨u, hu, hu'⟩ := freeSpace_realize x.property
  obtain ⟨v, hv, hv'⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hu' : trialStrongPoint hu = x), ← (Subtype.ext hv' : trialStrongPoint hv = z),
    weakPair_symmetric (realMultiplier hs hC (trialStrongPoint hv)) (trialStrongPoint hu),
    realMultiplier_physical hs hC hu, realMultiplier_physical hs hC hv,
    trialWeakPhasePair_physical, trialWeakPhasePair_physical, pair_weight_move]

variable {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
  (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
  (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))

/-- The actual laboratory ratio as a strong operator on the screened phase. -/
def newtonEnergyMultiplier : E →L[ℝ] E :=
  realMultiplier (newtonEnergyReadingSymbol_measurable c hw)
    (newtonEnergyReadingSymbol_bound hL hr hκ hw hW)

theorem newtonEnergyMultiplier_ae (x : E) (i : Component) :
    ⇑((newtonEnergyMultiplier hL hr hκ hw hW x : Phase) i) =ᵐ[volume]
      fun k => (newtonEnergyReadingSymbol c L r w k : ℂ) * (x : Phase) i k :=
  mulPhase_ae (realSymbol_measurable (newtonEnergyReadingSymbol_measurable c hw))
    (realSymbol_bound (newtonEnergyReadingSymbol_bound hL hr hκ hw hW)) x i

theorem newtonEnergyMultiplier_weak_bound (x : E) :
    weakNorm (newtonEnergyMultiplier hL hr hκ hw hW x) ≤ L / r * κ * weakNorm x :=
  symmetric_weakNorm _ (mul_nonneg (div_nonneg hL.le hr.le) hκ) (realMultiplier_norm_le _ _)
    (realMultiplier_symmetric _ _) x

/-- The extended reading, with the factor of two in the physical pairing removed. -/
def newtonStrongReading (x : E) : ℝ :=
  (2 : ℝ)⁻¹ * trialWeakPhasePair (newtonEnergyMultiplier hL hr hκ hw hW x) x

theorem newtonStrongReading_physical {f : Amp} (hy : X 2 (toEnergy c f)) :
    newtonStrongReading hL hr hκ hw hW (trialStrongPoint hy) = newtonReading f L r w := by
  unfold newtonStrongReading newtonEnergyMultiplier
  rw [realMultiplier_physical, trialWeakPhasePair_physical, pair_weight_move,
    newtonEnergyReading_physical hL hr hw hW]
  ring

theorem newtonStrongReading_hasFDerivAt (x : E) :
    HasFDerivAt (newtonStrongReading hL hr hκ hw hW)
      (trialWeakPhasePair (newtonEnergyMultiplier hL hr hκ hw hW x)) x := by
  let M := newtonEnergyMultiplier hL hr hκ hw hW
  let B := trialWeakPhasePair.comp M
  have hd := (B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_mul ((2 : ℝ)⁻¹)
  have he : (2 : ℝ)⁻¹ • (B x ∘L ContinuousLinearMap.id ℝ E + B.flip (id x)) =
      trialWeakPhasePair (M x) := by
    ext z
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, id_eq, B]
    rw [show trialWeakPhasePair (M z) x = trialWeakPhasePair (M x) z from
      realMultiplier_symmetric _ _ z x]
    ring
  have hfun : newtonStrongReading hL hr hκ hw hW = fun z => (2 : ℝ)⁻¹ * B z (id z) := rfl
  rw [hfun]
  simpa only [he] using hd

end QG.Scalar.Laboratory
