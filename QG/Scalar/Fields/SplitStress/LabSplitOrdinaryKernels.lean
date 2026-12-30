import QG.Scalar.Fields.SplitStress.LabSplitPhases
import QG.Scalar.Fields.SplitStress.LabSplitMixed

/-! The amplitude integrals of the ordinary split row in kernel coordinates. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Canonical.AppliedStress (centerBump)

set_option autoImplicit false

private theorem normalization_ne_zero : (labSplitFourierNormalization : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold labSplitFourierNormalization
  positivity

variable (c : Constants) (R : Smoothing) (h : Mat3) (j j' : Index) (i i' : Component)
variable (ρ : ℝ) (r : Space3) (n : ℕ)

/-- The actual averaged mixed ordinary kernel with its incoming energy weight. -/
def labSplitOrdinaryMixed (k l : Space3) : ℂ :=
  (∫ a, (centerBump R ρ r a : ℂ) *
    amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j) k i *
    conj (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j') l i')) *
    labSplitTimeFactor R ρ (‖k‖ - ‖l‖) / ((1 + ‖l‖ : ℝ) : ℂ)

/-- The actual two-creation tensor with its positive time frequency. -/
def labSplitOrdinaryCreation (p : Space3 × Space3) : ℂ :=
  (∫ a, (centerBump R ρ r a : ℂ) *
    amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j) p.1 i *
    amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j') p.2 i') *
    labSplitTimeFactor R ρ (‖p.1‖ + ‖p.2‖)

/-- The actual two-annihilation tensor with both legs conjugated and the negative time frequency. -/
def labSplitOrdinaryAnnihilation (p : Space3 × Space3) : ℂ :=
  (∫ a, (centerBump R ρ r a : ℂ) *
    conj (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j) p.1 i) *
    conj (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j') p.2 i')) *
    labSplitTimeFactor R ρ (-(‖p.1‖ + ‖p.2‖))

theorem labSplitOrdinaryMixed_eq_kernel (hρ : 0 < ρ) (k l : Space3) :
    labSplitOrdinaryMixed c R h j j' i i' ρ r n k l =
      (labSplitFourierNormalization : ℂ) *
        labSplitMixedKernel c R h j j' i i' ρ (labSplitMixedMultiplier R ρ r n) k l := by
  unfold labSplitOrdinaryMixed
  simp_rw [labSplitAxes_amplitude, map_mul]
  have hextract :
      (∫ a, (centerBump R ρ r a : ℂ) * (labSplitY c h j k i * transform (labSplitBump R n a) k) *
        (conj (labSplitY c h j' l i') * conj (transform (labSplitBump R n a) l))) =
        (labSplitY c h j k i * conj (labSplitY c h j' l i')) *
          ∫ a, (centerBump R ρ r a : ℂ) * transform (labSplitBump R n a) k *
            conj (transform (labSplitBump R n a) l) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by dsimp only; ring)
  rw [hextract, labSplitMixed_centerFactor R hρ]
  simp only [labSplitMixedKernel, labSplitMixedMultiplier, labSplitStageProfile,
    labSplitNormalizedProfile, map_div₀, Complex.conj_ofReal]
  have hWeight : ((1 + ‖l‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + ‖l‖).ne'
  field_simp [normalization_ne_zero, hWeight]

theorem labSplitOrdinaryCreation_eq_kernel (hρ : 0 < ρ) (p : Space3 × Space3) :
    labSplitOrdinaryCreation c R h j j' i i' ρ r n p =
      (labSplitFourierNormalization : ℂ) ^ 2 *
        labSplitTimePureKernel c R h j j' i i' ρ 1 (labSplitPureMultiplier R ρ r n) p := by
  unfold labSplitOrdinaryCreation
  simp_rw [labSplitAxes_amplitude]
  have hextract :
      (∫ a, (centerBump R ρ r a : ℂ) *
        (labSplitY c h j p.1 i * transform (labSplitBump R n a) p.1) *
        (labSplitY c h j' p.2 i' * transform (labSplitBump R n a) p.2)) =
        (labSplitY c h j p.1 i * labSplitY c h j' p.2 i') *
          ∫ a, (centerBump R ρ r a : ℂ) * transform (labSplitBump R n a) p.1 *
            transform (labSplitBump R n a) p.2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by dsimp only; ring)
  rw [hextract, labSplitPure_centerFactor R hρ]
  simp only [labSplitTimePureKernel, labSplitPureMultiplier, labSplitStageProfile,
    labSplitNormalizedProfile, one_mul]
  field_simp [normalization_ne_zero]

theorem labSplitTimeFactor_conj (frequency : ℝ) :
    conj (labSplitTimeFactor R ρ frequency) = labSplitTimeFactor R ρ (-frequency) := by
  unfold labSplitTimeFactor
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      neg_mul, Complex.ofReal_neg, mul_neg]

theorem labSplitOrdinaryAnnihilation_eq_conj (p : Space3 × Space3) :
    labSplitOrdinaryAnnihilation c R h j j' i i' ρ r n p =
      conj (labSplitOrdinaryCreation c R h j j' i i' ρ r n p) := by
  unfold labSplitOrdinaryAnnihilation labSplitOrdinaryCreation
  rw [map_mul, labSplitTimeFactor_conj, ← integral_conj]
  apply congrArg (fun z : ℂ => z * labSplitTimeFactor R ρ (-(‖p.1‖ + ‖p.2‖)))
  exact integral_congr_ae (ae_of_all _ fun a => by simp)

theorem labSplitOrdinaryAnnihilation_eq_kernel (hρ : 0 < ρ) (p : Space3 × Space3) :
    labSplitOrdinaryAnnihilation c R h j j' i i' ρ r n p =
      (labSplitFourierNormalization : ℂ) ^ 2 *
        labSplitTimePureKernel c R h j j' i i' ρ (-1)
          (fun k l => conj (labSplitPureMultiplier R ρ r n k l)) p := by
  rw [labSplitOrdinaryAnnihilation_eq_conj, labSplitOrdinaryCreation_eq_kernel c R h j j' i i' ρ r n hρ]
  simp only [labSplitTimePureKernel, map_mul, map_pow, Complex.conj_ofReal, labSplitTimeY_conj,
    labSplitTimeFactor_conj, one_mul, neg_one_mul]

end QG.Scalar.Fields
