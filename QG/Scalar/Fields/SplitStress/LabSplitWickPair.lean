import QG.Scalar.Fields.SplitStress.LabSplitWhiteShift
import QG.Boson.Removal.Spin

/-! The deterministic slot of the laboratory Wick pair, with the remaining
momenta kept in the order of the two open legs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson
open private firstLeg_apply integral_firstLeg from QG.Boson.Removal.Spin

set_option autoImplicit false

/-- The Wick symbol with the time-axis white shift in its first slot.
The centre phase and the bump profile are factored out. -/
def labSplitWickPair (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (j : Index) (s : Spins 3) (p : Space3 × Space3) : ℂ :=
  K ![-p.1 - p.2, p.1, p.2] s *
    (if j = 0 then 2 * labSplitY c h j (-p.1 - p.2) (s 0) else 0)

/-- The cyclic change of momentum variables puts the deterministic
white-shift slot at minus the sum of the two open momenta. -/
theorem labSplitWickPair_integral (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (j : Index) (s : Spins 3) (R : Smoothing) (n : ℕ) (r : Space3)
    (f g : Amp) :
    let z := labSplitAxes c h (labSplitBump R n r) j
    (∫ p, spinTriple (s 0) (s 1) (s 2) (fun k => K k s)
      (frameRep (shift (amplitude c.hbar z))) f g p) =
      ∫ p : Space3 × Space3, labSplitWickPair c K h j s p *
        labSplitTranslationPhase (-p.1 - p.2) r *
        transform R.u (((n + 1 : ℝ)⁻¹) • (-p.1 - p.2)) * f p.1 (s 1) * g p.2 (s 2) := by
  dsimp only
  rw [← integral_firstLeg]
  apply integral_congr_ae
  filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae
    (labSplitBumpWhiteShift c h R n r j)] with p hp
  rw [show planeTriple p 2 = -p.1 - p.2 from rfl] at hp
  rw [firstLeg_apply, hp (s 0), labSplitWickPair]
  simp only [mul_assoc]

/-- The Wick-pair symbol is measurable whenever the matching spin component
of its cubic kernel is measurable. -/
theorem labSplitWickPair_measurable (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (j : Index) (s : Spins 3) (hK : Measurable (fun k => K k s)) :
    Measurable (labSplitWickPair c K h j s) := by
  have hSum : Measurable (fun p : Space3 × Space3 => -p.1 - p.2) :=
    measurable_fst.neg.sub measurable_snd
  have hShell : Measurable (fun p : Space3 × Space3 => ![-p.1 - p.2, p.1, p.2]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact hSum
    · exact measurable_fst
    · exact measurable_snd
  apply (hK.comp hShell).mul
  by_cases hj : j = 0
  · simp only [ite_eq_left hj]
    exact measurable_const.mul ((labSplitY_measurable c h j (s 0)).comp hSum)
  · simp only [ite_eq_right hj]
    exact measurable_const

/-- At each pair of open momenta, the stage profile tends to the Fourier
normalization while the deterministic symbol and centre phase stay fixed. -/
theorem labSplitWickPair_tendsto (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (j : Index) (s : Spins 3) (R : Smoothing) (r : Space3) (p : Space3 × Space3) :
    Tendsto (fun n : ℕ => labSplitWickPair c K h j s p * labSplitTranslationPhase (-p.1 - p.2) r *
      transform R.u (((n + 1 : ℝ)⁻¹) • (-p.1 - p.2))) atTop
      (𝓝 (labSplitWickPair c K h j s p * labSplitTranslationPhase (-p.1 - p.2) r *
        (labSplitFourierNormalization : ℂ))) :=
  (labSplitFourierProfile_tendsto R (-p.1 - p.2)).const_mul
    (labSplitWickPair c K h j s p * labSplitTranslationPhase (-p.1 - p.2) r)

/-- The contracted symbol inherits vanishing off the cubic cutoff. -/
theorem labSplitWickPair_eq_zero_of_weight_eq_zero (c : Constants)
    (K : Shell 3 → Spins 3 → ℂ) (h : Mat3) (j : Index) (s : Spins 3) (cut : ShearCut)
    (hK : ∀ k, cut.weight k = 0 → K k s = 0) (p : Space3 × Space3)
    (hp : cut.weight ![-p.1 - p.2, p.1, p.2] = 0) :
    labSplitWickPair c K h j s p = 0 := by
  rw [labSplitWickPair, hK _ hp, zero_mul]

end QG.Scalar.Fields
