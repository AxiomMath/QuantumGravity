import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountSum
import QG.Spectral.Continuous

/-! The smooth cutoff of the scaled active occupation is a multiplier on
the physical count spectrum. It is constant on each exact count slice. -/

noncomputable section
open Function MeasureTheory Set QG.Recognition
open scoped Topology
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private boundedSmul from QG.Spectral.Continuous
open private trialAnnularProjection_commute from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (f : ℝ → ℝ) (r : ℝ)

private def trialCountWindowValue (f : ℝ → ℝ) (r : ℝ) (p : ℕ) : ℂ :=
  (f ((p : ℝ) / r^2) : ℂ)

private theorem trialCountWindow_bounded (hf : ∀ x, |f x| ≤ 1) :
    IsBoundedBorel (trialCountWindowValue f r) :=
  ⟨Measurable.of_discrete, ⟨1, fun p => by
    simpa only [trialCountWindowValue, Complex.norm_real, Real.norm_eq_abs] using hf (p / r^2)⟩⟩

/-- Scale the admissible count switch by the same squared radial
parameter used by the divided ladder factors. -/
def trialAnnularCountWindow : Op H :=
  (trialActiveCountSpectrum F hV).bounded (trialCountWindowValue f r)

theorem trialAnnularCountWindow_selfAdjoint (hf : ∀ x, |f x| ≤ 1) :
    IsSelfAdjoint (trialAnnularCountWindow F hV f r) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [trialAnnularCountWindow, boundedAdj _ (trialCountWindow_bounded f r hf)]
  congr 1
  funext p
  exact Complex.conj_ofReal _

theorem trialAnnularCountWindow_norm_le (hf : ∀ x, |f x| ≤ 1) :
    ‖trialAnnularCountWindow F hV f r‖ ≤ 1 :=
  boundedNorm _ (trialCountWindow_bounded f r hf) zero_le_one fun p => by
    simpa only [trialCountWindowValue, Complex.norm_real, Real.norm_eq_abs] using hf (p / r^2)

private theorem trialAnnularCountWindow_count (hf : ∀ x, |f x| ≤ 1) (p : ℕ) (v : H.E) :
    trialAnnularCountWindow F hV f r ((trialActiveCountSpectrum F hV).P {p} v) =
      trialCountWindowValue f r p • (trialActiveCountSpectrum F hV).P {p} v := by
  let S := trialActiveCountSpectrum F hV
  have hmul : trialCountWindowValue f r * ind {p} = trialCountWindowValue f r p • ind {p} := by
    funext q
    by_cases hq : q = p
    · subst q
      simp [ind]
    · simp [ind, hq]
  rw [trialAnnularCountWindow, ← boundedInd S (measurableSet_singleton p),
    boundedMul S (trialCountWindow_bounded f r hf) (indBB (measurableSet_singleton p)),
    hmul, boundedSmul S _ (indBB (measurableSet_singleton p))]

/-- The smooth count window acts on a joint active/inactive slice by the
literal cutoff at the active occupation, including every inactive leg. -/
theorem trialAnnularCountWindow_projection (hf : ∀ x, |f x| ≤ 1) (p q : ℕ) (v : H.E) :
    trialAnnularCountWindow F hV f r (trialAnnularProjection F hV p q v) =
      (f ((p : ℝ) / r^2) : ℂ) • trialAnnularProjection F hV p q v := by
  let N := F.number.P {((p+q : ℕ) : ℝ)}
  have h := DFunLike.congr_fun (trialAnnularProjection_commute F hV p q).eq v
  change trialAnnularProjection F hV p q v = (trialActiveCountSpectrum F hV).P {p} (N v) at h
  rw [h, trialAnnularCountWindow_count F hV f r hf p (N v)]
  rfl

theorem trialAnnularProjection_window (hf : ∀ x, |f x| ≤ 1) (p q : ℕ) (v : H.E) :
    trialAnnularProjection F hV p q (trialAnnularCountWindow F hV f r v) =
      (f ((p : ℝ) / r^2) : ℂ) • trialAnnularProjection F hV p q v := by
  let W := trialAnnularCountWindow F hV f r
  let P := trialAnnularProjection F hV p q
  have h : W.comp P = (f ((p : ℝ) / r^2) : ℂ) • P :=
    ContinuousLinearMap.ext (trialAnnularCountWindow_projection F hV f r hf p q)
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp,
    (trialAnnularProjection_selfAdjoint F hV p q).adjoint_eq,
    (trialAnnularCountWindow_selfAdjoint F hV f r hf).adjoint_eq,
    map_smulₛₗ, Complex.conj_ofReal, (trialAnnularProjection_selfAdjoint F hV p q).adjoint_eq] at h'
  exact DFunLike.congr_fun h' v

/-- Inserting the smooth count switch at both ends of the count sum
multiplies each row by its exact outgoing and incoming switch values. -/
theorem trialAnnularCountWindow_sum (hf : ∀ x, |f x| ≤ 1) (o i : ℕ)
    (A : (ℕ × ℕ) → Op H) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ z v, trialAnnularProjection F hV (z.1+o) z.2 (A z v) = A z v)
    (hBound : ∀ z v, ‖A z v‖ ^ 2 ≤ D^2 * ‖trialAnnularProjection F hV (z.1+i) z.2 v‖ ^ 2)
    (v : H.E) :
    HasSum (fun z : ℕ × ℕ =>
      (f (((z.1+o : ℕ) : ℝ) / r^2) : ℂ) • ((f (((z.1+i : ℕ) : ℝ) / r^2) : ℂ) • A z v))
      (trialAnnularCountWindow F hV f r (trialCountShiftSum F hV o i A hD hA hBound
        (trialAnnularCountWindow F hV f r v))) := by
  let W := trialAnnularCountWindow F hV f r
  have hSum := W.hasSum (trialCountShiftSum_hasSum F hV o i A hD hA hBound (W v)).1
  refine hSum.congr_fun fun z => ?_
  symm
  change W (A z (W v)) = _
  have hIn : A z (W v) = (f (((z.1+i : ℕ) : ℝ) / r^2) : ℂ) • A z v := calc
    _ = A z (trialAnnularProjection F hV (z.1+i) z.2 (W v)) :=
      (trialCountShift_inputProjection F hV i A hBound z (W v)).symm
    _ = _ := by
      rw [trialAnnularProjection_window F hV f r hf, map_smul,
        trialCountShift_inputProjection F hV i A hBound z v]
  rw [← hA z (W v), trialAnnularCountWindow_projection F hV f r hf, hA, hIn]

end QG.Scalar.Scattering
