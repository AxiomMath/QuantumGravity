import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPaths
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitClips
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! The selected high projection on a moving count cut and its two physical
energy placements. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private narrowSquare narrowSquare_borel narrow_norm_le_one
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

set_option autoImplicit false

private theorem hit_contraction {X : Op completedHilbert} (hX : ‖X‖ ≤ 1)
    (v : completedHilbert.E) : ‖X v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using X.le_of_opNorm_le hX v

/-- The moving count cut loses at most six times the input tolerance
when replaced by its component in the selected high projection.
The same bound holds after any contraction. -/
theorem newton_hit_residual {c : Constants} (D : Bool → NewtonLocalGroup c)
    (i : Bool) (t : ℝ) (n : ℕ) (P R : Op completedHilbert) (u : completedHilbert.E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hP : IsStarProjection P) (hR : IsStarProjection R)
    (hu : ‖u‖ ≤ 1) (hInput : ‖u - P u‖ ≤ δ) :
    let y := (D i).flow t (if i then (D false).flow (-1/c.hbar) u else u)
    let A := newtonHitPath D i P t
    ‖y - newtonHitQ n y‖ ≤ 3*δ →
    ‖(1-R) * (newtonHitQ n * A * newtonHitQ n)‖ ≤ 2*δ →
    ‖(1-R) (newtonHitQ n y)‖ ≤ 6*δ ∧ ‖y‖ ≤ 1 ∧
      ∀ X : Op completedHilbert, ‖X‖ ≤ 1 →
        ‖X (newtonHitQ n y) - X ((R * newtonHitQ n) y)‖ ≤ 6*δ := by
  intro y A hTail hNear
  let U := (D false).flow (if i then -1/c.hbar else 0)
  let W := (D i).flow t
  let Q := newtonHitQ n
  have hy : y = W (U u) := by
    cases i
    · change (D false).flow t u = (D false).flow t ((D false).flow 0 u)
      rw [stone_zero (D false).stone]
    · rfl
  have hAy : A y = W (U (P u)) := by
    change W (U (P (U.symm (W.symm y)))) = _
    rw [hy, W.symm_apply_apply, U.symm_apply_apply]
  have hNorm : ‖y‖ ≤ 1 := by
    rw [hy, W.norm_map, U.norm_map]
    exact hu
  have hDefect : ‖y - A y‖ ≤ δ := by
    rw [hAy, hy, ← W.map_sub, ← U.map_sub, W.norm_map, U.norm_map]
    exact hInput
  have hA (v : completedHilbert.E) : ‖A v‖ ≤ ‖v‖ := by
    change ‖W (U (P (U.symm (W.symm v))))‖ ≤ ‖v‖
    rw [W.norm_map, U.norm_map]
    exact (hit_contraction hP.norm_le _).trans_eq (by rw [U.symm.norm_map, W.symm.norm_map])
  have hTail' : ‖y - A (Q y)‖ ≤ 4*δ := by
    rw [show y - A (Q y) = (y - A y) + A (y - Q y) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (by linarith only [hDefect, (hA _).trans hTail])
  let T : Op completedHilbert := (1-R) * (Q * A * Q)
  let F : Op completedHilbert := (1-R) * Q
  have hT : ‖T y‖ ≤ 2*δ :=
    (T.le_of_opNorm_le hNear y).trans (mul_le_of_le_one_right (by positivity) hNorm)
  have hF : ‖F (y - A (Q y))‖ ≤ 4*δ := by
    change ‖(1-R) (Q (y - A (Q y)))‖ ≤ _
    exact (hit_contraction hR.one_sub.norm_le _).trans
      ((hit_contraction (newtonHitQ_le n) _).trans hTail')
  have hSplit : (1-R) (Q y) = T y + F (y - A (Q y)) := by
    change F y = F (A (Q y)) + F (y - A (Q y))
    rw [map_sub]
    abel
  have hResidual : ‖(1-R) (Q y)‖ ≤ 6*δ := by
    rw [hSplit]
    exact (norm_add_le _ _).trans (by linarith only [hT, hF])
  refine ⟨hResidual, hNorm, fun X hX => ?_⟩
  change ‖X (Q y) - X (R (Q y))‖ ≤ _
  rw [← map_sub]
  exact (hit_contraction hX ((1-R) (Q y))).trans hResidual

/-- Both physical placements in the position test are contractions,
commute with the total count cutoff, and take values in energy band three. -/
theorem newton_hit_residual_placements (c : Constants) (s : Schedule)
    (j n : ℕ) (d : ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let P := E.P (newtonColourBand d 3)
    let M (b : Bool) := (if b then N else 1) * P
    ∀ b, ‖M b‖ ≤ 1 ∧ Commute (M b) (newtonHitQ n) ∧ P * M b = M b := by
  intro E N P M b
  let I := newtonColourBand d 3
  have hI : MeasurableSet I := measurableSet_Icc
  have hPP : P * P = P := by
    change E.P I * E.P I = E.P I
    rw [← E.inter I I hI hI, inter_self]
  have hPnorm : ‖P‖ ≤ 1 :=
    (show IsStarProjection P from ⟨hPP, E.symm I hI⟩).norm_le
  have hPQ : Commute (newtonHitQ n) P :=
    newton_hit_count_energy_commute n c.hbar hI
  have hN : IsBoundedBorel (narrowSquare c s j) := narrowSquare_borel c s j
  have hNnorm : ‖N‖ ≤ 1 := by
    refine boundedNorm E hN zero_le_one fun e => ?_
    rw [narrowSquare, norm_mul]
    simpa only [one_mul] using mul_le_mul (narrow_norm_le_one c s j e)
      (narrow_norm_le_one c s j e) (norm_nonneg _) zero_le_one
  have hNQ : Commute (newtonHitQ n) N :=
    bounded_commutes_of_events E _ (fun _ hJ => newton_hit_count_energy_commute n c.hbar hJ) hN
  have hPN : Commute P N := by
    show P * N = N * P
    apply ContinuousLinearMap.ext
    intro v
    change E.P I (E.bounded (narrowSquare c s j) v) =
      E.bounded (narrowSquare c s j) (E.P I v)
    rw [← boundedInd E hI, boundedMul E (indBB hI) hN, boundedMul E hN (indBB hI), mul_comm]
  cases b
  · change ‖(1 : Op completedHilbert) * P‖ ≤ 1 ∧
      Commute (1 * P) (newtonHitQ n) ∧ P * (1 * P) = 1 * P
    rw [one_mul]
    exact ⟨hPnorm, hPQ.symm, hPP⟩
  · change ‖N * P‖ ≤ 1 ∧ Commute (N * P) (newtonHitQ n) ∧ P * (N * P) = N * P
    refine ⟨(norm_mul_le _ _).trans ?_, hNQ.symm.mul_left hPQ.symm, ?_⟩
    · simpa only [one_mul] using mul_le_mul hNnorm hPnorm (norm_nonneg _) zero_le_one
    · rw [← mul_assoc, hPN.eq, mul_assoc, hPP]

end QG.Scalar.Laboratory
