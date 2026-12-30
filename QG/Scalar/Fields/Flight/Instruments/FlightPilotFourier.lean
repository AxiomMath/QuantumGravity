import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinary
import QG.Scalar.Measurements.Stations.Cells.StationColumnEvolution
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import Mathlib.Analysis.Convex.TotallyBounded

/-! The idle lift preserves the pilot Fourier comparison and compact output sets. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition Canonical.Stations QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x} {l : ℝ}

private def pilotFourierCoeff (A : Arm w l) (m : ℕ) (j : Fin A.P) : ℂ :=
  (A.weights j / Real.sqrt A.P : ℝ) * cis (-2*Real.pi*m*j.val/A.P)

private theorem pilotFourier_mass (A : Arm w l) (m : ℕ) :
    ∑ j, ‖pilotFourierCoeff A m j‖ ≤ 1 := by
  have hP : 0 < Real.sqrt (A.P : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr A.levels_positive)
  have hCoeff (j : Fin A.P) : ‖pilotFourierCoeff A m j‖ = |A.weights j| / Real.sqrt A.P := by
    simp only [pilotFourierCoeff, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hP.le]
  simp_rw [hCoeff]
  rw [← Finset.sum_div, div_le_iff₀ hP, one_mul]
  simpa [sq_abs, A.normalized.1] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin A.P => |A.weights j|) (fun _ => 1)

private theorem pilotFourier_idle_apply (A : Arm w l) {K Y : Hilbert} (J : Split x.H K Y)
    (U : Fin A.P → Unitary x.H x.H) {m : ℕ} (hm : m < A.P) (v : Y.E) :
    J.left.pull (pilotOrdinaryBranch A U m) v =
      ∑ j, pilotFourierCoeff A m j • stationPrefixIdleLift J (U j) v := by
  simp only [pilotOrdinaryBranch, ite_eq_left hm, map_sum, map_smul, sum_apply, smul_apply,
    ← stationPrefixIdleLift_op, pilotFourierCoeff]
  rfl

theorem flight_pilot_fourier {c : Constants} {x : Realized c} {w : Field x}
    {l : ℝ} (A : Arm w l) {K Y : Hilbert} (J : Split x.H K Y)
    (U V : Fin A.P → Unitary x.H x.H) (m : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (v : Y.E)
    (h : ∀ j, ‖stationPrefixIdleLift J (U j) v - stationPrefixIdleLift J (V j) v‖ ≤ ε) :
    let X := J.left.pull (pilotOrdinaryBranch A U m)
    let Z := J.left.pull (pilotOrdinaryBranch A V m)
    ‖X‖ ≤ 1 ∧ ‖X v - Z v‖ ≤ ε := by
  dsimp only
  by_cases hm : m < A.P
  · have hMass := pilotFourier_mass A m
    refine ⟨?_, ?_⟩
    · refine (pullNorm J.left.toOperation _).trans ?_
      rw [pilotOrdinaryBranch, ite_eq_left hm]
      change ‖∑ j, pilotFourierCoeff A m j • unitaryOp (U j)‖ ≤ 1
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => ?_)).trans hMass)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (stationUnitaryNorm (U j))
    · rw [pilotFourier_idle_apply A J U hm, pilotFourier_idle_apply A J V hm,
        ← Finset.sum_sub_distrib]
      simp only [← smul_sub]
      have hBound : (∑ j, ‖pilotFourierCoeff A m j‖ * ε) ≤ ε := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left hε hMass
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => ?_)).trans hBound)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
  · simp only [pilotOrdinaryBranch, ite_eq_right hm, map_zero, zero_apply, sub_zero, norm_zero]
    exact ⟨zero_le_one, hε⟩

theorem flight_pilot_outputs {c : Constants} {x : Realized c} {w : Field x}
    {K Y : Hilbert} (J : Split x.H K Y) {V : Set Y.E} (hV : IsCompact V) :
    ∃ Z : Set Y.E, IsCompact Z ∧ ∀ {l : ℝ} (A : Arm w l)
      (U : Fin A.P → Unitary x.H x.H) (m : ℕ) (v : Y.E),
      (∀ j, stationPrefixIdleLift J (U j) v ∈ V) → J.left.pull (pilotOrdinaryBranch A U m) v ∈ Z := by
  let F (p : ℂ × Y.E) : Y.E := p.1 • p.2
  let S : Set Y.E := insert 0 (F '' (Metric.closedBall (0 : ℂ) 1 ×ˢ V))
  have hContinuous : Continuous F := by unfold F; fun_prop
  have hS : IsCompact S :=
    (((isCompact_closedBall (0 : ℂ) 1).prod hV).image hContinuous).insert 0
  let Z := closure (convexHull ℝ S)
  have hZ : IsCompact Z := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hS.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
  have hZero : (0 : Y.E) ∈ convexHull ℝ S := subset_convexHull ℝ S (mem_insert _ _)
  refine ⟨Z, hZ, ?_⟩
  intro l A U m v h
  by_cases hm : m < A.P
  · rw [pilotFourier_idle_apply A J U hm]
    let z := pilotFourierCoeff A m
    let p (j : Fin A.P) := stationPrefixIdleLift J (U j) v
    let phase (j : Fin A.P) := z j / (‖z j‖ : ℂ)
    have hPhase (j : Fin A.P) : phase j ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [phase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hz : ‖z j‖ = 0
      · simp [hz]
      · rw [div_self hz]
    have hScale (j : Fin A.P) : ‖z j‖ • (phase j • p j) = z j • p j := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      by_cases hz : z j = 0
      · simp [phase, hz]
      · have hNorm : (‖z j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        congr 1
        exact (mul_comm _ _).trans (div_mul_cancel₀ (z j) hNorm)
    let a (j : Option (Fin A.P)) : ℝ := j.elim (1 - ∑ k, ‖z k‖) (fun k => ‖z k‖)
    let y (j : Option (Fin A.P)) : Y.E := j.elim 0 (fun k => phase k • p k)
    have hNonneg (j : Option (Fin A.P)) (_ : j ∈ Finset.univ) : 0 ≤ a j := by
      cases j with
      | none => exact sub_nonneg.mpr (pilotFourier_mass A m)
      | some k => exact norm_nonneg _
    have hTotal : ∑ j, a j = 1 := by
      rw [Fintype.sum_option]
      dsimp only [a, Option.elim]
      ring
    have hPoints (j : Option (Fin A.P)) (_ : j ∈ Finset.univ) : y j ∈ convexHull ℝ S := by
      cases j with
      | none => exact hZero
      | some k =>
        exact subset_convexHull ℝ S
          (mem_insert_of_mem _ ⟨(phase k, p k), ⟨hPhase k, h k⟩, rfl⟩)
    have hSum := (convex_convexHull ℝ S).sum_mem hNonneg hTotal hPoints
    rw [Fintype.sum_option] at hSum
    simp only [a, y, Option.elim, smul_zero, zero_add, hScale] at hSum
    exact subset_closure hSum
  · rw [pilotOrdinaryBranch, ite_eq_right hm, map_zero, zero_apply]
    exact subset_closure hZero

end QG.Scalar.Fields
