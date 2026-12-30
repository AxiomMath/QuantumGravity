import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs
import QG.Scalar.Laboratory.Newton.Densities.NewtonUniformJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonJetComposition
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

/-! Uniform jets of the angular multiplier on a parameter ball. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private prepend prepend_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients
open private softGamma from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

private theorem strong_reading_pair {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    ∃ Q : E →L[ℝ] E →L[ℝ] ℝ, ∀ x, Q x x = newtonStrongReading hL hr hκ hw hW x := by
  exact ⟨(2 : ℝ)⁻¹ • trialWeakPhasePair.comp (newtonEnergyMultiplier hL hr hκ hw hW),
    fun _ => rfl⟩

private theorem activation_pair {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) {L : ℝ} (hL : 0 < L) (k : Fin 7) :
    ∃ Q : E →L[ℝ] E →L[ℝ] ℝ, ∀ x, Q x x = highPhaseActivation d F i hL k x := by
  unfold highPhaseActivation
  apply strong_reading_pair

private theorem gamma_outer_jets (B : ℝ) :
    ∃ A > (0 : ℝ), ∀ x ∈ Icc (-B) B,
      NewtonJets 3 x (fun t => softGamma t ^ 2 - 1) A := by
  let ψ (t : ℝ) := softGamma t ^ 2 - 1
  have hψ : ContDiff ℝ ∞ ψ := by
    unfold ψ softGamma
    exact ((Real.smoothTransition.contDiff.comp (by fun_prop)).pow 2).sub contDiff_const
  have hBound (i : Fin 4) :
      ∃ A ≥ (0 : ℝ), ∀ x ∈ Icc (-B) B, ‖iteratedFDeriv ℝ i.val ψ x‖ ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      ((hψ.continuous_iteratedFDeriv (show (i.val : ℕ∞ω) ≤ ∞ by simp)).continuousOn)
    exact ⟨max 0 A, le_max_left _ _, fun x hx => (hA x hx).trans (le_max_right _ _)⟩
  choose A hA h using hBound
  let C := 1 + ∑ i, A i
  have hSum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  refine ⟨C, by dsimp only [C]; positivity, fun x hx => ⟨hψ, ?_⟩⟩
  intro i hi
  let j : Fin 4 := ⟨i, by omega⟩
  exact (h j x hx).trans ((Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- A bound for the quartic deficit on the twelvefold ball controls the
first three derivatives of the normalized angular multiplier on the unit ball. -/
theorem high_angular_gamma (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ)
      {L : ℝ} (hL : 0 < L) {ε : ℝ}, 0 < ε → ∀ (T : P →L[ℝ] ↥freeSpace),
      let p k (z : P) := highPhaseActivation d F i hL k (T z)
      let D (z : P) := (p 2 z)^2 - ((p 4 z)^2 + (p 5 z)^2 + (p 6 z)^2)
      (∀ z, ‖z‖ ≤ 12 → |D z| ≤ B * ε) →
      ∀ u, ‖u‖ ≤ 1 → NewtonJets 3 u (fun z => softGamma (D z / ε) ^ 2 - 1) C := by
  obtain ⟨K, hK, hJets⟩ := newton_uniform_jets (E := P) (F := ℝ)
    (show (0 : ℝ) < 12 by norm_num) 3
  obtain ⟨A, hA, hOuter⟩ := gamma_outer_jets B
  have hMax : 0 < max 1 (K * B) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨((3 : ℕ).factorial : ℝ) * A * (max 1 (K * B))^3, by positivity, ?_⟩
  intro c M d F i L hL ε hε T p D hD u hu
  choose Q hQ using activation_pair d F i hL
  let square (k : Fin 7) : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
    prepend (Q k) (prepend (Q k) (ContinuousMultilinearMap.uncurry0 ℝ E 1))
  let form : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => P) ℝ :=
    (ε⁻¹ • (square 2 - (square 4 + square 5 + square 6))).compContinuousLinearMap (fun _ => T)
  let g (z : P) := D z / ε
  have hDiag : g = fun z => form (fun _ => z) := by
    funext z
    simp [g, form, square, prepend_apply, Fin.tail_def, hQ, D, p, pow_two, div_eq_mul_inv, mul_comm]
  have hInc : NewtonIncrements 4 (fun _ => g) := newton_increments_constant form hDiag
  have hBall (z : P) (hz : ‖z‖ ≤ 12) : ‖g z‖ ≤ B := by
    rw [Real.norm_eq_abs, show g z = D z / ε from rfl, abs_div, abs_of_pos hε]
    exact (div_le_iff₀ hε).2 (hD z hz)
  have hu' : ‖u‖ ≤ (12 : ℝ) / 12 := by norm_num; exact hu
  have hInner : NewtonJets 3 u g (K * B) := by
    apply hJets hB.le (d := 4) (fun _ => g) _ (fun _ => hBall) 0 u hu'
    intro n
    obtain ⟨p, hp⟩ := hInc n
    exact ⟨p.toMultilinearMap, hp⟩
  have hInside : g u ∈ Icc (-B) B :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hBall u (hu.trans (by norm_num)))
  exact (hOuter (g u) hInside).comp hInner

end QG.Scalar.Fields
