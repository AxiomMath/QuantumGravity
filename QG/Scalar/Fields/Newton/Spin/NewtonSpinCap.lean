import QG.Scalar.Fields.Newton.Spin.NewtonAnnularCoherent
import QG.Boson.GraphCore

/-! Joint energy and number cutoffs on the physical annular changed-leg wave. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering FittedCartesianSymmetry

set_option autoImplicit false

/-- The energy and number of the two unchanged groups of legs. -/
def newtonSpinSpectatorEnergy (t : ℝ) {s d : ℕ} (z : Spectator s d) : ℝ :=
  (freeTotal t z.1.1.1).1 + (d:ℝ) + ((freeTotal t z.1.2).1 + (s:ℝ))

theorem newton_spin_spectator_nonneg {t : ℝ} (ht : 0 < t) {s d : ℕ}
    (z : Spectator s d) : 0 ≤ newtonSpinSpectatorEnergy t z := by
  simp only [newtonSpinSpectatorEnergy, freeTotal_time]
  refine add_nonneg (add_nonneg ?_ (Nat.cast_nonneg d)) (add_nonneg ?_ (Nat.cast_nonneg s))
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg ht.le (norm_nonneg _)
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg ht.le (norm_nonneg _)

private theorem newton_spin_shell_energy (t : ℝ) {s d k : ℕ} (z : Spectator s d × Shell k) :
    (shellEnergy t 1).value (s+k+d) (shellTuple z) =
      newtonSpinSpectatorEnergy t z.1 + (shellEnergy t 1).value k z.2 := by
  simp only [shellEnergy_value, shellTuple, newtonSpinSpectatorEnergy, freeTotal_time,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, Nat.cast_add, mul_one]
  abel

/-- The joint cut vanishes above its spectator threshold and leaves the
annular wave unchanged when the cap also pays for all changed legs. -/
theorem newton_spin_cap {H : Hilbert} (S : Sectors H) (h : ℝ) {V : Set Space3}
    (hV : MeasurableSet V) {t R : ℝ} (ht : 0 < t) (hR : ∀ x ∈ V, ‖x‖ ≤ R)
    (s d k : ℕ) (b : ℝ) (v : H.E) :
    let A := trialAnnularFockChangedLegInput (S.fock h) hV s d k
    let P := (S.jointEnergy t 1).P (Set.Iic b)
    ∀ᵐ z ∂(spectatorMeasure V s d).prod (volume : Measure (Shell k)),
      (b < newtonSpinSpectatorEnergy t z.1 → A (P v) z = 0) ∧
        (newtonSpinSpectatorEnergy t z.1 + (k:ℝ)*(1+t*R) ≤ b → A (P v) z = A v z) := by
  intro A P
  dsimp only [A]
  have hProjection : ∀ᵐ y : Shell (s+k+d) ∂volume,
      S.wave (s+k+d) (P v) y =
        if (shellEnergy t 1).value (s+k+d) y ≤ b then S.wave (s+k+d) v y else 0 := by
    simpa only [P, Sectors.jointEnergy, mem_Iic] using
      (shellEnergy t 1).spectral_event S (Iic b) measurableSet_Iic (s+k+d) v
  filter_upwards [changedLegInput_ae (S.fock h) hV s d k (P v),
    changedLegInput_ae (S.fock h) hV s d k v,
    shellTuple_pull_ae hV s d k hProjection] with z hCut hInput hWave
  by_cases hActive : Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+k)
  · have hWave := hWave hActive
    have hLower : 0 ≤ (shellEnergy t 1).value k z.2 := by
      change 0 ≤ ∑ i : Fin k, (t * ‖z.2 i‖ + 1)
      exact Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg ht.le (norm_nonneg _)) zero_le_one
    have hUpper : (shellEnergy t 1).value k z.2 ≤ (k:ℝ)*(1+t*R) := calc
      _ ≤ ∑ _i : Fin k, (1+t*R) := by
        change (∑ i : Fin k, (t * ‖z.2 i‖ + 1)) ≤ _
        apply Finset.sum_le_sum
        intro i _
        have hi := hR (z.2 i) (by simpa only [Fin.append_right] using hActive (i.natAdd s))
        rw [add_comm (t * ‖z.2 i‖) 1]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi ht.le)
      _ = _ := by simp [mul_add]
    constructor
    · intro hOut
      have hOutside : ¬ (shellEnergy t 1).value (s+k+d) (shellTuple z) ≤ b := by
        rw [newton_spin_shell_energy]
        exact not_le.mpr (hOut.trans_le (le_add_of_nonneg_right hLower))
      apply PiLp.ext
      intro e
      rw [hCut e, inputWave, ite_eq_left hActive]
      simp only [Sectors.fock, hWave, ite_eq_right hOutside, PiLp.zero_apply, Pi.zero_apply, mul_zero]
    · intro hPay
      have hInside : (shellEnergy t 1).value (s+k+d) (shellTuple z) ≤ b := by
        rw [newton_spin_shell_energy]
        exact (add_le_add le_rfl hUpper).trans hPay
      apply PiLp.ext
      intro e
      rw [hCut e, hInput e]
      simp only [inputWave, ite_eq_left hActive, Sectors.fock, hWave, ite_eq_left hInside]
  · constructor
    · intro _
      apply PiLp.ext
      intro e
      simp only [hCut e, inputWave, ite_eq_right hActive, PiLp.zero_apply]
    · intro _
      apply PiLp.ext
      intro e
      simp only [hCut e, hInput e, inputWave, ite_eq_right hActive]

end QG.Scalar.Fields
