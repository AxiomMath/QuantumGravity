import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseJointCore

/-! Passage of rapid comparisons from the common energy and number core. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- A rapid comparison of two unitaries on joint core columns holds on
every normalized response column at the same inverse-power rates. -/
theorem response_rapid_joint {c : Constants} {s : ResponseScale}
    {U V : ℕ → Unitary completedHilbert completedHilbert}
    (h : ∀ v : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy,
      ScaleColumn (base c).F.energy s 1 (fun n => (v n).1) →
      (∀ n, ∃ k, finiteCount (base c) k (v n).1) →
      ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖U n (v n).1 - V n (v n).1‖ ≤ (s.L n)^(-p))
    {v : ℕ → completedHilbert.E} (hv : ScaleColumn (base c).F.energy s 1 v)
    (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ‖U n (v n) - V n (v n)‖ ≤ (s.L n)^(-p) := by
  obtain ⟨u, hu, hCount, hApprox⟩ := hv.joint
  have hp' : 0 < p + 1 := by linarith
  filter_upwards [h u hu hCount (p + 1) hp', hApprox (p + 1) hp',
    s.large.eventually_ge_atTop 3] with n hCore hDist hl
  let l := s.L n
  let e := l^(-(p + 1))
  have hlpos : 0 < l := (by norm_num : (0 : ℝ) < 3).trans_le hl
  have hTriangle :
      ‖U n (v n) - V n (v n)‖ ≤
        ‖v n - (u n).1‖ + (‖U n (u n).1 - V n (u n).1‖ + ‖v n - (u n).1‖) := by
    have hBound := (norm_sub_le_norm_sub_add_norm_sub
      (U n (v n)) (U n (u n).1) (V n (v n))).trans (add_le_add le_rfl
        (norm_sub_le_norm_sub_add_norm_sub (U n (u n).1) (V n (u n).1) (V n (v n))))
    simpa only [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev (u n).1 (v n)] using hBound
  calc
    _ ≤ ‖v n - (u n).1‖ + (‖U n (u n).1 - V n (u n).1‖ + ‖v n - (u n).1‖) := hTriangle
    _ ≤ e + (e + e) := add_le_add hDist (add_le_add hCore hDist)
    _ = 3 * e := by ring
    _ ≤ l * e := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hlpos.le _)
    _ = l^(1 : ℝ) * e := by rw [Real.rpow_one]
    _ = _ := by dsimp only [e, l]; rw [← Real.rpow_add hlpos]; congr 1; ring

end QG.Scalar.Dynamics.Einstein
