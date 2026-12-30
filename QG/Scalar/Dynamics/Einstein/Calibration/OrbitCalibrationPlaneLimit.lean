import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneProjection
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalAdjoint
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The fixed-annulus plane limit, including uniform convergence in an open slot. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private orbitPlaneContinuous orbit_plane_form_localizer from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneProjection
open private calibration_annular_wave_bound orbit_calibration_cut_valid orbit_calibration_screen_point
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

private theorem orbit_plane_localized_tuple_tendsto {j : ℕ} (s : Fin 3 → Index j)
    (p : Space3) (z : Fin 3 → E) :
    Tendsto (fun ℓ : ℝ => fun t => orbitCalibrationLocalizer (radius (s t)) ℓ p (z t)) atTop
      (𝓝 (fun t => orbitCalibrationAnnularCut (radius (s t)) (z t))) :=
  tendsto_pi_nhds.mpr fun t => orbit_calibration_localizer_tendsto (radius_pos (s t)) p (z t)

private theorem plane_slot_update (L : Fin 3 → E →L[ℝ] E) (z : Fin 3 → E) (i : Fin 3) (v : E) :
    (fun t => L t (Function.update z i v t)) = Function.update (fun t => L t (z t)) i (L i v) := by
  funext t
  by_cases ht : t = i
  · subst t
    simp only [Function.update_self]
  · simp only [Function.update_of_ne ht]

private theorem plane_localizer_dual_uniform {R : ℝ} (hR : 0 < R) (p : Space3)
    (f : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ v : E,
      |f (orbitCalibrationLocalizer R ℓ p v) - f (orbitCalibrationAnnularCut R v)| ≤ ε * ‖v‖ := by
  filter_upwards [orbit_calibration_local_dual_uniform hR p f hε, eventually_gt_atTop (0 : ℝ)]
    with ℓ h ℓpos
  intro v
  have hv := screen_valid v
  have hW := (calibration_annular_wave_bound R ℓpos p hv).1
  have hP := orbit_calibration_cut_valid R hv
  have hLocal : orbitCalibrationLocalizer R ℓ p v = orbitPoint hW :=
    (congrArg (orbitCalibrationLocalizer R ℓ p) (orbit_calibration_screen_point v).symm).trans
      (orbit_calibration_localizer_apply R ℓpos p hv hW)
  have hCut : orbitCalibrationAnnularCut R v = orbitPoint hP :=
    (congrArg (orbitCalibrationAnnularCut R) (orbit_calibration_screen_point v).symm).trans
      (orbit_calibration_cut_apply R hv hP)
  rw [hLocal, hCut, ← orbit_screen_norm v]
  exact h _ hv hW hP

private theorem plane_functionals_eventually_close {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {u : ℝ → H →L[ℝ] ℝ} {a : H →L[ℝ] ℝ}
    (hu : Tendsto u atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ‖u ℓ - a‖ < ε :=
  (tendsto_iff_norm_sub_tendsto_zero.mp hu).eventually (gt_mem_nhds hε)

/-- At fixed assigned annuli and position, replacing the localized outputs
by the annular projections converges uniformly on the unit ball of any
one input, with the other two held fixed. -/
theorem orbit_plane_form_open_slot_limit {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (p : Space3) (z : Fin 3 → E) (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (hℓ : 0 < ℓ) (v : E),
      |orbitPlaneForm c s hℓ p (Function.update z i v) -
        orbitPlaneProjection c s (Function.update z i v)| ≤ ε * ‖v‖ := by
  let F := orbitPlaneContinuous c s
  let C := (F.curryMid i).flipMultilinear
  let L (a : Fin 3 → E) : E →L[ℝ] ℝ := C (i.removeNth a)
  let K (ℓ : ℝ) (t : Fin 3) := orbitCalibrationLocalizer (radius (s t)) ℓ p
  let P (t : Fin 3) := orbitCalibrationAnnularCut (radius (s t))
  let A (ℓ : ℝ) (t : Fin 3) := K ℓ t (z t)
  let B (t : Fin 3) := P t (z t)
  have hL : Continuous L := C.cont.comp (continuous_pi fun k => continuous_apply (i.succAbove k))
  have hCurry (a : Fin 3 → E) (v : E) : L a v = F (Function.update a i v) := by
    simp only [L, C, ContinuousLinearMap.flipMultilinear_apply_apply,
      ContinuousMultilinearMap.curryMid_apply, Fin.insertNth_removeNth]
  have hStrong : Tendsto (fun ℓ => L (A ℓ)) atTop (𝓝 (L B)) :=
    (hL.tendsto B).comp (orbit_plane_localized_tuple_tendsto s p z)
  have hHalf := half_pos hε
  have hClose := plane_functionals_eventually_close hStrong hHalf
  have hDual := plane_localizer_dual_uniform (radius_pos (s i)) p (L B) hHalf
  filter_upwards [hClose, hDual] with ℓ h₁ h₂
  intro hℓ v
  have hLeft : orbitPlaneForm c s hℓ p (Function.update z i v) = L (A ℓ) (K ℓ i v) := calc
    _ = F (fun t => K ℓ t (Function.update z i v t)) := orbit_plane_form_localizer c s hℓ p _
    _ = F (Function.update (A ℓ) i (K ℓ i v)) := congrArg (fun a => F a) (plane_slot_update (K ℓ) z i v)
    _ = _ := (hCurry (A ℓ) (K ℓ i v)).symm
  have hRight : orbitPlaneProjection c s (Function.update z i v) = L B (P i v) := calc
    _ = F (fun t => P t (Function.update z i v t)) := rfl
    _ = F (Function.update B i (P i v)) := congrArg (fun a => F a) (plane_slot_update P z i v)
    _ = _ := (hCurry B (P i v)).symm
  have hK : ‖K ℓ i v‖ ≤ ‖v‖ := (K ℓ i).le_opNorm v |>.trans
    (mul_le_of_le_one_left (norm_nonneg _) (orbit_calibration_localizer_norm (radius (s i)) ℓ p))
  have hFirst : |L (A ℓ) (K ℓ i v) - L B (K ℓ i v)| ≤ (ε / 2) * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    change ‖(L (A ℓ) - L B) (K ℓ i v)‖ ≤ _
    exact ((L (A ℓ) - L B).le_opNorm (K ℓ i v)).trans (mul_le_mul h₁.le hK (norm_nonneg _) hHalf.le)
  have hSecond : |L B (K ℓ i v) - L B (P i v)| ≤ (ε / 2) * ‖v‖ := h₂ v
  rw [hLeft, hRight, show L (A ℓ) (K ℓ i v) - L B (P i v) =
    (L (A ℓ) (K ℓ i v) - L B (K ℓ i v)) + (L B (K ℓ i v) - L B (P i v)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))

/-- The localized plane form at a fixed physical triple tends to the
projected form. The extension at nonpositive widths is zero. -/
theorem orbit_plane_form_fixed_tendsto {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (p : Space3) (z : Fin 3 → E) :
    Tendsto (fun ℓ : ℝ => if hℓ : 0 < ℓ then orbitPlaneForm c s hℓ p z else 0)
      atTop (𝓝 (orbitPlaneProjection c s z)) := by
  have h := ((orbitPlaneContinuous c s).cont.tendsto _).comp (orbit_plane_localized_tuple_tendsto s p z)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  rw [dite_eq_left hℓ]
  exact (orbit_plane_form_localizer c s hℓ p z).symm

/-- Diagonal specialization of the fixed-annulus plane limit. -/
theorem orbit_plane_form_diagonal_tendsto {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (p : Space3) (x : E) :
    Tendsto (fun ℓ : ℝ => if hℓ : 0 < ℓ then orbitPlaneForm c s hℓ p (fun _ => x) else 0)
      atTop (𝓝 (orbitPlaneProjection c s (fun _ => x))) :=
  orbit_plane_form_fixed_tendsto c s p (fun _ => x)

end QG.Scalar.Dynamics.Einstein
