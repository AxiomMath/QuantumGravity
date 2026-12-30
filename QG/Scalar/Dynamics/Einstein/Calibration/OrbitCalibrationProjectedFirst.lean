import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedSymmetry
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneAverage
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinUnit

/-! On the cutoff plateau the four pair slots cancel the derivative of
the clip. The three remaining slots give the symmetric physical cubic. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private taper_diag_deriv from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClip
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

def orbitCovered (j : ℕ) (x : E) : Prop :=
  orbitClip j x * (orbitTaperForm j 0 x x)^2 = 1 ∧
  fderiv ℝ (fun y => orbitClip j y * (orbitTaperForm j 0 y y)^2) x = 0

theorem orbit_pair_cancel {j : ℕ} {x : E} (h : orbitCovered j x) (v : E) :
    fderiv ℝ (orbitClip j) x v * (orbitTaperForm j 0 x x)^2 +
      orbitClip j x * (4 * (orbitTaperForm j 0 x v * orbitTaperForm j 0 x x)) = 0 := by
  have hA := taper_diag_deriv j 0 x
  have hD := ((orbit_clip_smooth j).differentiable (by simp) x).hasFDerivAt.mul (hA.mul hA)
  change HasFDerivAt (fun y => orbitClip j y * (orbitTaperForm j 0 y y * orbitTaperForm j 0 y y))
    _ x at hD
  have he := h.2
  simp_rw [pow_two] at he
  rw [hD.fderiv] at he
  have hv := congrArg (fun f : E →L[ℝ] ℝ => f v) he
  simp only [add_apply,smul_apply,zero_apply,smul_eq_mul,Pi.mul_apply] at hv
  linarith only [hv]

theorem orbit_projected_slot (c : Constants) (j : ℕ) (x v : E) (i : Fin 3) :
    orbitProjected c j (orbitSlot x i v) = orbitProjected c j (orbitSlot x 2 v) := by
  have he : orbitSlot x i v = orbitSlot x (2:Fin 3) v ∘ Equiv.swap 2 i := by
    funext k
    by_cases hk : k = i
    · simp only [hk,Function.comp_apply,Equiv.swap_apply_right,orbitSlot,Function.update_self]
    · have hki : Equiv.swap (2:Fin 3) i k ≠ 2 :=
        fun he => hk ((Equiv.swap 2 i).injective (he.trans (Equiv.swap_apply_right 2 i).symm))
      simp only [orbitSlot,Function.comp_apply,Function.update_of_ne hk,Function.update_of_ne hki]
  rw [he,orbit_projected_symm]

theorem orbit_first_limit (c : Constants) (j : ℕ) (x : E) (hx : orbitCovered j x)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) :
    Tendsto (fun n => fderiv ℝ (orbitUnit c j (hl n)) x (v n) -
      3 * orbitProjected c j (orbitSlot x 2 (v n))) atTop (𝓝 0) := by
  let q := orbitTaperForm j 0 x x
  let P := orbitProjected c j (fun _ => x)
  let d := fderiv ℝ (orbitClip j) x
  have hD : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖d (v n)‖) :=
    isBoundedUnder_of ⟨‖d‖,fun n => (d.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hv n))⟩
  have hDiag := (orbit_anchor_diag_limit c j x hl hℓ).sub_const (q^2*P)
  rw [show orbitTaperForm j 0 x x ^2 * orbitProjected c j (fun _ => x) - q^2*P = 0 from sub_self _] at hDiag
  have hPair := tendsto_finsetSum (Finset.univ : Finset (Fin 4))
    (fun i _ => orbit_anchor_pair_limit c j x i hl hℓ v hv)
  have hPlane := tendsto_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => orbit_anchor_plane_limit c j x i hl hℓ v hv)
  have hS := (hDiag.zero_mul_isBoundedUnder_le hD).add ((hPair.add hPlane).const_mul (orbitClip j x))
  simp only [Finset.sum_const_zero,add_zero,mul_zero] at hS
  refine hS.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [orbit_unit_first]
  simp only [Finset.sum_sub_distrib,orbit_projected_slot c j x (v n),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  dsimp only [q,P,d]
  linear_combination
    -orbitProjected c j (fun _ => x) * orbit_pair_cancel hx (v n) -
    3 * orbitProjected c j (orbitSlot x 2 (v n)) * hx.1

end QG.Scalar.Dynamics.Einstein
