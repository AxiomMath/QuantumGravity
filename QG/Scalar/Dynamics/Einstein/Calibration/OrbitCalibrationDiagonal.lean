import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen

/-! Differentiating the four paired slots and the three cubic
slots on a common argument. The trilinear coefficient itself varies
with the centre. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : E → E [×n]→L[ℝ] V}

def orbitDiagonal (F : E → E [×n]→L[ℝ] V) (x : E) : V := F x (fun _ => x)

def orbitSlot (x : E) (i : Fin n) (v : E) : Fin n → E := Function.update (fun _ => x) i v

set_option backward.isDefEq.respectTransparency false in
theorem orbit_diagonal_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (orbitDiagonal F) := by
  induction n with
  | zero =>
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) V Fin.elim0
    have he : orbitDiagonal F = ev ∘ F :=
      funext fun x => congrArg (F x) (Subsingleton.elim _ _)
    rw [he]
    exact ev.contDiff.comp hF
  | succ n ih =>
    let cur : (E [×(n+1)]→L[ℝ] V) →L[ℝ] E →L[ℝ] E [×n]→L[ℝ] V :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).toContinuousLinearEquiv.toContinuousLinearMap
    have hCur : ContDiff ℝ ∞ cur := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×(n+1)]→L[ℝ] V)
      (F := E →L[ℝ] E [×n]→L[ℝ] V) cur
    have hc : ContDiff ℝ ∞ (cur ∘ F) := hCur.comp hF
    have he : orbitDiagonal F = orbitDiagonal (fun x => cur (F x) x) := by
      funext x
      change F x (fun _ => x) = cur (F x) x (Fin.tail (fun _ => x))
      exact (congrArg (F x) (Fin.cons_self_tail (fun _ => x))).symm
    rw [he]
    exact ih (hc.clm_apply contDiff_id)

theorem orbit_diagonal_first (hF : ContDiff ℝ ∞ F) (x v : E) :
    fderiv ℝ (orbitDiagonal F) x v = fderiv ℝ F x v (fun _ => x) +
      ∑ i : Fin n, F x (orbitSlot x i v) := by
  have h := ((hF.differentiable (by simp) x).hasFDerivAt).continuousMultilinearMap_apply
    (g := fun _ => fun u => u) (g' := fun _ => ContinuousLinearMap.id ℝ E)
    (fun _ => hasFDerivAt_id x)
  unfold orbitDiagonal
  rw [h.fderiv]
  simp only [orbitSlot,add_apply,sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply]

private theorem orbit_slot_diff (hF : ContDiff ℝ ∞ F) (i : Fin n) (x v : E) :
    DifferentiableAt ℝ (fun y => F y (orbitSlot y i v)) x ∧
      ∀ w : E, fderiv ℝ (fun y => F y (orbitSlot y i v)) x w =
        fderiv ℝ F x w (orbitSlot x i v) +
        ∑ k : Fin n, if k = i then 0 else F x (Function.update (orbitSlot x i v) k w) := by
  let g (k : Fin n) (y : E) := orbitSlot y i v k
  let d (k : Fin n) : E →L[ℝ] E := if k = i then 0 else .id ℝ E
  have hd (k : Fin n) : HasFDerivAt (g k) (d k) x := by
    by_cases hk : k = i
    · subst k
      simpa only [g,d,orbitSlot,Function.update_self,ite_true] using hasFDerivAt_const v x (𝕜 := ℝ)
    · simp only [g,d,orbitSlot,Function.update_of_ne hk,ite_eq_right hk]
      exact hasFDerivAt_id x
  have h := (hF.differentiable (by simp) x).hasFDerivAt.continuousMultilinearMap_apply hd
  refine ⟨h.differentiableAt,fun w => ?_⟩
  change fderiv ℝ (fun y => F y (fun k => g k y)) x w = _
  rw [h.fderiv]
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.apply_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  by_cases hk : k = i
  · simp only [d,ite_eq_left hk,zero_apply,map_zero]
  · simp only [d,ite_eq_right hk,ContinuousLinearMap.id_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply]
    rfl

theorem orbit_second_apply {G : E → V} (hG : ContDiff ℝ ∞ G) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ G y v) x w = fderiv ℝ (fderiv ℝ G) x w v := by
  let ev := ContinuousLinearMap.apply ℝ V v
  have h : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  exact congrArg (fun A : E →L[ℝ] V => A w)
    (ev.hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv

theorem orbit_diagonal_second (hF : ContDiff ℝ ∞ F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (orbitDiagonal F)) x w v =
      (fderiv ℝ (fderiv ℝ F) x w v (fun _ => x) +
        ∑ k : Fin n, fderiv ℝ F x v (orbitSlot x k w)) +
      ∑ i : Fin n, (fderiv ℝ F x w (orbitSlot x i v) +
        ∑ k : Fin n, if k = i then 0 else F x (Function.update (orbitSlot x i v) k w)) := by
  let A (y : E) := fderiv ℝ F y v
  let B (i : Fin n) (y : E) := F y (orbitSlot y i v)
  have hA : ContDiff ℝ ∞ A := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hB (i : Fin n) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (B i) x :=
    (orbit_slot_diff hF i x v).1
  have he : (fun y => fderiv ℝ (orbitDiagonal F) y v) =
      fun y => orbitDiagonal A y + ∑ i, B i y := funext fun y => orbit_diagonal_first hF y v
  rw [← orbit_second_apply (orbit_diagonal_smooth hF), he,
    fderiv_fun_add ((orbit_diagonal_smooth hA).differentiable (by simp) x) (DifferentiableAt.fun_sum hB),
    fderiv_fun_sum hB, add_apply, sum_apply, orbit_diagonal_first hA]
  have hv : fderiv ℝ A x w = fderiv ℝ (fderiv ℝ F) x w v := orbit_second_apply hF x v w
  rw [hv]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (orbit_slot_diff hF i x v).2 w)

end QG.Scalar.Dynamics.Einstein
