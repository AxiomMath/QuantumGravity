import QG.Scalar.Scattering.Shifts.LateSpatialGeometry

/-! Local bounds for the tensor soft entry and the physical Jacobian product. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.LateSpatialZone
open ScalarModel

private theorem mark_norm_sq_floor (c : Constants) :
    LateFloor (region c) (fun _ z => ‖unitDirection (z.2.1 2)‖ ^ 2) := by
  refine ⟨1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with η hη z hz
  have hk : ‖z.2.1 2‖ ≠ 0 :=
    ((pow_pos hη.1 18).trans_le (hz.outgoing 2)).ne'
  have hunit : ‖unitDirection (z.2.1 2)‖ = 1 := by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hk]
  simpa only [pow_one, hunit, one_pow] using hη.2

theorem soft_local (c : Constants) (i : Fin 2) (a : Component) :
    LateLocal (region c) (fun _ z => Canonical.HardShift.soft z.2.1 i a) := by
  rcases a with ⟨j, k⟩ | a
  · let p (z : LateSpatialArgs) := Canonical.HardShift.nominal z.2.1 i
    let l (z : LateSpatialArgs) := unitDirection (z.2.1 2)
    let T (z : LateSpatialArgs) : Mat3 := Matrix.of fun u v => (p z).2 u * (p z).2 v
    have hp : LateLocal (region c) (fun _ z => p z) := nominal_local c i
    have hl : LateLocal (region c) (fun _ z => l z) := mark_local c
    have hP (u v : Axis) : LateLocal (region c) (fun _ z => Project (l z) u v) :=
      (LateLocal.const (kr u v)).sub
        (((hl.coord u).mul (hl.coord v)).div (hl.norm.pow 2) (mark_norm_sq_floor c))
    have hT (u v : Axis) : LateLocal (region c) (fun _ z => T z u v) :=
      (hp.snd.coord u).mul (hp.snd.coord v)
    have hPT (u v : Axis) : LateLocal (region c) (fun _ z => (Project (l z) * T z) u v) := by
      simp only [Matrix.mul_apply]
      exact LateLocal.sum Finset.univ (fun w => (hP u w).mul (hT w v))
    have hPTP : LateLocal (region c) (fun _ z => (Project (l z) * T z * Project (l z)) j k) := by
      simp only [Matrix.mul_apply]
      exact LateLocal.sum Finset.univ (fun w => (hPT j w).mul (hP w k))
    have htr : LateLocal (region c) (fun _ z => (Project (l z) * T z).trace) :=
      LateLocal.sum Finset.univ (fun w => hPT w w)
    have hTT : LateLocal (region c) (fun _ z => TTproject (l z) (T z) j k) :=
      hPTP.sub ((htr.div_const 2).mul (hP j k))
    have hden := hp.fst.sub (hp.snd.inner hl)
    exact (hden.inv (floor c fun _ _ hz => hz.soft i)).mul hTT
  · exact LateLocal.const 0

private theorem shell_jac_local (c : Constants) {n : ℕ}
    {f : ℝ → LateSpatialArgs → Shell n} (hf : LateLocal (region c) f)
    (hfloor : ∀ j, LateFloor (region c) (fun η z => ‖f η z j‖)) :
    LateLocal (region c) (fun η z => jac c (f η z)) ∧
      LateFloor (region c) (fun η z => jac c (f η z)) := by
  let K : ℝ := (2 * Real.pi) ^ 3 * 2
  have hK : 0 < K := mul_pos (pow_pos (mul_pos two_pos Real.pi_pos) 3) two_pos
  have hbar : 0 < c.hbar ^ 3 := pow_pos c.quantum 3
  have hrad (j : Fin n) : LateFloor (region c) (fun η z => K * ‖f η z j‖ / c.hbar ^ 3) :=
    ((LateFloor.const hK).mul (hfloor j)).div_const hbar
  constructor
  · exact LateLocal.prod Finset.univ fun j =>
      (((LateLocal.const K).mul (hf.leg j).norm).div_const (c.hbar ^ 3)).sqrt (hrad j)
  · exact LateFloor.prod Finset.univ fun j => (hrad j).sqrt

theorem jac_local (c : Constants) :
    LateLocal (region c) (fun _ z => jac c z.2.1 * jac c z.2.2) ∧
      LateFloor (region c) (fun _ z => jac c z.2.1 * jac c z.2.2) := by
  obtain ⟨hout, houtFloor⟩ :=
    shell_jac_local c (args c).snd.fst (fun j => floor c fun _ _ hz => hz.outgoing j)
  obtain ⟨hin, hinFloor⟩ :=
    shell_jac_local c (args c).snd.snd (fun j => floor c fun _ _ hz => hz.incoming j)
  exact ⟨hout.mul hin, houtFloor.mul hinFloor⟩

end QG.Scalar.Scattering.LateSpatialZone
