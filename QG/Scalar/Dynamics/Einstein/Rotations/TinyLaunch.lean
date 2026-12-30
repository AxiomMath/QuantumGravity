import QG.Scalar.Dynamics.Einstein.Rotations.TinyCut
import QG.Scalar.Dynamics.Einstein.Rotations.TinyOrdinary
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! The scaled launch on a normalized Schwartz plane has two joint graph bounds. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields
open QG.Geometry (freeEnergy)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge)
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

/-- At strengths through `L^(-3/4)`, the comoving launch retains a factor
`L*b` on each vacuum-subtracted joint graph. Comparison with the ordinary
coherent column gains a further `L^(-3/4)`. -/
theorem tiny_launch_joint {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (m : ℕ) {n : ℕ} (z : Fin n → Label) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(-3/4 : ℝ) →
      let v := (x.F.scaling L).symm (x.J.symm (launch w (b • a) L))
      let E := S.jointEnergy c.hbar 1
      let M := C * (L*b) * (1+L*b)^(4*m+2)
      E.graphBound m (v - S.displacement ((L*b) • amplitude c.hbar a) S.vac) (M * L^(-3/4 : ℝ)) ∧
      E.graphBound m (v - S.vac) M := by
  let K := {a | a ∈ Submodule.span ℝ (range z) ∧ freeEnergy a = 1}
  have hK : IsCompact K := isCompact_freeEnergyUnitPlane c z
  obtain ⟨D, hD, hCut⟩ := tiny_cut_joint_difference A S B m hK
  obtain ⟨O, hO, hOrdinary⟩ := tiny_ordinary_joint_difference c S m hK
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  refine ⟨D + O, add_pos hD hO, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hCut] with L hL hAtCut
  intro a ha haEnergy b hb hbL v E M
  let r := L * b
  let ρ := L^(-3/4 : ℝ)
  let f := amplitude c.hbar a
  let u := S.displacement (r • f) S.vac
  let p := (1+r)^(4*m+2)
  have haK : a ∈ K := ⟨ha, haEnergy⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 0 < r := mul_pos hL₀ hb
  have hρ : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hStrength : |r| ≤ L^(1/4 : ℝ) := by
    rw [abs_of_pos hr]
    calc
      r ≤ L * L^(-3/4 : ℝ) := mul_le_mul_of_nonneg_left hbL hL₀.le
      _ = L^(1 : ℝ) * L^(-3/4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hGround : x.J (S.scaling L S.vac) = x.o := by rw [S.scaling_vac hL₀, ← ho, hJ]
  have hLaunch : launch w (b • a) L = x.J (A.W S B (dilate L (r • f)) (S.scaling L S.vac)) := by
    rw [launch, amplitude_smul_label]
    change w.W (L • dilate L (b • f)) x.o = _
    rw [← show dilate L (L • (b • f)) = L • dilate L (b • f) from dilate_smul_amp L L _,
      smul_smul, ← hGround]
    exact field_action x A S B hx w (dilate_valid hL₀ (line_valid (amplitude_valid c.quantum a) r)) _
  have hv : v = (S.scaling L).symm (A.W S B (dilate L (r • f)) (S.scaling L S.vac)) := by
    dsimp only [v]
    rw [hLaunch, LinearIsometryEquiv.symm_apply_apply, hF]
    rfl
  have hClose : E.graphBound m (v - u) (D * r * p * ρ) := by
    rw [hv]
    simpa only [abs_of_pos hr] using hAtCut a haK r hStrength
  have hOrd : E.graphBound m (u - S.vac) (O * r * (1+r)^(2*m)) := by
    simpa only [abs_of_pos hr] using hOrdinary a haK r
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hPow : (1+r)^(2*m) ≤ p := pow_le_pow_right₀ (le_add_of_nonneg_right hr.le) (by omega)
  change E.graphBound m (v - u) (M * ρ) ∧ E.graphBound m (v - S.vac) M
  refine ⟨bound_enlarge hClose ?_, ?_⟩
  · change D * r * p * ρ ≤ (D+O) * r * p * ρ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hO.le) hr.le) hp) (by positivity)
  · rw [show v - S.vac = (v - u) + (u - S.vac) by abel]
    refine bound_enlarge (bound_add hClose hOrd) ?_
    calc
      _ ≤ D * r * p + O * r * p := add_le_add
        (mul_le_of_le_one_right (by positivity) hρ) (mul_le_mul_of_nonneg_left hPow (by positivity))
      _ = M := by change _ = (D+O) * r * p; ring

end QG.Scalar.Dynamics.Einstein
