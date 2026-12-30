import QG.Approximation.GramKernels.RotatedShift
import QG.Approximation.GramKernels.RadialScalar

/-! The zero occupation has the required Gaussian overlap for every resolution of the actual Schrödinger system. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

theorem skew_ray (a : Label) (t : ℝ) : B.skew a (t • a) = 0 := by
  simp only [Resolution.skew,Prod.smul_fst,Prod.smul_snd,project_smul,real_inner_smul_right]
  rw [real_inner_comm,sub_self]

theorem skew_turn (a : Label) (t : ℝ) :
    B.skew (phaseTurn a) (t • a) = -(t * (‖B.project a.1‖^2 + ‖B.project a.2‖^2)) := by
  simp only [phaseTurn,Resolution.skew,Prod.smul_fst,Prod.smul_snd,project_smul,project_neg,
    inner_neg_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem ray_equation {a : Label} (hx : Graph ((finiteCut hh B U).X a) x u)
    (hy : Graph ((finiteCut hh B U).X (phaseTurn a)) x (Complex.I • u))
    (t : ℝ) : HasDerivAt (fun r : ℝ => ⟪x,disp hh B U (r • a) x⟫_ℂ)
      (2 * (t:ℂ) * siteForm h B a a * ⟪x,disp hh B U (t • a) x⟫_ℂ) t := by
  have he := rotate_shift hh B U hx hy hx hy (t • a)
  rw [inner_smul_left,Complex.conj_I,skew_ray,Complex.ofReal_zero,skew_turn] at he
  have hv := site_shift hh B U hx hx (t • a)
  rw [skew_ray,Complex.ofReal_zero,zero_mul,sub_zero] at hv
  have ha := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne') hv
  apply ((site_law hh B U).along hx x t).congr_deriv
  simp only [finiteCut,siteForm,qForm_diag,← ha]
  exact radial_equation hh he

theorem site_vacuum :
    vacuumPair (finiteCut hh B U) (siteForm h B)
      (occupationBasis hh U 0) (occupationBasis hh U 0) := by
  intro a
  obtain ⟨u,hx,hy⟩ := vacuum_graph hh B U a
  have he := radial_scalar (ray_equation hh B U hx hy)
  simpa only [one_smul,zero_smul,disp_zero,finiteCut] using he

end QG.Approximation
