import QG.Scalar.Laboratory.Dials.LabCircleTrajectory
import Mathlib.Analysis.Calculus.MeanValue

/-! Sensitivity of the same bounded trajectory to the offset of the clock pulse. -/

noncomputable section
open Set
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem labCircle_drive_offset (C : Circle D S ε y g t)
    (u θ : ℝ) (hθ : |θ| ≤ C.Δ) :
    ‖C.B (u+θ) - C.B u‖ ≤ ε / 5 := by
  have hΔ : 0 < C.Δ := C.narrow.1
  have hε : 0 ≤ ε :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (C.narrow.2.2 u)
  let M := ε / (5*C.Δ)
  have hDer (z : ℝ) : ‖deriv C.B z‖ ≤ M :=
    (le_div_iff₀ (by positivity : 0 < 5*C.Δ)).mpr (by
      rw [mul_comm]
      exact C.narrow.2.2 z)
  have hd (z : ℝ) : HasDerivAt C.B (deriv C.B z) z :=
    (((C.regular.1 1).differentiable (by norm_num)) z).hasDerivAt
  have leSpan (a b : ℝ) (hab : a ≤ b) : ‖C.B b - C.B a‖ ≤ M * (b-a) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hDer z) b ⟨hab, le_rfl⟩
  have hb : ‖C.B (u+θ) - C.B u‖ ≤ M * |θ| := by
    rcases le_total 0 θ with h | h
    · simpa only [add_sub_cancel_left, abs_of_nonneg h] using leSpan u (u+θ) (by linarith)
    · rw [norm_sub_rev, abs_of_nonpos h]
      convert leSpan (u+θ) u (by linarith) using 2
      ring
  calc
    _ ≤ M * |θ| := hb
    _ ≤ M * C.Δ := mul_le_mul_of_nonneg_left hθ (div_nonneg hε (by positivity))
    _ = ε / 5 := by dsimp [M]; field_simp

/-- The shifted and centered controllers, restarted at the same date
on the same column, differ by at most the allowed tolerance times the
column norm. Both dates may be any points of the active physical span. -/
theorem labCircle_offset_evolution {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {θ a b : ℝ} (hθ : |θ| ≤ C.Δ)
    (ha : a ∈ Icc (-S) (4*S)) (hb : b ∈ Icc (-S) (4*S)) (v : x.H.E) :
    ‖P.U θ b ((P.U θ a).symm v) - P.U 0 b ((P.U 0 a).symm v)‖ ≤ ε * ‖v‖ := by
  have h₀ : |(0 : ℝ)| ≤ C.Δ := by simpa only [abs_zero] using C.narrow.1.le
  let z := (P.U θ a).symm v
  let f (u : ℝ) := (P.U 0 u).symm (P.U θ u z)
  let K (u α : ℝ) : Op x.H := (-Complex.I / (S : ℂ)) • C.B (u/S + α)
  have hd (u : ℝ) (hu : u ∈ Icc (-S) (4*S)) :
      HasDerivAt f ((P.U 0 u).symm ((K u θ - K u 0) (P.U θ u z))) u := by
    rw [sub_apply]
    apply Fields.inverse_unitary_column_deriv
    · intro w
      exact (P.derivative 0 h₀ u hu w).continuousAt
    · simpa only [K, add_zero, smul_apply, LinearIsometryEquiv.apply_symm_apply] using
        P.derivative 0 h₀ u hu ((P.U 0 u).symm (P.U θ u z))
    · exact P.derivative θ hθ u hu z
  have hε : 0 ≤ ε :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (C.narrow.2.2 0)
  let M := ε / (5*S) * ‖v‖
  have hD (u : ℝ) (hu : u ∈ Icc (-S) (4*S)) : ‖deriv f u‖ ≤ M := by
    rw [(hd u hu).deriv, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ ‖K u θ - K u 0‖ * ‖P.U θ u z‖ := (K u θ - K u 0).le_opNorm _
      _ ≤ M := by
        rw [LinearIsometryEquiv.norm_map, show ‖z‖ = ‖v‖ from (P.U θ a).symm.norm_map v]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simp only [K, ← smul_sub, norm_smul, norm_div, norm_neg, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS, add_zero]
        calc
          _ ≤ (1/S) * (ε/5) :=
            mul_le_mul_of_nonneg_left (labCircle_drive_offset C (u/S) θ hθ) (by positivity)
          _ = ε / (5*S) := by ring
  have hp (r s : ℝ) (hr : r ∈ Icc (-S) (4*S)) (hs : s ∈ Icc (-S) (4*S))
      (hrs : r ≤ s) : ‖f s - f r‖ ≤ M * (s-r) := by
    have hSub : Icc r s ⊆ Icc (-S) (4*S) := Icc_subset_Icc hr.1 hs.2
    exact norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv f)
      (fun u hu => (hd u (hSub hu)).deriv ▸ (hd u (hSub hu)).hasDerivWithinAt)
      (fun u hu => hD u (hSub (Ico_subset_Icc_self hu))) s ⟨hrs,le_rfl⟩
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hSpan : ‖f b - f a‖ ≤ M * (5*S) := by
    rcases le_total a b with hab | hba
    · exact (hp a b ha hb hab).trans
        (mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) hM)
    · rw [norm_sub_rev]
      exact (hp b a hb ha hba).trans
        (mul_le_mul_of_nonneg_left (by linarith [hb.1, ha.2]) hM)
  have hStart : f a = (P.U 0 a).symm v := by
    simp [f, z, LinearIsometryEquiv.apply_symm_apply]
  rw [hStart, show M * (5*S) = ε * ‖v‖ by dsimp [M]; field_simp] at hSpan
  rw [← (P.U 0 b).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
  exact hSpan

end QG.Scalar.Laboratory
