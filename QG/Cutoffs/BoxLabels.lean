import QG.Oscillator.DisplacedScale
import QG.Oscillator.FieldScale
import QG.Approximation.FiniteNets.Projections

/-! Uniform displacement and field estimates across all frames at
fixed counts. Use one reference frame to evaluate the operators on
the common carrier at the projected labels. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Approximation

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ} {Z : Type} [TopologicalSpace Z]

theorem projectBound (B : Resolution g s) (x : Slice) : ‖B.project x‖ ≤ ‖inL2 x‖ := by
  have he := orthogonal_error B x _ (reconstruct_mem B x)
  rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at he
  have hn : ‖B.project x‖ ^ 2 = ‖inL2 (reconstruct B x)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,project_inner,flat_eq_inner,he]
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (inL2 (reconstruct B x)) (inL2 x))
  rw [he] at hb
  nlinarith [sq_nonneg (‖inL2 (reconstruct B x)‖ - ‖inL2 x‖),norm_nonneg (inL2 x)]

private theorem projectSection (B : Resolution g s) (x : Coord (g+s)) :
    B.project (∑ i, x i • B.frame i) = x := by
  ext i : 1
  change flat (B.frame i) _ = _
  rw [flat_eq_inner,map_sum,inner_sum]
  simp_rw [map_smul,real_inner_smul_right,← flat_eq_inner,B.ortho]
  simp

theorem projectLabels {f : Z → Label} {K : Set Z} (hf : Continuous f) (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (B : Resolution g s) z, z ∈ K →
      ‖B.project (f z).1‖ ≤ R ∧ ‖B.project (f z).2‖ ≤ R := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (inL2.continuous.comp hf.fst).continuousOn
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn (inL2.continuous.comp hf.snd).continuousOn
  exact ⟨max 0 (max M N),le_max_left _ _,fun B z hz =>
    ⟨(projectBound _ _).trans ((hM z hz).trans (le_max_of_le_right (le_max_left _ _))),
    (projectBound _ _).trans ((hN z hz).trans (le_max_of_le_right (le_max_right _ _)))⟩⟩

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (B : Resolution g s)

def inFrame (D : Resolution g s) (z : Label) :=
  liftLabel B (D.project z.1,D.project z.2)

theorem frameDisp (D : Resolution g s) (z : Label) (t : ℝ) :
    disp hh B U (t • inFrame B D z) = disp hh D U (t • z) := by
  have left (v : Label) : (t • v).1 = t • v.1 := rfl
  have right (v : Label) : (t • v).2 = t • v.2 := rfl
  simp only [disp,left,right,project_smul,inFrame,liftLabel,projectSection]

theorem frameField (D : Resolution g s) (z : Label) :
    (fields hh B U (inFrame B D z)).operator = (fields hh D U z).operator := by
  apply Recognition.graphExt
  intro x y
  rw [← (fields_stone hh B U _).2 x y,← (fields_stone hh D U _).2 x y]
  simp_rw [frameDisp hh U B]

include B in
theorem uniformDisp (k : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Resolution g s) (z : Label),
      ‖D.project z.1‖ ≤ R → ‖D.project z.2‖ ≤ R →
      ∀ x y, Graph (numberOp hh U k) x y →
        ∃ v, Graph (numberOp hh U k) (disp hh D U z x) v ∧ ‖v‖ ≤ C * ‖y‖ := by
  obtain ⟨C,hC,hb⟩ := disp_number_bound hh B U k R hR
  refine ⟨C,hC,fun D z h₁ h₂ x y hy => ?_⟩
  have he : disp hh B U (inFrame B D z) = disp hh D U z := by
    simpa only [one_smul] using frameDisp hh U B D z 1
  rw [← he]
  exact hb _ (by simpa only [inFrame,liftLabel,projectSection] using h₁)
    (by simpa only [inFrame,liftLabel,projectSection] using h₂) x y hy

include B in
theorem uniformField (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Resolution g s) (z : Label) x y,
      Graph (numberOp hh U (k+1)) x y →
      ∃ u v, Graph (fields hh D U z).operator x u ∧ Graph (numberOp hh U k) u v ∧
        ‖v‖ ≤ C * (‖D.project z.1‖ + ‖D.project z.2‖) * ‖y‖ := by
  obtain ⟨C,hC,hb⟩ := field_number_bound hh B U k
  refine ⟨C,hC,fun D z x y hy => ?_⟩
  have h := hb (inFrame B D z) x y hy
  rw [frameField] at h
  simpa only [inFrame,liftLabel,projectSection] using h

end QG.Cutoffs
