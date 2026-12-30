import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCut

/-! Uniform finite-prefix bounds and exact agreement of the reference windows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private idealColourCut_row_price idealColourCut_row_unique from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- Agreement of two compressions on any input whose output transfer
window fits inside the smaller compression. -/
theorem idealColourUncut_shell_restrict
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) {d d' D : ℝ}
    (hd : d ≤ d') (hd' : 0 ≤ d') (hD : D+2*w.C₁/idealColourCutRadius w n ≤ d)
    (V V' : Op H)
    (hV : IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
      (idealColourCutReferenceProfile w d n) V)
    (hV' : IdealColourCutRow P R ρ w S d' n (idealColourCutReferenceCap w d' n)
      (idealColourCutReferenceProfile w d' n) V') :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    (idealColourCutShell w S n V').comp Q = (idealColourCutShell w S n V).comp Q := by
  let E := (S.fock c.hbar).energy
  let b := D+2*w.C₁/idealColourCutRadius w n
  let B := E.P (Iic b)
  let A := E.P (Iic d)
  let Q := E.P (Iic D)
  have hC : 0 ≤ w.C₁ := by linarith [w.energy, c.quantum]
  have hDb : D ≤ b :=
    le_add_of_nonneg_right (div_nonneg (by positivity) (zero_le_one.trans (idealColourCut_radius_one w n)))
  obtain ⟨_, _, hRows⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
  obtain ⟨V₀, hV₀, _, hTransfer⟩ := hRows n d' hd' _ _
    (idealColourCut_reference_bounded w d' n) (idealColourCut_reference_cutoff w d' n)
  rw [idealColourCut_row_unique hV₀ hV'] at hTransfer
  have hOut : B.comp ((idealColourCutShell w S n V').comp Q) =
      (idealColourCutShell w S n V').comp Q := hTransfer D
  have hWide : A.comp ((idealColourCutShell w S n V').comp Q) =
      (idealColourCutShell w S n V').comp Q := by
    rw [← hOut, ← ContinuousLinearMap.comp_assoc, (wickVertexDyadic_windowAbsorb E hD).1]
  exact wickVertexDyadic_windowApplication E _ _ (hDb.trans hD) hWide
    (idealColourCut_reference_compatibility P R ρ w S n hd V V' hV hV')

/-- Each fixed shell has a polynomial applied norm uniformly in how far
out its two-sided energy compression is placed. -/
theorem idealColourUncut_shell_price
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ d D : ℝ, 0 ≤ d → 0 ≤ D → ∀ V : Op H,
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) V →
      ‖(idealColourCutShell w S n V).comp ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^2 := by
  obtain ⟨A, hA, hRows⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  let e := idealColourCutEdge w n
  let m := idealColourCutCount w n
  let z := 2*w.C₁/r
  have hz : 0 ≤ z := div_nonneg (by linarith [w.energy, c.quantum])
    (zero_le_one.trans (idealColourCut_radius_one w n))
  have he : 0 < e := idealColourCut_edge_pos w n
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (idealColourCut_stage w n).1
  let Y := (1+z)/e + (m:ℝ) + 2
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  let C := A*ℓ^121*Y*(1+z)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro d D hd hD V hV
  let b := min d (D+z)
  have hb : 0 ≤ b := le_min hd (add_nonneg hD hz)
  have hB : b ≤ (1+z)*(1+D) :=
    (min_le_right _ _).trans (by nlinarith [mul_nonneg hz hD])
  obtain ⟨V', hV', hPrice, _⟩ := hRows n b hb _ _
    (idealColourCut_reference_bounded w b n) (idealColourCut_reference_cutoff w b n)
  let Q := (S.fock c.hbar).energy.P (Iic D)
  have hSame : (idealColourCutShell w S n V).comp Q = (idealColourCutShell w S n V').comp Q := by
    by_cases h : d ≤ D+z
    · have heq : b = d := min_eq_left h
      rw [heq] at hV'
      rw [idealColourCut_row_unique hV' hV]
    · exact idealColourUncut_shell_restrict P R hρ hρ₀ hρ₁ w S n (min_le_left _ _) hd
        (le_of_eq (min_eq_right (le_of_not_ge h)).symm) V' V hV' hV
  have hCeil := Nat.ceil_lt_add_one (div_nonneg hb he.le)
  have hCount : (idealColourCutReferenceCap w b n : ℝ)+1 ≤ b/e + (m:ℝ)+2 := by
    unfold idealColourCutReferenceCap
    rw [Nat.cast_max]
    apply add_le_of_le_sub_right
    apply max_le
    · change (⌈b/e⌉₊ : ℝ) < b/e+1 at hCeil
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · linarith [div_nonneg hb he.le]
  have hYb : b/e + (m:ℝ)+2 ≤ Y*(1+D) := by
    have hDiv : b/e ≤ ((1+z)/e)*(1+D) := by
      rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hB he.le
    dsimp only [Y]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ)+2 by positivity) hD]
  have hSqrt : Real.sqrt ((idealColourCutReferenceCap w b n : ℝ)+1) ≤ Y*(1+D) := by
    let t := (idealColourCutReferenceCap w b n : ℝ)+1
    have ht : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hRoot : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans ht, by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (zero_le_one.trans ht)]⟩
    exact hRoot.trans (hCount.trans hYb)
  calc
    _ ≤ ‖idealColourCutShell w S n V'‖ * ‖Q‖ := by
      rw [hSame]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖idealColourCutShell w S n V'‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (wickVertexDyadic_proj_norm _ measurableSet_Iic)
    _ ≤ A*ℓ^121*Real.sqrt ((idealColourCutReferenceCap w b n : ℝ)+1)*b := hPrice
    _ ≤ A*ℓ^121*(Y*(1+D))*((1+z)*(1+D)) := by gcongr
    _ = C*(1+D)^2 := by dsimp only [C]; ring

end QG.Scalar.Dynamics.Radiation
