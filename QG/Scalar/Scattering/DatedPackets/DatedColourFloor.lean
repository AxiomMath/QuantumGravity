import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedDefect
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility

/-! The low-input exclusion and energy transfer of a literal projected colour shell. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- Below the active annulus energy floor, the projected shell vanishes on
every input in the closed free-energy cut. -/
theorem datedColour_floor {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {L : ℝ} (hL : 0 < L) (v : H.E)
    (hv : (S.fock c.hbar).energy.P (Iic (c.hbar * (1 / L))) v = v)
    (h : 24 * s * ℓ < L) :
    wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v = 0 := by
  let E := (S.fock c.hbar).energy
  let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
  let e := c.hbar / (24 * s * ℓ)
  have hZero (u v : H.E) : ⟪u, (0 : Op H) v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I S 0 (fun _ => 0) D u v := by
    simp [wickVertexDyadic_windowForm, wickVertexDyadic_shellContact, wickVertexCubeTranslatedForm,
      relativeEntry_countMiddle, countMiddleTranslate]
  have hProjZero : wickVertexDyadic_projectedShell S c.hbar wE wSq 0 = 0 := by
    simpa only [sub_self] using wickVertexDyadic_projectedShell_sub S c.hbar wE wSq U U
  have hFloor : M.comp (E.P (Iio e)) = 0 := by
    have hd := (wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap 0
      F (fun _ => 0) hF (fun _ => by norm_num) hCap (fun _ _ => rfl)
      (threshold := 0) (fun a ha => ((Nat.cast_nonneg (α := ℝ) a).not_gt ha).elim)
      D wE wSq U 0 hU hZero).2.2.1
    simpa only [M, E, e, map_zero, add_zero, hProjZero, sub_zero, zero_add, mul_one] using hd
  have hDen : 0 < 24 * s * ℓ :=
    mul_pos (mul_pos (by norm_num) hs) (zero_lt_one.trans_le hℓ)
  have hLt : c.hbar * (1 / L) < e := by
    have hDiv : (1 : ℝ) / L < 1 / (24 * s * ℓ) :=
      (div_lt_div_iff₀ hL hDen).mpr (by simpa only [one_mul] using h)
    simpa only [e, mul_one_div] using mul_lt_mul_of_pos_left hDiv c.quantum
  have hSub : Iic (c.hbar * (1 / L)) ⊆ Iio e :=
    fun _ hx => lt_of_le_of_lt hx hLt
  have hFix : E.P (Iio e) v = v := by
    calc
      E.P (Iio e) v = (E.P (Iio e) * E.P (Iic (c.hbar * (1 / L)))) v := by
        rw [mul_apply_eq_comp, show E.P (Iic (c.hbar * (1 / L))) v = v from hv]
      _ = v := by
        rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hSub]
        exact hv
  simpa only [ContinuousLinearMap.comp_apply, hFix, zero_apply] using DFunLike.congr_fun hFloor v

/-- Each projected colour shell enlarges the free-energy cut by at most twice
its energy averaging width. -/
theorem datedColour_energy {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hcover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) {D : ℝ} (hD : 0 ≤ D)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {wE wSq : ℝ} (hwE : 2 * c.hbar / s ≤ wE) (hwSq : 2 * c.hbar^2 / s^2 ≤ wSq)
    (E : ℝ) (v : H.E) (hv : (S.fock c.hbar).energy.P (Iic E) v = v) :
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    (S.fock c.hbar).energy.P (Iic (E + 2 * wE)) (M v) = M v := by
  obtain ⟨_, _, hWindow⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  obtain ⟨V, _, hV, _, hTransfer, _⟩ :=
    hWindow hs hℓ I hI hcover S hD cap F hF hCap hwE hwSq
  have hEq : U = V :=
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => (hU u v).trans (hV u v).symm
  subst U
  let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (V + V.adjoint)
  have hw : 0 ≤ 2 * wE := by
    exact mul_nonneg (by norm_num) ((div_nonneg (mul_nonneg (by norm_num) c.quantum.le) hs.le).trans hwE)
  have hOut := wickVertexDyadic_outputWindow (S.fock c.hbar).energy M hw hTransfer E
  simpa only [ContinuousLinearMap.comp_apply, hv] using DFunLike.congr_fun hOut v

end QG.Scalar.Scattering
