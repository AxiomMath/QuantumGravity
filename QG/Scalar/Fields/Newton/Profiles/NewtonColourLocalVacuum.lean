import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularWindows
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Integration.Placement.RegisteredVacancyColour

/-! The registered hidden vacuum annihilates each sufficiently distant projected window. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (outerHiddenBand_measurable)

set_option autoImplicit false

/-- A total number cutoff preserves the registered hidden vacuum. -/
theorem newton_colour_hiddenVacuum_count (c : Constants) (j m : ℕ) (v : completedHilbert.E) :
    let P := ((relativeEntry_countBandNumber {p : Space3 | frequency c p < (r j ^ 4)⁻¹}
      (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1)
    let Q : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    P v = v → P (Q v) = Q v := by
  intro P Q hv
  let A := relativeEntry_countBandNumber {p : Space3 | frequency c p < (r j ^ 4)⁻¹}
    (outerHiddenBand_measurable c j)
  have hComm : Commute P Q := shell_commute completedSectors A ShellObservable.number
    measurableSet_Iio measurableSet_Iic
  exact (DFunLike.congr_fun hComm.eq v).trans (congrArg Q hv)

/-- Uniformly over sufficiently late hidden cuts, every physical window at
radius `s > (r j)^16` kills the hidden vacuum, also on every finite-count cutoff. -/
theorem newton_colour_local_vacuum (c : Constants) :
    ∀ᶠ j : ℕ in atTop, ∀ {N : ℕ} (C : WickVertexCubeFamily N) (R : WickShellRamp)
    (ρ : ℝ → ℝ) {s ℓ : ℝ}, r j ^ 16 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
    ∀ (D wE wSq : ℝ) (U : Op completedHilbert),
      (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I
        completedSectors cap F D u v) →
    let P := ((relativeEntry_countBandNumber {p : Space3 | frequency c p < (r j ^ 4)⁻¹}
      (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1)
    let M := wickVertexDyadic_projectedShell completedSectors c.hbar wE wSq (U + U.adjoint)
    ∀ v : completedHilbert.E, P v = v →
      M v = 0 ∧ ∀ m : ℕ, M ((base c).F.number.P (Iic (m : ℝ)) v) = 0 := by
  have hGrow : Tendsto (fun j : ℕ => r j ^ 12) atTop atTop := by
    simpa only [r, ← pow_mul, Nat.mul_comm] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 12)
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  filter_upwards [hGrow.eventually_gt_atTop (6 * c.length)] with j hj
  intro N C R ρ s ℓ hs hℓ I hI cap F hF hCap D wE wSq U hU P M v hv
  have hr : 0 < r j := by unfold r; positivity
  have hsPos : 0 < s := (pow_pos hr 16).trans hs
  have hScale : 6 * c.length * r j ^ 4 < s := by
    calc
      _ < r j ^ 12 * r j ^ 4 := mul_lt_mul_of_pos_right hj (pow_pos hr 4)
      _ = r j ^ 16 := by rw [← pow_add]
      _ < s := hs
  have hUpper : c.length * (6 / s) < (r j ^ 4)⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div, div_lt_div_iff₀ hsPos (pow_pos hr 4), one_mul,
      mul_comm c.length 6]
    exact hScale
  have hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)} ⊆
      {p : Space3 | frequency c p < (r j ^ 4)⁻¹} := by
    intro k hk
    exact (mul_le_mul_of_nonneg_left hk.2 hLength.le).trans_lt hUpper
  have hShell : M.comp P = 0 :=
    (wickVertexDyadic_projectedShell_largerVacuum C c R ρ hsPos hℓ I hI completedSectors
      cap F hF hCap D wE wSq U hU (outerHiddenBand_measurable c j) hAnn).1
  have hApply (z : completedHilbert.E) (hz : P z = z) : M z = 0 := by
    have h : M (P z) = 0 := DFunLike.congr_fun hShell z
    rwa [hz] at h
  exact ⟨hApply v hv, fun m => hApply _ (newton_colour_hiddenVacuum_count c j m v hv)⟩

end QG.Scalar.Fields
