import QG.Scalar.Scattering.Products.PoleShellMass
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAnnularForm
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberNormalization

/-! The projected cap-zero shell on one-particle inputs. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- The projected cap-zero shell has a uniform applied norm bound on the
one-particle sector. -/
theorem poleShell_zeroCap {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → ∀ (U : Op H),
    (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S 0 F D u v) →
    ∀ wE wSq (v : H.E), (S.fock c.hbar).number.P {1} v = v →
      ‖wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v‖ ≤
        K * ℓ ^ 120 / s * ‖v‖ := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  refine ⟨Real.sqrt 2 * K, mul_nonneg (Real.sqrt_nonneg _) hK, ?_⟩
  intro s ℓ hs hℓ I hI H S D hD F hF U hU wE wSq v hv
  let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
  let z := T v
  change ‖z‖ ≤ _
  have hvCast : (S.fock c.hbar).number.P {((1 : ℕ) : ℝ)} v = v := by
    simpa only [Nat.cast_one] using hv
  have hOne : countNumberSector S 1 v = v := hvCast
  have hZero (a : ℕ) (ha : a ≠ 2) : countNumberSector S a z = 0 := by
    have hNonadj : ¬∃ m : ℕ, (a = 2+m ∧ 1 = 1+m) ∨ (a = 1+m ∧ 1 = 2+m) := by
      rintro ⟨m, hm | hm⟩ <;> omega
    have hBlock := wickVertexDyadic_projectedWindow_nonadjacent
      C c R ρ s ℓ I S 0 F D wE wSq U hU hNonadj
    have hz := DFunLike.congr_fun hBlock v
    change countNumberSector S a (T (countNumberSector S 1 v)) = 0 at hz
    rw [hOne] at hz
    exact hz
  have hTwo : (S.fock c.hbar).number.P {2} z = z := by
    change countNumberSector S 2 z = z
    calc
      _ = ∑' a, countNumberSector S a z := (tsum_eq_single 2 hZero).symm
      _ = _ := (wickVertexDyadic_numberSector_sum S z).tsum_eq
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  let B (x : H.E) := Real.sqrt
    (wickVertexDyadic_annularMass S ha ((S.fock c.hbar).energy.P (Iic D) x))
  have hIn : B v ≤ ‖v‖ := by
    have h := poleShellMass S c.hbar D ha 1 v hvCast
    change B v ≤ Real.sqrt ((1 : ℕ) : ℝ) * ‖v‖ at h
    simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using h
  have hOut : B z ≤ Real.sqrt 2 * ‖z‖ := poleShellMass S c.hbar D ha 2 z hTwo
  have h := hBound hs hℓ I hI S hD 0 F hF U hU wE wSq z v
  change ‖⟪z, z⟫_ℂ‖ ≤ K * ℓ ^ 120 * s⁻¹ * Real.sqrt (((0 : ℕ) : ℝ) + 1) * (B z * B v) at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
    Nat.cast_zero, zero_add, Real.sqrt_one, mul_one] at h
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
  calc
    ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (pow_two _).symm
    _ ≤ K * ℓ ^ 120 * s⁻¹ * (B z * B v) := h
    _ ≤ K * ℓ ^ 120 * s⁻¹ * ((Real.sqrt 2 * ‖z‖) * ‖v‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hOut hIn (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end QG.Scalar.Scattering
