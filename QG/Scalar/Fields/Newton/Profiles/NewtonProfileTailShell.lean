import QG.Scalar.Scattering.DatedPackets.DatedColourPrice

/-! Explicit occupation dependence of the applied dated colour shell bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private datedColour_mass datedColour_eventfixed from QG.Scalar.Scattering.DatedPackets.DatedColourPrice

set_option autoImplicit false

/-- One constant bounds the applied projected colour shell on each input
occupation range with an explicit `((m : ℝ) + 2)^4` factor. The estimate
is uniform in the actual cap, the energy ceiling and both window widths. -/
theorem newton_profile_tail_shell {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (m : ℕ) {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
      (∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! t, t ∈ I ∧ k ∈ t.region) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
    ∀ U : Op H, (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) →
    ∀ wE wSq (v : H.E), v ∈ orderedLow S m →
      ‖wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v‖ ≤
        K * ((m : ℝ) + 2)^4 * ℓ^120 / s * ‖v‖ := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  obtain ⟨_, _, hReference⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  let A (n : ℕ) := ((n : ℝ)+1) * Real.sqrt (n : ℝ)
  have hA (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  refine ⟨K, hK, ?_⟩
  intro m s ℓ hs hℓ I hI hCover H S D hD cap F hF hCap U hU wE wSq v hv
  let G (a : ℕ) := if a ≤ m then F a else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by
    dsimp only [G]
    split
    · exact hF a
    · norm_num
  have hGCap (a : ℕ) (ha : m < a) : G a = 0 := ite_eq_right (not_le.mpr ha)
  have hEqual (a : ℕ) (ha : (a : ℝ) < (m : ℝ)+1) : F a = G a := by
    have ha' : a < m+1 := by exact_mod_cast ha
    exact (ite_eq_left (Nat.le_of_lt_succ ha')).symm
  obtain ⟨V, -, hV, -⟩ := hReference hs hℓ I hI hCover S hD m G hG hGCap le_rfl le_rfl
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (((m : ℝ)+1)+1))
  let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
  let W := wickVertexDyadic_projectedShell S c.hbar wE wSq (V + V.adjoint)
  have hComp : (T - W).comp P = 0 :=
    (wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap m F G hF hG hCap hGCap
      hEqual D wE wSq U V hU hV).1
  have hAgree : T v = W v := by
    have h := DFunLike.congr_fun hComp v
    change (T - W) (P v) = 0 at h
    have hFix : P v = v := datedColour_eventfixed S ha (by linarith) hv
    rw [hFix, sub_apply, sub_eq_zero] at h
    exact h
  let z := W v
  change ‖T v‖ ≤ _
  rw [hAgree]
  change ‖z‖ ≤ _
  have hzLow : z ∈ orderedLow S (m+1) :=
    datedColour_count C c R ρ s ℓ I S m G D wE wSq V hV hv
  let e := c.hbar / (24*s*ℓ)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have he : 0 < e := by have := c.quantum; dsimp [e]; positivity
  have hAnn (k : Space3) (hk : k ∈ ann) : e ≤ c.hbar * ‖k‖ := by
    calc
      e = c.hbar * (1 / (24*s*ℓ)) := by dsimp [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk.1 c.quantum.le
  let B (u : H.E) := Real.sqrt (wickVertexDyadic_annularMass S ha ((S.fock c.hbar).energy.P (Iic D) u))
  have hIn : B v ≤ A m * ‖v‖ := datedColour_mass S c.quantum.le he ha hAnn hv
  have hOut : B z ≤ A (m+1) * ‖z‖ := datedColour_mass S c.quantum.le he ha hAnn hzLow
  have h := hBound hs hℓ I hI S hD m G hG V hV wE wSq z v
  change ‖⟪z, z⟫_ℂ‖ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((m : ℝ)+1) * (B z * B v) at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  have hCountFactor : Real.sqrt ((m : ℝ) + 1) * A (m + 1) * A m ≤ ((m : ℝ) + 2)^4 := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hSqrt : Real.sqrt (m : ℝ) ≤ (m : ℝ) + 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hm, sq_nonneg (m : ℝ)]⟩
    have hStep : (m : ℝ) + 1 ≤ (m : ℝ) + 2 := by linarith
    simp only [A, Nat.cast_succ]
    calc
      _ = ((m : ℝ) + 2) * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)^2 *
          Real.sqrt (m : ℝ) := by ring
      _ = ((m : ℝ) + 2) * ((m : ℝ) + 1)^2 * Real.sqrt (m : ℝ) := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 1)]
        ring
      _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 2)^2 * ((m : ℝ) + 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hStep 2) (by positivity))
          hSqrt (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
  calc
    ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (pow_two _).symm
    _ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((m : ℝ)+1) * (B z * B v) := h
    _ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((m : ℝ)+1) * ((A (m+1) * ‖z‖) * (A m * ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hOut hIn (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = K * ℓ^120 * s⁻¹ * (Real.sqrt ((m : ℝ) + 1) * A (m + 1) * A m) *
        (‖v‖ * ‖z‖) := by ring
    _ ≤ K * ℓ^120 * s⁻¹ * ((m : ℝ) + 2)^4 * (‖v‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCountFactor (by positivity))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [div_eq_mul_inv]; ring

end QG.Scalar.Fields
