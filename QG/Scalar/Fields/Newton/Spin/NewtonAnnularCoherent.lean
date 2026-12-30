import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryInput
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave

/-! Coherent factorization of the annular changed-leg input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Scattering FittedCartesianSymmetry
open private fieldJoin_normalization from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

set_option autoImplicit false

/-- The coherent wave of the unchanged active and complementary legs. -/
def newtonSpectator (V : Set Space3) (f : Amp) {s d : ℕ} (y : Spectator s d) : ℂ :=
  exponentialSector (V.indicator f) s y.1.2 y.2 *
    exponentialSector f d y.1.1.1 y.1.1.2

private theorem newton_annular_normalization (s d j : ℕ) :
    (Real.sqrt (((s+j).factorial : ℝ) / s.factorial) : ℂ) *
      ((Real.sqrt ((s+j+d).choose (s+j) : ℝ) : ℂ) *
        (Real.sqrt (s+j+d).factorial : ℂ)⁻¹) =
      (Real.sqrt s.factorial : ℂ)⁻¹ * (Real.sqrt d.factorial : ℂ)⁻¹ := by
  rw [fieldJoin_normalization (s+j) d,
    Real.sqrt_div (Nat.cast_nonneg (s+j).factorial), Complex.ofReal_div]
  have h : (Real.sqrt (s+j).factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  calc
    _ = ((Real.sqrt (s+j).factorial : ℂ) * (Real.sqrt (s+j).factorial : ℂ)⁻¹) *
        ((Real.sqrt s.factorial : ℂ)⁻¹ * (Real.sqrt d.factorial : ℂ)⁻¹) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [mul_inv_cancel₀ h, one_mul]

/-- After the changed-leg normalization, a coherent annular input factors into
the unchanged spectator wave and one indicated amplitude per changed leg. -/
theorem newton_annular_coherent {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ z ∂(spectatorMeasure V s d).prod (volume : Measure (Shell j)), ∀ i : Spins j,
      (Real.sqrt (((s+j).factorial : ℝ) / s.factorial) : ℂ) *
          trialAnnularFockChangedLegInput F hV s d j (F.expVec f) z i =
        newtonSpectator V f z.1 * ∏ a, (V.indicator f) (z.2 a) (i a) := by
  filter_upwards [changedLegInput_ae F hV s d j (F.expVec f),
    shellTuple_pull_ae hV s d j (F.exponential f hf (s+j+d))] with z hInput hWave i
  have hAppend :
      Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+j) ↔
        (∀ a, z.1.1.2 a ∈ V) ∧ (∀ a, z.2 a ∈ V) := by
    change (∀ a, Fin.append z.1.1.2 z.2 a ∈ V) ↔ _
    constructor
    · intro h
      exact ⟨fun a => by simpa only [Fin.append_left] using h (a.castAdd j),
        fun a => by simpa only [Fin.append_right] using h (a.natAdd s)⟩
    · rintro ⟨hs, hj⟩
      apply Fin.addCases
      · simpa only [Fin.append_left] using hs
      · simpa only [Fin.append_right] using hj
  rw [hInput i, inputWave]
  by_cases hActive : Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+j)
  · obtain ⟨hs, hj⟩ := hAppend.mp hActive
    rw [ite_eq_left hActive, hWave hActive]
    have hDiv (u v : ℂ) : u / v = u * v⁻¹ := div_eq_mul_inv u v
    simp only [newtonSpectator, exponentialSector, shellTuple, spinTuple, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right, indicator_of_mem (hs _), indicator_of_mem (hj _),
      hDiv]
    linear_combination
      (∏ a, f (z.1.1.2 a) (z.1.2 a)) * (∏ a, f (z.2 a) (i a)) *
        (∏ a, f (z.1.1.1.1 a) (z.1.1.1.2 a)) * newton_annular_normalization s d j
  · rw [ite_eq_right hActive, mul_zero]
    by_cases hs : ∀ a, z.1.1.2 a ∈ V
    · obtain ⟨a, ha⟩ := not_forall.mp (fun hj => hActive (hAppend.mpr ⟨hs, hj⟩))
      have hz : (V.indicator f) (z.2 a) (i a) = 0 := by
        rw [indicator_of_notMem ha, Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hz, mul_zero]
    · obtain ⟨a, ha⟩ := not_forall.mp hs
      have hz : (V.indicator f) (z.1.1.2 a) (z.1.2 a) = 0 := by
        rw [indicator_of_notMem ha, Pi.zero_apply]
      rw [newtonSpectator, exponentialSector, Finset.prod_eq_zero (Finset.mem_univ a) hz,
        zero_div, zero_mul, zero_mul]

end QG.Scalar.Fields
