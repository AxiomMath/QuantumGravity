import QG.Scalar.Fields.Newton.Spin.NewtonSpinDirection
import QG.Scalar.Fields.Newton.Spin.NewtonSpinCore
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Fields.Operators.Ordinary
import QG.Spectral.Compact

/-! The one-spin functional and its ordinary Stone graph on the common joint core. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem spinStone_eq_of_annular_tests {H : Hilbert} (S : Sectors H)
    {h : ℝ} (hh : 0 < h) {x y : H.E}
    (hTest : ∀ z : Label, BoundedLabel h z →
      ⟪S.expVec (amplitude h z), x⟫_ℂ = ⟪S.expVec (amplitude h z), y⟫_ℂ) : x = y := by
  let T := innerSL ℂ x - innerSL ℂ y
  have hSpan : S.annularSpan h ≤ T.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    have he := congrArg conj (hTest z hz)
    rw [inner_conj_symm, inner_conj_symm] at he
    change ⟪x, S.expVec (amplitude h z)⟫_ℂ - ⟪y, S.expVec (amplitude h z)⟫_ℂ = 0
    exact sub_eq_zero.mpr he
  have hClosed : IsClosed {v : H.E | T v = 0} := isClosed_eq T.continuous continuous_const
  apply ext_inner_right ℂ
  intro v
  have hv := closure_minimal (show (S.annularSpan h : Set H.E) ⊆ {v | T v = 0} from hSpan)
    hClosed (S.annular_dense hh v)
  change ⟪x, v⟫_ℂ - ⟪y, v⟫_ℂ = 0 at hv
  exact sub_eq_zero.mp hv

private theorem spinStone_weight_smul (w : Space3 → ℝ) (a : ℂ) (D : Amp) :
    weightAmp w (a • D) = a • weightAmp w D := by
  funext k i
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
  ring

/-- The indicated one-spin functional produces a priced first variation and
the corresponding ordinary Stone operator on the entire joint core. -/
theorem newton_spin_stone {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ) :
    let J := S.jointEnergy c.hbar 1
    let hV := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ (j : ℝ) + 1 → u⁻¹ ≤ (j : ℝ) + 1 →
      ∀ (Y : NewtonSpin 1) (f : Amp) (t : Amp → ℝ) (U : Module.End ℂ (movingEnergyCore J)),
        let p := fun {g : Amp} (hg : Amplitude g) =>
          ⟪Y, newtonSpinProduct 1 (newton_indicator_amp hV (dilate_valid hu hg))⟫_ℂ
        (∀ v w, ⟪(U v).val, w.val⟫_ℂ = ⟪v.val, (U w).val⟫_ℂ) →
        (∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : movingEnergyCore J),
          v.val = S.expVec h →
          ⟪S.expVec g, (U v).val⟫_ℂ = (u : ℂ) * (conj (p hg) + p hh) * Complex.exp (pairAmp g h)) →
        (∀ {h : Amp} (hh : Amplitude h),
          HasDerivAt (fun s : ℝ => t (f + s • h)) (2 * u * (p hh).re) 0) →
        ∃ D : Amp, NewtonJetLine S f t D U (C * ‖Y‖) := by
  intro J hV
  obtain ⟨B, hB, hDirection⟩ := newton_spin_direction c j
  let N : ℝ := (j : ℝ) + 1
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨N * B, mul_nonneg hN hB, ?_⟩
  intro u hu huUpper huInv Y f t U p hSym hColumn hDiffer
  obtain ⟨D', hD', hW', hBound, hPair⟩ := hDirection hu huUpper huInv Y
  let D : Amp := (Complex.I * (u : ℂ)) • D'
  have hD : Amplitude D := amplitude_smul _ hD'
  have hW (m : ℕ) : Amplitude (weightAmp (labelWeight m) D) := by
    dsimp only [D]
    rw [spinStone_weight_smul]
    exact amplitude_smul _ (hW' m)
  have hNorm : normAmp (weightAmp (labelWeight 321) D) ≤ N * B * ‖Y‖ := by
    dsimp only [D]
    rw [spinStone_weight_smul, ← ampLp_norm (amplitude_smul _ (hW' 321)),
      ampLp_smul _ (hW' 321), norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.le, ampLp_norm (hW' 321)]
    calc
      _ ≤ u * (B * ‖Y‖) := mul_le_mul_of_nonneg_left hBound hu.le
      _ ≤ N * (B * ‖Y‖) := mul_le_mul_of_nonneg_right huUpper (mul_nonneg hB (norm_nonneg _))
      _ = _ := by ring
  have hPairRight {g : Amp} (hg : Amplitude g) : pairAmp g D =
      Complex.I * (u : ℂ) * conj (p hg) := by
    dsimp only [D]
    rw [pair_smul_right, ← pair_conj D' g, hPair hg]
  have hPairLeft {g : Amp} (hg : Amplitude g) : pairAmp D g =
      -Complex.I * (u : ℂ) * p hg := by
    dsimp only [D]
    rw [pair_smul_left, hPair hg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  refine ⟨D, hD, hW, hNorm, ?_, ?_⟩
  · intro X hX v
    have hCoherent {g : Amp} (hg : Amplitude g) (w : movingEnergyCore J)
        (hw : w.val = S.expVec g) : Graph X.operator w.val (U w).val := by
      obtain ⟨y, hy, hRead⟩ := ordinary_graph S hD hg hX
      have hEq : y = (U w).val := by
        apply spinStone_eq_of_annular_tests S c.quantum
        intro z _
        have hz := amplitude_valid c.quantum z
        rw [hRead hz, hColumn hz hg w hw, hPairRight hz, hPairLeft hg]
        congr 1
        linear_combination (-(u : ℂ) * (conj (p hz) + p hg)) * Complex.I_sq
      rwa [hw, ← hEq]
    have hFree := movingCorePower_graph (S.fock c.hbar).energy 1 (newtonJointToFree S c v)
    rw [Nat.cast_one] at hFree
    obtain ⟨_, _, hPrice⟩ := marked_ordinary_stone_graph_price S c.quantum
    obtain ⟨y, hy, _⟩ := hPrice hD (hW 1) hX hFree
    change Graph X.operator v.val y at hy
    have hAdj : X.operator.IsFormalAdjoint X.operator :=
      symmetricOfSelfAdjoint (X.real id measurable_id)
    have hEq : y = (U v).val := by
      apply spinStone_eq_of_annular_tests S c.quantum
      intro z hz
      let w : movingEnergyCore J :=
        ⟨S.expVec (amplitude c.hbar z), newton_spin_bounded_mem S c.quantum z hz⟩
      have hw : w.val = S.expVec (amplitude c.hbar z) := rfl
      change ⟪w.val, y⟫_ℂ = ⟪w.val, (U v).val⟫_ℂ
      rw [← symmetricPair hAdj (hCoherent (amplitude_valid c.quantum z) w hw) hy, hSym w v]
    exact hEq ▸ hy
  · intro h hh _
    rw [hPairLeft hh]
    have he : -2 * ((-Complex.I * (u : ℂ) * p hh).im) = 2 * u * (p hh).re := by
      simp only [mul_assoc, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [he]
    exact hDiffer hh

end QG.Scalar.Fields
