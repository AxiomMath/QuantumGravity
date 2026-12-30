import QG.Scalar.Fields.Newton.Spin.NewtonSpinStone
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree

/-! The first-degree spin rows give an ordinary displacement direction. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1400000 in
/-- The `(1,0)` and `(0,1)` spin blocks realize the first-degree
coherent column as an ordinary Stone direction with a common price. -/
theorem newton_spin_first {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ) :
    let J := S.jointEnergy c.hbar 1
    let hV := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (0 : ℝ), ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {u : ℝ} (hu : 0 < u), u ≤ (j : ℝ) + 1 → u⁻¹ ≤ (j : ℝ) + 1 →
      ∀ (A : (l k : ℕ) → NewtonSpin k →L[ℂ] NewtonSpin l)
        (f : Amp) (t : Amp → ℝ) (U : Module.End ℂ (movingEnergyCore J)),
        let X := fun (l : ℕ) {g : Amp} (hg : Amplitude g) =>
          newtonSpinProduct l (newton_indicator_amp hV (dilate_valid hu hg))
        let F := fun {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (l k : ℕ) =>
          ⟪X l hg, A l k (X k hh)⟫_ℂ
        (∀ v w, ⟪(U v).val, w.val⟫_ℂ = ⟪v.val, (U w).val⟫_ℂ) →
        (∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : movingEnergyCore J),
          v.val = S.expVec h →
          ⟪S.expVec g, (U v).val⟫_ℂ = (u : ℂ) *
            ((F hg hh 1 0 + conj (F hh hg 1 0)) + (F hg hh 0 1 + conj (F hh hg 0 1))) *
            Complex.exp (pairAmp g h)) →
        (∀ {h : Amp} (hh : Amplitude h) (s : ℝ),
          t (f + s • h) = 2 * (∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
            (((s*u : ℝ) : ℂ) ^ (l + k)) * F hh hh l k).re) →
        ∃ D : Amp, NewtonJetLine S f t D U (C * (‖A 1 0‖ + ‖A 0 1‖)) := by
  intro J hV
  obtain ⟨C, hC, hStone⟩ := newton_spin_stone S c j
  refine ⟨C, hC, ?_⟩
  intro m n hm hn u hu huUpper huInv A f t U X F hSym hColumn hPath
  let X₀ : NewtonSpin 0 := newtonSpinProduct 0 zero_amplitude
  have hX₀ {g : Amp} (hg : Amplitude g) : X 0 hg = X₀ := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [X, X₀, newtonSpinProduct_norm, newtonSpinProduct_inner, pow_zero]
    norm_num
  have hX₀Norm : ‖X₀‖ = 1 := by
    simp only [X₀, newtonSpinProduct_norm, pow_zero]
  let Y : NewtonSpin 1 := A 1 0 X₀ + (A 0 1).adjoint X₀
  have hYNorm : ‖Y‖ ≤ ‖A 1 0‖ + ‖A 0 1‖ := by
    calc
      _ ≤ ‖A 1 0 X₀‖ + ‖(A 0 1).adjoint X₀‖ := norm_add_le _ _
      _ ≤ ‖A 1 0‖ * ‖X₀‖ + ‖(A 0 1).adjoint‖ * ‖X₀‖ :=
        add_le_add ((A 1 0).le_opNorm X₀) ((A 0 1).adjoint.le_opNorm X₀)
      _ = _ := by rw [hX₀Norm, mul_one, mul_one, ContinuousLinearMap.adjoint.norm_map]
  have hF₁₀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) :
      F hg hh 1 0 = conj (⟪A 1 0 X₀, X 1 hg⟫_ℂ) := by
    change ⟪X 1 hg, A 1 0 (X 0 hh)⟫_ℂ = _
    rw [hX₀ hh, inner_conj_symm]
  have hF₀₁ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) :
      F hg hh 0 1 = ⟪(A 0 1).adjoint X₀, X 1 hh⟫_ℂ := by
    change ⟪X 0 hg, A 0 1 (X 1 hh)⟫_ℂ = _
    rw [hX₀ hg, ContinuousLinearMap.adjoint_inner_left]
  have hMatched {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : movingEnergyCore J)
      (hv : v.val = S.expVec h) :
      ⟪S.expVec g, (U v).val⟫_ℂ =
        (u : ℂ) * (conj (⟪Y, X 1 hg⟫_ℂ) + ⟪Y, X 1 hh⟫_ℂ) * Complex.exp (pairAmp g h) := by
    rw [hColumn hg hh v hv, hF₁₀ hg hh, hF₁₀ hh hg, hF₀₁ hg hh, hF₀₁ hh hg]
    simp only [Y, inner_add_left, map_add, starRingEnd_self_apply]
    ring
  have hDeriv {h : Amp} (hh : Amplitude h) :
      HasDerivAt (fun s : ℝ => t (f + s • h)) (2 * u * (⟪Y, X 1 hh⟫_ℂ).re) 0 := by
    rw [show (fun s : ℝ => t (f + s • h)) = _ from funext (hPath hh)]
    simpa only [hF₁₀ hh hh, hF₀₁ hh hh, Y, inner_add_left, Complex.add_re, Complex.conj_re]
      using newton_spin_slope hm hn u (F hh hh)
  obtain ⟨D, hD⟩ := hStone hu huUpper huInv Y f t U hSym hMatched hDeriv
  exact ⟨D, hD.mono (mul_le_mul_of_nonneg_left hYNorm hC)⟩

end QG.Scalar.Fields
