import QG.Oscillator.BandFloor
import QG.Oscillator.Finite

/-! The exact band state and its trial inequalities in polynomial coordinates. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Oscillator
open ScalarModel Spectral Recognition

variable {n : ℕ} {H : Hilbert} {hbar : ℝ}

def bandPoly (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (r : ℕ) (f : Occupation n → ℂ) : CorePoly n :=
  ∑ j ∈ lowBand n r, f j • unitPoly hh U j

theorem core_bandPoly (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (r : ℕ) (f : Occupation n → ℂ) :
    core hh U (bandPoly hh U r f) = bandVector (occupationBasis hh U) r f := by
  simp only [bandPoly, bandVector, map_sum, map_smul, occupationBasis_apply]

variable {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {q : SymbolPoly n} {T : PartialOp H}

private theorem quantizeGraphOfColumns
    (h : MatrixColumns T (occupationBasis hh U) (weylEntry hh U (Geometry.symbol q)))
    (p : CorePoly n) : Graph T (core hh U p) (core hh U (polyQuant hbar q p)) := by
  apply columns_coreEntry hh U (A := polyQuant hbar q) _ p
  rw [polyQuant_eq_weyl]
  exact h

theorem onCore_of_columns
    (h : MatrixColumns T (occupationBasis hh U) (weylEntry hh U (Geometry.symbol q)))
    (hcore : IsGraphCore T ((Submodule.span ℂ (Set.range (occupationBasis hh U))) : Set H.E)) :
    OnCore T U hbar (fun f w => Represents U w (quantize hbar q f)) := by
  apply (onCore_iff hh U T q).mpr
  have hs : {p : H.E × H.E |
      p.1 ∈ (Submodule.span ℂ (Set.range (occupationBasis hh U))) ∧ Graph T p.1 p.2} =
      Set.range (fun p : CorePoly n => (core hh U p, core hh U (polyQuant hbar q p))) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy⟩
      rw [span_occupationBasis] at hx
      obtain ⟨p, rfl⟩ := hx
      exact ⟨p, Prod.ext rfl (graphUnique (quantizeGraphOfColumns h p) hy)⟩
    · rintro ⟨p, hp⟩
      rw [← hp]
      exact ⟨by rw [span_occupationBasis]; exact ⟨p, rfl⟩, quantizeGraphOfColumns h p⟩
  intro x y
  rw [← hs]
  exact hcore x y

theorem coreTrial_of_columns
    (h : MatrixColumns T (occupationBasis hh U) (weylEntry hh U (Geometry.symbol q)))
    (r : ℕ) (f : Occupation n → ℂ) {κ Δ : ℝ} (hΔ : 0 < Δ)
    (hunit : ‖bandVector (occupationBasis hh U) r f‖ = 1)
    (heigen : Graph T (bandVector (occupationBasis hh U) r f)
      (κ • bandVector (occupationBasis hh U) r f))
    (hfloor : ∀ x y, Graph T x y →
      κ * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖⟪bandVector (occupationBasis hh U) r f,x⟫_ℂ‖ ^ 2) ≤
        (⟪x,y⟫_ℂ).re) :
    CoreTrial hh U q (bandPoly hh U r f) κ Δ := by
  refine ⟨hΔ, by rwa [core_bandPoly], ?_, ?_⟩
  · have hg : Graph T (core hh U (bandPoly hh U r f)) (κ • core hh U (bandPoly hh U r f)) := by
      rwa [core_bandPoly]
    rw [graphUnique (quantizeGraphOfColumns h (bandPoly hh U r f)) hg,
      ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      core_bandPoly, hunit, one_pow, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · intro p
    dsimp only
    rw [core_bandPoly]
    exact hfloor _ _ (quantizeGraphOfColumns h p)

end QG.Oscillator
