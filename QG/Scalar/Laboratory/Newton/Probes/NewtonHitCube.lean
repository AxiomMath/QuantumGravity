import QG.Scalar.Laboratory.Newton.Probes.NewtonHitContactSum
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitInterpolation
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSandwich

/-! The full upward and downward cube on the physical occupation
columns, with the unshifted profile and the Fourier normalization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {N n : ℕ} {V W : Set Space3} {M : Submodule ℂ (Op completedHilbert)}
    (C : WickVertexCubeFamily N) (l : Fin 3 → WickVertexCubeLabel N)

private theorem hit_cube_sup (b : WickVertexCubeLabel N) :
    ∃ K : ℝ, ∀ i, ∀ᵐ k ∂volume, ‖C.mode b k i‖ ≤ K := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  obtain ⟨K,_,h⟩ := wickVertexCubeMode_uniform (C.patch b.cell)
    (by positivity : 0 < (2 : ℝ)^b.ring * (1 / (N : ℝ))) b.cell.val b.spin
  exact ⟨K,fun i => ae_of_all _ fun k => h b.cosine k i⟩

/-- Interpolate the actual capped multiplier in the number of the
distinct cube modes, counting repeated labels just once. -/
theorem newton_hit_cube {ħ : ℝ} (hh : ħ ≠ 0)
    (region : (W ⊆ V ∧ M = newtonHitSpace V n) ∨ (Disjoint W V ∧ M = ⊥))
    (hW : ∀ j, wickVertexHalfOpenCube ((2 : ℝ)^(l j).ring * (1 / (N : ℝ))) (l j).cell.val ⊆ W)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (T : Op completedHilbert)
    (hT : ∀ x y, newtonHitQ (n+1) x = x → newtonHitQ (n+1) y = y →
      ⟪x,T y⟫_ℂ = ∑' m, wickVertexCubeTranslatedForm C l completedSectors ħ m cap F x y) :
    NewtonHitContact V n M T ∧ NewtonHitContact V n M T.adjoint := by
  let e := wickVertexCubeModes C l
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (e i) := C.amplitude _
  have hMode (j : Fin 3) : ∀ᵐ k ∂volume, k ∉ W → C.mode (l j) k = 0 :=
    ae_of_all _ fun k hk => wickVertexCubeMode_zero_off C (l j) (fun h => hk (hW j h))
  have heW (i : Fin (wickVertexCubeDimension l)) : ∀ᵐ k ∂volume, k ∉ W → e i k = 0 := by
    obtain ⟨j,rfl⟩ := wickVertexCubeSlot_surjective l i
    simpa only [e,wickVertexCubeModes_slot] using hMode j
  let D := relativeEntry_countMiddle (wickVertexCubeColumns C l completedSectors)
    cap (wickVertexCubeSlot l 1) F
  obtain ⟨B,hb,hB⟩ := newton_hit_count_middle_interpolation e he (wickVertexCubeModes_pair C l)
    (newtonHitBounded W) (fun i => newtonHitBounded_lower (he i) (heW i) (hit_cube_sup C _))
    (fun i => newtonHitBounded_raise (he i) (heW i) (hit_cube_sup C _)) (n+1) cap
    (wickVertexCubeSlot l 1) F
  obtain ⟨K,hK⟩ := hit_cube_sup C (l 0)
  obtain ⟨J,hJ⟩ := hit_cube_sup C (l 2)
  let κ : ℂ := ((2 * Real.pi)^3 : ℝ)
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < (2 * Real.pi)^3 by positivity).ne'
  have h := newton_hit_sandwich hh region (C.amplitude (l 0)) (C.amplitude (l 2))
    (hMode 0) (hMode 2) hK hJ D (κ • T) hb hB (by
      intro x y hx hy
      dsimp only
      simp_rw [newtonHitSpatial_eq]
      refine ⟨newton_hit_contact_integrable C l hh (n+1) cap F hF x y,?_⟩
      rw [smul_apply,inner_smul_right,hT x y hx hy,newton_hit_contact_sum C l hh (n+1) cap F hF x y hx]
      exact mul_div_cancel₀ _ hκ)
  constructor
  · rw [← inv_smul_smul₀ hκ T]
    exact NewtonHitContact.smul h.1 κ⁻¹
  · have hs : star κ = κ := Complex.conj_ofReal _
    have he : κ⁻¹ • (κ • T).adjoint = T.adjoint := by
      rw [← ContinuousLinearMap.star_eq_adjoint,star_smul,hs,inv_smul_smul₀ hκ,
        ContinuousLinearMap.star_eq_adjoint]
    rw [← he]
    intro f hf hv
    exact NewtonHitContact.smul h.2 κ⁻¹ hf hv

end QG.Scalar.Laboratory
