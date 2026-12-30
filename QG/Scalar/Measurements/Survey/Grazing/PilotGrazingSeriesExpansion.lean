import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExterior

/-! The exact Fourier expansion of a grazing series with uniformly bounded Schwartz envelopes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Matrix SchwartzMap

set_option autoImplicit false

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "Env" => 𝓢(Space3, ℂ)

/-- A degree and coefficient bound determines seminorm bounds for every term of the Fourier expansion. -/
theorem pilotGrazingSeriesExpansion (τ : Type) (n k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3) (Z : Mat)
      (q : ℕ → τ → Poly) (f : τ → Env), Zᵀ = Z →
      (∀ i j, ‖Z i j‖ ≤ R) →
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag Z x) →
      (∀ e ≤ k, ∀ a, (q e a).totalDegree ≤ n+e*(k+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (q e a) h‖ ≤ R) →
      (∀ a x, f a x = pilotGrazingSeries l y p Z q k a x) →
      ∃ g : ℕ → τ → Env,
        (∀ e ≤ k, ∀ a, (∀ x : Space3, g e a x = pilotGrazingEval Z (q e a) (fun i => x i)) ∧
          ∀ i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i) ∧
        (∀ a x, faceFlatComplexFourier (f a) x =
          (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-x) y *
            ∑ e ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^e *
              faceFlatComplexFourier (g e a) (l⁻¹ • (x-l^2 • p))) := by
  obtain ⟨S, hS, hSchwartz⟩ := pilotGrazingSchwartz (n + k * (k + 2)) hR
  refine ⟨S, hS, ?_⟩
  intro l hl y p Z q f hs hZ hImag hq hf
  have hEnv (e : ℕ) (he : e ≤ k) (a : τ) :
      ∃ w : Env, (∀ x : Space3, w x = pilotGrazingEval Z (q e a) (fun i => x i)) ∧
        ∀ i, schwartzSeminormFamily ℝ Space3 ℂ i w ≤ S i := by
    obtain ⟨hDegree, hCoeff⟩ := hq e he a
    exact hSchwartz Z (q e a) hs hZ hImag
      (hDegree.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (k + 2) he) n)) hCoeff
  let g (e : ℕ) (a : τ) : Env := if he : e ≤ k then Classical.choose (hEnv e he a) else 0
  have hg (e : ℕ) (he : e ≤ k) (a : τ) :
      (∀ x : Space3, g e a x = pilotGrazingEval Z (q e a) (fun i => x i)) ∧
        ∀ i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i := by
    simpa only [g, dite_eq_left he] using Classical.choose_spec (hEnv e he a)
  obtain ⟨_, _, hExterior⟩ :=
    pilotGrazingSeries_exterior (τ := τ) k S hS (V := ‖p‖) (norm_nonneg p) 0 0
  refine ⟨g, hg, ?_⟩
  intro a x
  obtain ⟨f', hf', hFourier, _⟩ := hExterior hl y p Z q g le_rfl hg a
  have hEq : f a = f' := SchwartzMap.ext fun z => (hf a z).trans (hf' z).symm
  rw [hEq, hFourier x]

end QG.Scalar.Measurements.Stations
