import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLeftRow
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeCompact
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

theorem flight_frame_signed_rows (n k : ℕ) {c : ℝ} (hc : 0 < c)
    (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ V : Set Env, IsCompact V ∧
    ∀ (N : ℕ) (l : ℝ), 1 ≤ l → l ≤ (N:ℝ)^2 → ∀ y p : Space3,
    ∀ (g : ℕ → Component → Env) (f : Component → Env),
    (∀ e ≤ n, ∀ a i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i) →
    (∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) →
    ∀ R : Bool → Component → Component → Phase → ℂ,
    (∀ s a b, PilotGrazingSymbolBounds l c k 0 order T (R s a b)) →
    ∀ D : Bool → Component → Env, (∀ s a x, D s a x = pilotGrazingLeftRow l y p (R s a) f x) →
    let r := fun s z => radialMeshFibreProjection z (fun a => faceFlatComplexFourier (D s a) z)
    ∃ H : Bool → Axis → Axis → Env, (∀ s i j, H s i j ∈ V) ∧
      let w := fun s z => radialMeshFibreProjection z (pilotGrazingSpectrum N 4 (l^2) y p (H s) z)
      ∀ z i j, (r false + realMate (r true)) z (tt i j) =
        (w false + realMate (w true)) z (tt i j) := by
  obtain ⟨B, _, spectrum⟩ := pilotGrazingLeftRow_spectrum n k hc order T hT S hS
  obtain ⟨V, hV, memV⟩ := pilotGrazingEnvelopeCompact B
  refine ⟨V, hV, ?_⟩
  intro N l hl hNl y p g f hg hf R hR D hD r
  choose d H hH hRow hFourier using fun s : Bool =>
    spectrum N l hl hNl y p g f hg hf (fun i j => R s (tt i j))
      (fun i j a => hR s (tt i j) a)
  refine ⟨H, fun s i j => memV (H s i j) (hH s i j), ?_⟩
  intro w
  have hTensor (s : Bool) (z : Space3) (i j : Axis) : r s z (tt i j) = w s z (tt i j) := by
    have hRep (i j : Axis) : D s (tt i j) = d s i j := by
      ext x
      exact (hD s (tt i j) x).trans (hRow s i j x).symm
    dsimp only [r, w, radialMeshFibreProjection]
    apply Finset.sum_congr rfl
    intro a _
    rcases a with ⟨a, b⟩ | ⟨⟩
    · change faceFlatComplexFourier (D s (tt a b)) z * _ =
        pilotGrazingSpectrum N 4 (l^2) y p (H s) z (tt a b) * _
      rw [hRep a b, hFourier s z a b]
    · simp only [tt, Boson.TensorTests.screenCoordinate, mul_zero]
  intro z i j
  change r false z (tt i j) + conj (r true (-z) (tt i j)) =
    w false z (tt i j) + conj (w true (-z) (tt i j))
  rw [hTensor false z i j, hTensor true (-z) i j]

end QG.Scalar.Fields
