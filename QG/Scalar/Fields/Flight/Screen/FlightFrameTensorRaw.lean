import QG.Scalar.Fields.Flight.Screen.FlightFrameSpectrumSeries
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

noncomputable section

open Filter MeasureTheory
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_tensor_raw (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ U : Set 𝓢(Space3, ℂ), IsCompact U ∧
    ∀ {N : ℕ} {l : ℝ}, 1 ≤ l → l ≤ (N:ℝ)^2 →
    ∀ (y p : Space3) (Z : Matrix (Fin 3) (Fin 3) ℂ)
      (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
      (g : ℕ → Component → 𝓢(Space3, ℂ)) (f : Component → 𝓢(Space3, ℂ)),
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    (∀ a x, f a x = pilotGrazingSeries l y p Z q n a x) →
    ∃ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) ∧
      ∀ k i j, radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k) (tt i j) =
        radialMeshFibreProjection k (pilotGrazingSpectrum N 4 (l^2) y p H k) (tt i j) := by
  obtain ⟨U,hU,spectrum⟩ := flight_frame_spectrum_series n S hS
  refine ⟨U,hU,?_⟩
  intro N l hl hNl y p Z q g f hg hf
  let tensorOnly {E : Type} [Zero E] (r : Component → E) : Component → E :=
    Sum.elim (fun ab => r (.inl ab)) (fun _ => 0)
  let q₀ (i : ℕ) := tensorOnly (q i)
  let g₀ (i : ℕ) := tensorOnly (g i)
  let f₀ := tensorOnly f
  have hq₀ : ∀ i ≤ n, q₀ i sc = 0 := fun _ _ => rfl
  have hg₀ (i : ℕ) (hi : i ≤ n) (a : Component) :
      (∀ x : Space3, g₀ i a x = pilotGrazingEval Z (q₀ i a) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g₀ i a) ≤ S j := by
    rcases a with ab | ⟨⟩
    · exact hg i hi (.inl ab)
    · constructor
      · intro x
        simp [g₀,q₀,tensorOnly,pilotGrazingEval]
      · intro j
        change schwartzSeminormFamily ℝ Space3 ℂ j 0 ≤ S j
        rw [map_zero]
        exact hS j
  have hf₀ (a : Component) (x : Space3) : f₀ a x = pilotGrazingSeries l y p Z q₀ n a x := by
    rcases a with ab | ⟨⟩
    · exact hf (.inl ab) x
    · simp [f₀,q₀,tensorOnly,pilotGrazingSeries,pilotGrazingWave,pilotGrazingEval]
  obtain ⟨H,hH,hSpectrum⟩ := spectrum hl hNl y p Z q₀ g₀ f₀ hq₀ hg₀ hf₀
  refine ⟨H,hH,?_⟩
  intro k i j
  unfold radialMeshFibreProjection
  apply Finset.sum_congr rfl
  intro a _
  rcases a with ab | ⟨⟩
  · rw [← hSpectrum k (.inl ab)]
    rfl
  · simp only [tt,Boson.TensorTests.screenCoordinate,mul_zero]

end QG.Scalar.Fields
