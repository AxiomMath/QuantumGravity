import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftRead

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Phase" => Space3 × Space3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

theorem flight_frame_row_read (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {F : Bool → Component → Component → E → ℝ → Op}
    (hF : ∀ s i j, FlightFrameLeftForm I K (F s i j))
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ T : ℕ → ℝ, (∀ r, 0 ≤ T r) ∧ ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l → ∀ y p : Space3,
    ∀ (g : ℕ → Component → Env) (f : Component → Env),
    (∀ e ≤ n, ∀ a i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i) →
    (∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) →
    ∃ (R : Bool → Component → Component → Phase → ℂ) (D : Bool → Component → Env),
      (∀ s i j, PilotGrazingSymbolBounds l 1 0 0 0 T (R s i j)) ∧
      (∀ s i x, D s i x = pilotGrazingLeftRow l y p (R s i) f x) ∧
      ∀ s i, ⇑(∑ j, F s i j t l ((faceFlatComplexFourier (f j)).toLp 2 volume)) =ᵐ[volume]
        ⇑(faceFlatComplexFourier (D s i)) := by
  classical
  choose T hT0 hRead using fun s i => flight_frame_left_read hI hK hKI (hF s i)
  let U (r : ℕ) : ℝ := ∑ s : Bool, ∑ i : Component, T s i r
  have hU (r : ℕ) : 0 ≤ U r :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => hT0 s i r
  have hTU (s : Bool) (i : Component) (r : ℕ) : T s i r ≤ U r :=
    (Finset.single_le_sum (fun j _ => hT0 s j r) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun j _ => hT0 b j r) (Finset.mem_univ s))
  obtain ⟨_, _, hSpectrum⟩ :=
    pilotGrazingLeftRow_spectrum n 0 (c := 1) zero_lt_one (0 : ℕ → ℕ) U hU S hS
  refine ⟨U, hU, ?_⟩
  intro t ht l hl y p g f hg hf
  choose R hR hEq using fun (s : Bool) (i : Component) => hRead s i t ht hl y p
  have hBounds (s : Bool) (i j : Component) :
      PilotGrazingSymbolBounds l 1 0 0 0 U (R s i j) := by
    obtain ⟨hSmooth, hInner, hOuter⟩ := hR s i j 1 0
    refine ⟨hSmooth, fun r z hz => (hInner r z hz).trans (hTU s i r), fun r z hz => ?_⟩
    exact (hOuter r z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hTU s i r) (by simp)) (by positivity))
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  obtain ⟨N, hN⟩ := exists_nat_ge l
  have hN₁ : 1 ≤ (N : ℝ) := hl₁.trans hN
  have hNl : l ≤ (N : ℝ)^2 := hN.trans (by
    rw [pow_two]
    exact le_mul_of_one_le_right (zero_le_one.trans hN₁) hN₁)
  have hEnvelope (s : Bool) (i : Component) :
      ∃ D : Env, ∀ x, D x = pilotGrazingLeftRow l y p (R s i) f x := by
    obtain ⟨D, _, _, hD, _⟩ :=
      hSpectrum N l hl₁ hNl y p g f hg hf (fun _ _ => R s i)
        (fun _ _ j => hBounds s i j)
    exact ⟨D 0 0, hD 0 0⟩
  choose D hD using hEnvelope
  exact ⟨R, D, hBounds, hD, fun s i => hEq s i f (D s i) (hD s i)⟩

end QG.Scalar.Fields
