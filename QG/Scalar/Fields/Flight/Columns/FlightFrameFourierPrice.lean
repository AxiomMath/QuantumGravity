import QG.Scalar.Fields.Flight.Columns.FlightFrameFourierTests

/-! At a prescribed weak order, absorb the small-frequency cost
uniformly on the same compact chart by taking the auxiliary solve
to a higher order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

def FlightFrameFourierPrice (c : Constants) (U : Out) (V : In)
    (z : Space3 → Jet) (v w : amplitudeSpace) (l M : ℝ) (n : ℕ) : Prop :=
  ∃ a : Trial, (∀ i, flightFrameBandCut l (a i) = a i) ∧
    let f := flightFrameJetSpectrum l (flightFrameRestoredQ c l (U v)) (flightFrameRestoredP c l (U v)) a
    let H := flightFrameLoad c z f
    (∑ i, ‖f i‖) ≤ M * l^2 ∧
    (∀ i j, let R := H (.inr (i,some j))
      ‖R - flightFrameBandCut l R‖ ≤ M * (l⁻¹)^n) ∧
    (∀ i, ‖flightFrameLoadForce l H (.inr i)‖ ≤ M * (l⁻¹)^(3*n+4)) ∧
    (∀ i, ‖U (V (fun j => flightFrameLoadForce l H (.inl j) +
      flightFrameRestoredP c l (U w) j)) i‖ ≤ M * (l⁻¹)^n) ∧
    (∀ i, ‖U (V (fun j => H (.inl j) - flightFrameRestoredQ c l (U w) j)) i‖ ≤ M * (l⁻¹)^n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flight_frame_fourier_price {c : Constants} (B : StationaryEnergy c)
    {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I K : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      IsCompact K → K ⊆ I →
      ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l M : ℝ}, 2 ≤ l → 0 ≤ M →
      ∀ (v w : amplitudeSpace) (n : ℕ),
      FlightFrameFourierPrice c U V (flightFrameBase c (y t) (B.lift (y t))) v w l M n →
      FlightFrameWeak c (y t) (B.lift (y t)) (flightFrameRestore c l v)
        (flightFrameRestore c l w) (C * M * (l⁻¹)^n) := by
  obtain ⟨D,hD,test⟩ := flight_frame_fourier_tests hU hV
  filter_upwards [flight_frame_jet_entries (E := E) B] with r h
  intro I K y hI hy hSmooth hK hKI
  obtain ⟨hCoeff,hFourier⟩ := h hI hy hSmooth
  obtain ⟨C,hC,hLow⟩ := hFourier hK hKI
  let N := max 1 C
  have hN : 1 ≤ N := le_max_left ..
  refine ⟨D*N,one_le_mul_of_one_le_of_one_le hD hN,?_⟩
  intro t ht l M hl hM v w n hPrice
  let z := flightFrameBase c (y t) (B.lift (y t))
  have hz (i j : Index) : Measurable (flightFrameJetEntry c z i j) ∧
      ∃ B : ℝ, ∀ x, ‖flightFrameJetEntry c z i j x‖ ≤ B := by
    obtain ⟨B,_,hB⟩ := (hCoeff i j).multiplier hI hK hKI
    exact ⟨(hB t ht).1.continuous.measurable,B,fun x =>
      (Complex.norm_real _).symm.trans_le ((hB t ht).2.2.1 x)⟩
  obtain ⟨a,ha,hf,hTail,hAux,hForce,hMom⟩ := hPrice
  let f := flightFrameJetSpectrum l (flightFrameRestoredQ c l (U v)) (flightFrameRestoredP c l (U v)) a
  let A := C * (M*l^2)
  let L := N * M * (l⁻¹)^n
  let δ := (l⁻¹)^(n+2)
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  have hM' : M ≤ N * M := le_mul_of_one_le_left hM hN
  have hL : M * (l⁻¹)^n ≤ L := mul_le_mul_of_nonneg_right hM' (by positivity)
  have hsmall : A * δ ≤ L := by
    calc
      _ = C * M * (l⁻¹)^n := by
        dsimp only [A,δ]
        rw [pow_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) hM) (by positivity)
  have haux : M * (l⁻¹)^(3*n+4) ≤ δ^2*L := by
    calc
      _ = δ^2 * (M*(l⁻¹)^n) := by
        dsimp only [δ]
        rw [← pow_mul,show 3*n+4 = (n+2)*2+n by omega,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
  rw [mul_assoc D N M,mul_assoc D]
  refine test hz hl ((show 0 ≤ M*(l⁻¹)^n by positivity).trans hL)
    (show 0 < δ by unfold δ; positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl₁))
    (show 0 ≤ A by unfold A; positivity) hsmall v w a ha ?_ ?_
  · intro i
    filter_upwards [hLow t ht f i] with k hk
    exact fun _ => hk.trans (mul_le_mul_of_nonneg_left hf hC)
  exact ⟨fun i j => (hTail i j).trans hL,fun i => (hAux i).trans haux,
    fun i => (hForce i).trans hL,fun i => (hMom i).trans hL⟩

end QG.Scalar.Fields
