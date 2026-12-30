import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCharge

/-! An inhomogeneous derivative entry in the weak equation. The
two signed charges cancel exactly. Only the sharp cut and the
auxiliary residual enter the two physical prices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameTimeSource (i : Config) (a : Axis) (g : FourierLp) : Data :=
  Pi.single (.inr (i,some a)) g

private theorem timeJetPrice_scale (c : Constants) {l : ℝ} (hl : 2 ≤ l)
    (z : Space3 → Jet) (v : Trial) (i : Config) (a : Axis) (g : FourierLp) :
    let b := Real.sqrt c.hbar / Real.sqrt 2
    let X := flightFrameAct (flightFrameAuxColumn l) v
    let R := flightFrameTimeSource i a g
    let Y := flightFrameAct (flightFrameJetMatrix c z l) X + R
    let f := flightFrameJetSpectrum l 0 0 ((b/l:ℝ) • v)
    let T := flightFrameLoad c z f + (b*l:ℝ) • R
    (∀ j, flightFrameJetScale l j • T j = ((b*l:ℝ):ℂ) • Y j) ∧
      (∑ j, ‖f j‖) ≤ |b| * l * ∑ j, ‖X j‖ := by
  intro b X R Y f T
  have zero {ι κ : Type} [Fintype κ] (A : Matrix ι κ (Op)) :
      flightFrameAct A 0 = 0 := by
    funext j
    simp [flightFrameAct]
  have hX : flightFrameTrialJet l 0 v = X := by
    have he : (fun j => flightFrameJ ((0:Slots) j)) = 0 := by funext j; simp
    rw [flightFrameTrialJet,he,zero,zero,zero_add,zero_add]
  have hQ : flightFrameRestoredQ c l 0 = 0 := by
    funext j
    simp [flightFrameRestoredQ]
  have hP : flightFrameRestoredP c l 0 = 0 := by
    funext j
    simp [flightFrameRestoredP]
  have h := flight_frame_trial_read c hl z 0 v
  rw [hX,hQ,hP] at h
  refine ⟨fun j => ?_,h.2⟩
  have hr : flightFrameJetScale l j • R j = R j := by
    by_cases he : j = .inr (i,some a)
    · simp only [he,flightFrameJetScale,flightFrameJetWeight,mul_zero,pow_zero,one_smul]
    simp only [R,flightFrameTimeSource,Pi.single_eq_of_ne he,smul_zero]
  dsimp only [T,Y,Pi.add_apply,Pi.smul_apply]
  rw [smul_add,h.1 j,smul_comm (flightFrameJetScale l j),hr,smul_add,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem flight_frame_time_jet_price (c : Constants) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (1:ℝ), ∀ {l M : ℝ}, 2 ≤ l → 0 ≤ M → ∀ (n : ℕ)
    (z : Space3 → Jet) (v : Trial) (i : Config) (a : Axis) (g : FourierLp),
    (∀ u : Data, ∀ j : AuxiliarySlot,
      ∀ᵐ k ∂volume, ‖flightFrameLoad c z u (.inr (.inr j,none)) k‖ ≤ D * ∑ r, ‖u r‖) →
    let X := flightFrameAct (flightFrameAuxColumn l) v
    let R := flightFrameTimeSource i a g
    let Y := flightFrameAct (flightFrameJetMatrix c z l) X + R
    let w := (l^2 : ℝ) • flightFrameTimeCharge V l Y
    (∑ j, ‖X j‖) ≤ M → (∀ j, flightFrameJ (Y j) = Y j) →
    (∀ j, ‖Y j - flightFrameBandCut l (Y j)‖ ≤ M * (l⁻¹)^(3*n+7)) →
    (∀ j, ‖flightFrameAct (flightFrameAuxColumn l)ᴴ Y j‖ ≤ M * (l⁻¹)^(3*n+7)) →
    let b := Real.sqrt c.hbar / Real.sqrt 2
    let f := flightFrameJetSpectrum l 0 0 ((b/l:ℝ) • v)
    let T := flightFrameLoad c z f + (b*l:ℝ) • R
    let L := C * M * (l⁻¹)^n
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∃ A ≥ (0:ℝ), A * δ ≤ L ∧
      (∀ j, ∀ᵐ k ∂volume, ‖T (.inr (.inr j,none)) k‖ ≤ A) ∧
      FlightFrameFourierError c U V l δ L T w := by
  obtain ⟨E,hE,recover⟩ := flight_frame_screen_recover
  let b := Real.sqrt c.hbar / Real.sqrt 2
  let C := max 1 (max (D*|b|) (E * |b|))
  have hC : 1 ≤ C := le_max_left ..
  have hB : |b| ≤ C := (le_mul_of_one_le_left (abs_nonneg _) hE).trans
    ((le_max_right ..).trans (le_max_right ..))
  refine ⟨C,hC,?_⟩
  intro l M hl hM n z v i a g hLow X R Y w hX hY tail aux _ f T L
  have hl₁ : 1 ≤ l := one_le_two.trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  let α := ((b*l:ℝ):ℂ)
  let δ := (l⁻¹)^(n+2)
  let A := D * (|b| * l * M)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : A * δ ≤ L := by
    have h : A * δ = (D * |b|) * M * (l⁻¹)^n * l⁻¹ := by
      unfold A δ
      rw [pow_add]
      field_simp
    rw [h]
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hl₁)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hM) (by positivity)
  refine ⟨δ,hδ,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl₁),A,by unfold A; positivity,
    hsmall,?_,?_⟩
  · intro j
    have hR : R (.inr (.inr j,none)) = 0 := by simp [R,flightFrameTimeSource]
    simp only [T,Pi.add_apply,Pi.smul_apply,hR,smul_zero,add_zero]
    filter_upwards [hLow f j] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_left ((timeJetPrice_scale c hl z v i a g).2.trans
      (mul_le_mul_of_nonneg_left hX (by positivity))) hD)
  have he : ∀ j, flightFrameJetScale l j • T j = α • Y j :=
    (timeJetPrice_scale c hl z v i a g).1
  obtain ⟨hT,hAux⟩ := flight_frame_jet_recover hl (show 0 ≤ M*(l⁻¹)^(3*n+7) by positivity)
    T Y α he tail aux
  let B := |b| * M * (l⁻¹)^(3*n+4)
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have high : l^2 * ‖α‖ * (M*(l⁻¹)^(3*n+7)) = B := by
    simp only [α,B,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hl₀]
    rw [show 3*n+7 = 3*n+4+3 by omega,pow_add _ (3*n+4)]
    field_simp
  rw [high] at hT hAux
  have haux : B ≤ δ^2*L := by
    have h : B = δ^2 * (|b| * M*(l⁻¹)^n) := by
      unfold B δ
      rw [← pow_mul,show 3*n+4 = (n+2)*2+n by omega,pow_add]
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB hM) (by positivity)) (sq_nonneg _)
  let P := fun j => T (.inl j) - flightFrameRestoredQ c l (U w) j
  let F := fun j => flightFrameLoadForce l T (.inl j) + flightFrameRestoredP c l (U w) j
  obtain ⟨hp,hf⟩ := flight_frame_jet_recover_free c hl T (U w) hT
  obtain ⟨p',f'⟩ := recover hl hB₀ P F hp hf (by
    intro s j
    have hzero : flightFrameCharge l Y (U w) s = 0 := flight_frame_time_charge hU hV hl Y hY s
    rw [flight_frame_charge c hl T Y (U w) s he,hzero,smul_zero,Pi.zero_apply,norm_zero]
    exact hB₀)
  have final : E*l^4*B ≤ L := by
    have h : E*l^4*B = E * |b| * M * (l⁻¹)^(3*n) := by
      unfold B
      rw [pow_add]
      field_simp
    rw [h]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hM)
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl₁) (by omega : n ≤ 3*n))
      (by positivity) (mul_nonneg (zero_le_one.trans hC) hM)
  have hBL : B ≤ L :=
    (le_mul_of_one_le_left hB₀ (one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hl₁))).trans final
  refine ⟨fun j r => (hT (.inr (j,some r))).trans hBL,fun j => (hAux j).trans haux,?_,?_⟩
  · intro j
    rw [← flight_frame_screen_op hU hV]
    exact (f' j).trans final
  intro j
  rw [← flight_frame_screen_op hU hV]
  exact (p' j).trans final

end QG.Scalar.Fields
