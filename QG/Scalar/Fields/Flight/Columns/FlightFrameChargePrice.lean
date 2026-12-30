import QG.Scalar.Fields.Flight.Columns.FlightFrameCharge
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetRecover
import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenRecover
import QG.Scalar.Fields.Flight.Columns.FlightFrameFourierPrice

/-! Undo the jet scaling and the two signs. The normalized
free equation pays five powers and the auxiliary pays three. -/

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

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ

variable {l : ℝ}

theorem flight_frame_charge_price (c : Constants) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∃ C ≥ (1:ℝ), ∀ {l M : ℝ}, 2 ≤ l → 0 ≤ M → ∀ (n : ℕ)
    (z : Space3 → Jet) (v w : amplitudeSpace) (a : Trial),
    (∀ i, flightFrameBandCut l (a i) = a i) →
    let X := flightFrameTrialJet l (U v) a
    let Y := flightFrameAct (flightFrameJetMatrix c z l) X
    (∑ i, ‖X i‖) ≤ M →
    (∀ i, ‖Y i - flightFrameBandCut l (Y i)‖ ≤ M * (l⁻¹)^(3*n+7)) →
    (∀ i, ‖flightFrameAct (flightFrameAuxColumn l)ᴴ Y i‖ ≤ M * (l⁻¹)^(3*n+7)) →
    (∀ s i, ‖flightFrameCharge l Y (U w) s i‖ ≤ M * (l⁻¹)^(n+5)) →
    FlightFrameFourierPrice c U V z v w l (C*M) n := by
  obtain ⟨D,hD,recover⟩ := flight_frame_screen_recover
  let b := Real.sqrt c.hbar / Real.sqrt 2
  let d := max 1 |b|
  have hd : 1 ≤ d := le_max_left ..
  have hd₀ := zero_le_one.trans hd
  let C := D*d
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD hd
  have hbC : |b| ≤ C := (le_max_right ..).trans (le_mul_of_one_le_left hd₀ hD)
  refine ⟨C,hC,?_⟩
  intro l M hl hM n z v w a ha X Y hX hY hAux hCharge
  let f := flightFrameJetSpectrum l (flightFrameRestoredQ c l (U v))
    (flightFrameRestoredP c l (U v)) ((b/l:ℝ) • a)
  let H := flightFrameLoad c z f
  let B := ((b*l:ℝ):ℂ)
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  have hB : ‖B‖ = |b| * l := by
    simp only [B,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hl₀.le]
  have htrial := flight_frame_trial_read c hl z (U v) a
  have he : ∀ i, flightFrameJetScale l i • H i = B • Y i := htrial.1
  obtain ⟨hT,hA⟩ := flight_frame_jet_recover hl (show 0 ≤ M*(l⁻¹)^(3*n+7) by positivity)
    H Y B he hY hAux
  have high : l^2 * ‖B‖ * (M*(l⁻¹)^(3*n+7)) = |b| * M * (l⁻¹)^(3*n+4) := by
    rw [hB,show 3*n+7 = 3*n+4+3 by omega,pow_add _ (3*n+4)]
    field_simp
  rw [high] at hT hA
  have lower {r : ℕ} (hr : r ≤ 3*n+4) {c' : ℝ} (hc : |b| ≤ c') :
      |b| * M * (l⁻¹)^(3*n+4) ≤ c' * M * (l⁻¹)^r :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc hM)
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl₁) hr)
      (by positivity) (mul_nonneg ((abs_nonneg _).trans hc) hM)
  let P := fun i => H (.inl i) - flightFrameRestoredQ c l (U w) i
  let F := fun i => flightFrameLoadForce l H (.inl i) + flightFrameRestoredP c l (U w) i
  let L := d * M * (l⁻¹)^(n+4)
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨hp,hf⟩ := flight_frame_jet_recover_free c hl H (U w)
    (fun i => (hT i).trans (show _ ≤ L from lower (by omega) (le_max_right ..)))
  have hSign (s : Bool) (i : Component) :
      ‖flightFrameAct flightFrameScreenOp (fun j =>
        (if s then -Complex.I else Complex.I) • flightFrameP l (P j) +
          ((l:ℂ)⁻¹)^2 • flightFrameQ l (F j)) i‖ ≤ L := by
    rw [flight_frame_charge c hl H Y (U w) s he,Pi.smul_apply,norm_smul]
    refine (mul_le_mul_of_nonneg_left (hCharge s i) (norm_nonneg _)).trans ?_
    rw [show ‖B‖ = _ from hB,show n+5 = n+4+1 by omega,pow_succ]
    calc
      _ = |b| * M * (l⁻¹)^(n+4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) hM) (by positivity)
  obtain ⟨p,f'⟩ := recover hl hL P F hp hf hSign
  have hFinal : D*l^4*L = C*M*(l⁻¹)^n := by
    unfold L C
    rw [pow_add]
    field_simp
  rw [hFinal] at p f'
  refine ⟨(b/l:ℝ) • a,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Pi.smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,ha]
  · refine htrial.2.trans ((mul_le_mul_of_nonneg_left hX (by positivity)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hbC hM)
      (by nlinarith : l ≤ l^2) hl₀.le (mul_nonneg (zero_le_one.trans hC) hM)
  · exact fun i j => (hT (.inr (i,some j))).trans (lower (by omega) hbC)
  · exact fun i => (hA i).trans (lower le_rfl hbC)
  · intro i
    rw [← flight_frame_screen_op hU hV]
    exact f' i
  · intro i
    rw [← flight_frame_screen_op hU hV]
    exact p i

end QG.Scalar.Fields
