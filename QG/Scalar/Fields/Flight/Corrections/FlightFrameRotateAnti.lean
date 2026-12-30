import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotatePacket
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Slots" => Component → FourierLp
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Split" => Bool → Matrix Component Component (Op)

theorem flight_frame_rotate_anti {E : Type*} {K : Set E} {n m : ℕ} (hm : m < n)
    (R : Rot) {A : E → ℝ → Split}
    (h : ∀ z : ℂ, ∀ i, FlightFrameTestBound K n (fun t l u =>
      let v := fun j => flightFrameJ (z • u j)
      flightFrameRealAct (A t l) (flightFrameRotateSlots R v) i -
        flightFrameRotateSlots R (flightFrameRealAct (A t l) v) i))
    (i : Component) :
    FlightFrameTestBound K 1 (fun t l u =>
      let M := (l : ℂ)^m • A t l true
      flightFrameAct M (flightFrameRotateSlots R u) i -
        flightFrameRotateSlots R (flightFrameAct M u) i) := by
  let Q := flightFrameRotateSlots R
  let J (u : Slots) : Slots := fun j => flightFrameJ (u j)
  let X (z : ℂ) (t : E) (l : ℝ) (u : Slots) :=
    flightFrameRealAct (A t l) (Q (J (z • u))) i -
      Q (flightFrameRealAct (A t l) (J (z • u))) i
  let direct (t : E) (l : ℝ) (u : Slots) :=
    flightFrameAct (A t l false) (Q (J u)) i - Q (flightFrameAct (A t l false) (J u)) i
  let reflected (t : E) (l : ℝ) (u : Slots) :=
    flightFrameAct (A t l true) (Q u) i - Q (flightFrameAct (A t l true) u) i
  have hAdd (u v : Slots) : Q (u + v) = Q u + Q v := by
    funext j
    simp only [Q, flightFrameRotateSlots, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  have hSmul (z : ℂ) (u : Slots) : Q (z • u) = z • Q u := by
    funext j
    simp only [Q, flightFrameRotateSlots, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have hJSmul (z : ℂ) (u : Slots) : J (z • u) = conj z • J u := by
    funext j
    simp only [J, Pi.smul_apply, flight_frame_J.2]
  have hJJ (u : Slots) : J (J u) = u := funext fun j => flight_frame_J.1.2.2.1 (u j)
  have hReal (D : Split) (z : ℂ) (u : Slots) :
      flightFrameRealAct D (z • u) =
        z • flightFrameAct (D false) u + conj z • flightFrameAct (D true) (J u) := by
    change flightFrameAct (D false) (z • u) + flightFrameAct (D true) (J (z • u)) = _
    rw [hJSmul, (flight_frame_act_linear (D false) u u z).2,
      (flight_frame_act_linear (D true) (J u) (J u) (conj z)).2]
  have hExpand (z : ℂ) (t : E) (l : ℝ) (u : Slots) :
      X z t l u = conj z • direct t l u + z • reflected t l u := by
    have hJQJ : J (Q (J u)) = Q u :=
      (flight_frame_rotate_mate R (J u)).trans (congrArg Q (hJJ u))
    simp only [X, direct, reflected, hJSmul, hSmul, hReal, hJQJ, hJJ, starRingEnd_self_apply,
      hAdd, Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  have hPolar (t : E) (l : ℝ) (u : Slots) :
      reflected t l u = (1/2 : ℂ) • (X 1 t l u - Complex.I • X Complex.I t l u) := by
    rw [hExpand, hExpand]
    simp only [map_one, one_smul, Complex.conj_I, smul_add, smul_smul, mul_neg,
      Complex.I_mul_I, neg_neg, neg_one_smul]
    module
  obtain ⟨N,C,hC,hOne⟩ := h 1 i
  obtain ⟨P,D,hD,hI⟩ := h Complex.I i
  let F : ℝ := ‖(1/2 : ℂ)‖
  refine ⟨max N P,F*(C+D),by positivity,?_⟩
  intro t ht l hl p hp hP u L hL hu
  have hOne' : ‖X 1 t l u‖ ≤ C * L * (l⁻¹)^n :=
    hOne t ht hl p hp hP hL fun j => (hu j).lower (le_max_left ..)
  have hI' : ‖X Complex.I t l u‖ ≤ D * L * (l⁻¹)^n :=
    hI t ht hl p hp hP hL fun j => (hu j).lower (le_max_right ..)
  have hSub : ‖X 1 t l u - Complex.I • X Complex.I t l u‖ ≤ (C+D)*L*(l⁻¹)^n := by
    calc
      _ ≤ ‖X 1 t l u‖ + ‖Complex.I • X Complex.I t l u‖ := norm_sub_le _ _
      _ ≤ C*L*(l⁻¹)^n + D*L*(l⁻¹)^n := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact add_le_add hOne' hI'
      _ = _ := by ring
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hScale : l^m * (l⁻¹)^n ≤ (l⁻¹)^1 := by
    calc
      _ ≤ l^m * (l⁻¹)^(m+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (inv_nonneg.mpr hl₀.le) (inv_le_one_of_one_le₀ hl₁) hm)
        (pow_nonneg hl₀.le _)
      _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hl₀.ne', one_pow, one_mul]
  change ‖flightFrameAct ((l : ℂ)^m • A t l true) (Q u) i -
    Q (flightFrameAct ((l : ℂ)^m • A t l true) u) i‖ ≤ _
  simp only [flight_frame_act_smul, hSmul, Pi.smul_apply]
  rw [← smul_sub]
  change ‖(l : ℂ)^m • reflected t l u‖ ≤ _
  rw [hPolar, norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
  calc
    _ ≤ l^m * (F * ((C+D) * L * (l⁻¹)^n)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hSub (norm_nonneg _)) (pow_nonneg hl₀.le _)
    _ = F * (C+D) * L * (l^m * (l⁻¹)^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)

end QG.Scalar.Fields
