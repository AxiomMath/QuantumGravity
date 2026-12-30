import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorWordState

/-! Centring on a ball subtracts a constant without changing the wave equation or its rates. -/

noncomputable section
open QG.ScalarModel

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Fields

/-- Subtract an independent constant from each commuted field. -/
def carrierExteriorCentredWordField (Z : Development) (n : ℕ)
    (a : CarrierExteriorWord n → ℝ) (i : CarrierExteriorWord n) : Function4 :=
  fun q => carrierExteriorWordField Z n i q - a i

def carrierExteriorCentredWordState (Z : Development) (n : ℕ)
    (a : CarrierExteriorWord n → ℝ) (N : Function4) (V : Four → Axis → ℝ)
    (p : Four) (i : CarrierExteriorWord n) : ADMFirstOrderState :=
  admScalarWaveState N V (carrierExteriorCentredWordField Z n a i) p

@[simp] theorem carrierExteriorCentredWordField_zero (Z : Development) (n : ℕ)
    (i : CarrierExteriorWord n) :
    carrierExteriorCentredWordField Z n 0 i = carrierExteriorWordField Z n i := by
  funext p
  simp [carrierExteriorCentredWordField]

@[simp] theorem carrierExteriorCentredWordState_zero (Z : Development) (n : ℕ)
    (N : Function4) (V : Four → Axis → ℝ) (p : Four) :
    carrierExteriorCentredWordState Z n 0 N V p = carrierExteriorWordState Z n N V p := by
  funext i
  simp only [carrierExteriorCentredWordState, carrierExteriorWordState, carrierExteriorCentredWordField_zero]

theorem d4_carrierExteriorCentredWordField (Z : Development) (n : ℕ)
    (a : CarrierExteriorWord n → ℝ) (i : CarrierExteriorWord n) (k : Index) :
    d4 (carrierExteriorCentredWordField Z n a i) k = d4 (carrierExteriorWordField Z n i) k := by
  funext p
  change ((fderiv ℝ (fun q => carrierExteriorWordField Z n i q - a i) p) (unit4 k)) = _
  rw [fderiv_sub_const]
  rfl

theorem box_carrierExteriorCentredWordField (Z : Development) (n : ℕ)
    (a : CarrierExteriorWord n → ℝ) (i : CarrierExteriorWord n) (p : Four) :
    box Z.1 (carrierExteriorCentredWordField Z n a i) p = box Z.1 (carrierExteriorWordField Z n i) p := by
  simp only [box, d4_carrierExteriorCentredWordField]

/-- The centred state controls all nonempty words through one above its order. -/
theorem carrierExteriorCentredWordState_rate {Z : Development} {n : ℕ}
    {N : Function4} {V : Four → Axis → ℝ} {p : Four} (hN : N p ≠ 0)
    (a : CarrierExteriorWord n → ℝ) (j : ReducedComponent) (L : List Index)
    (hL : L.length ≤ n + 1) (hNonempty : L ≠ []) :
    ‖exteriorD4Word L (carrierField Z j) p‖ ≤
      admJetFactor (N p) (V p) * ‖carrierExteriorCentredWordState Z n a N V p‖ := by
  cases L with
  | nil => exact (hNonempty rfl).elim
  | cons k L =>
    have h : L.length < n + 1 := by simpa using hL
    let i : CarrierExteriorWord n := (⟨⟨L.length,h⟩,L.get⟩,j)
    have hi : carrierExteriorWordField Z n i = exteriorD4Word L (carrierField Z j) := by
      unfold carrierExteriorWordField
      rw [show List.ofFn i.1.2 = L from List.ofFn_get L]
    rw [exteriorD4Word, ← hi, ← d4_carrierExteriorCentredWordField Z n a i k, Real.norm_eq_abs]
    refine (adm_wave_state_first_jet (V := V) _ hN k).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (carrierExteriorCentredWordState Z n a N V p) i)
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (admJetFactor_ge_one ..))

end QG.Scalar.Geometry.AuxiliaryPrice
