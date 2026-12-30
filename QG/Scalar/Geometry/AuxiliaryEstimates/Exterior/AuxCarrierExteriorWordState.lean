import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted
import QG.Scalar.Geometry.Spacetime.HarmonicStateNorm

/-! The finite wave system for a fixed number of carrier commutes. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Fields

/-- All coordinate words through order n, together with the carrier component. -/
abbrev CarrierExteriorWord (n : ℕ) := (Σ m : Fin (n + 1), Fin m.val → Index) × ReducedComponent

def carrierExteriorWordField (Z : Development) (n : ℕ) (i : CarrierExteriorWord n) : Function4 :=
  exteriorD4Word (List.ofFn i.1.2) (carrierField Z i.2)

def carrierExteriorWordState (Z : Development) (n : ℕ) (N : Function4)
    (V : Four → Axis → ℝ) (p : Four) (i : CarrierExteriorWord n) : ADMFirstOrderState :=
  admScalarWaveState N V (carrierExteriorWordField Z n i) p

/-- Every component's nonempty coordinate jet through order n+1 is a
first derivative of one field in the order-n ADM system. -/
theorem carrierExteriorWordState_rate {Z : Development} {n : ℕ} {N : Function4}
    {V : Four → Axis → ℝ} {p : Four} (hN : N p ≠ 0) (j : ReducedComponent)
    (L : List Index) (hL : L.length ≤ n + 1) (hNonempty : L ≠ []) :
    ‖exteriorD4Word L (carrierField Z j) p‖ ≤
      admJetFactor (N p) (V p) * ‖carrierExteriorWordState Z n N V p‖ := by
  cases L with
  | nil => exact (hNonempty rfl).elim
  | cons k L =>
    have h : L.length < n + 1 := by simpa using hL
    let i : CarrierExteriorWord n := (⟨⟨L.length,h⟩,L.get⟩,j)
    have hi : carrierExteriorWordField Z n i = exteriorD4Word L (carrierField Z j) := by
      unfold carrierExteriorWordField
      rw [show List.ofFn i.1.2 = L from List.ofFn_get L]
    rw [exteriorD4Word, ← hi,Real.norm_eq_abs]
    refine (adm_wave_state_first_jet (V := V) (carrierExteriorWordField Z n i) hN k).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (carrierExteriorWordState Z n N V p) i)
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (admJetFactor_ge_one ..))

end QG.Scalar.Geometry.AuxiliaryPrice
