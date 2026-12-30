import QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJointPrice

/-! Transport a Cartesian coefficient to the incident joint graph.
The number weight is one on both sides of the dilation. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {H : Hilbert} (S : Sectors H) {h u : ℝ} (hu : 0 < u)

local notation "J" => S.jointEnergy h 1
local notation "E" => S.jointEnergy (u*h) 1
local notation "U" => S.scaling u

/-- The joint graph at the scaled Planck constant is exact. -/
def newtonSpinScale : movingEnergyCore J →ₗ[ℂ] movingEnergyCore E :=
  ((U).toLinearMap.comp (movingEnergyCore J).subtype).codRestrict _ fun v =>
    (Submodule.mem_iInf _).mpr fun m =>
      ((rareReturn_incident_joint_dilation S hu m v.val (movingCorePower J m v)).mpr
        (movingCorePower_graph J m v)).choose

variable (hh : 0 < h) {V : Set Space3} (hV : MeasurableSet V)
  {l k : ℕ} (B : NewtonSpin k →L[ℂ] NewtonSpin l)

local notation "Y" => newtonSpinScale S (h := h) hu
local notation "Z" => newtonSpinSeries S h (mul_pos hu hh) hV

/-- Only the incident frame changes. The operator on the active
spin legs is still the one on the fixed physical annulus. -/
def newtonSpinScaled : movingEnergyCore J →ₗ[ℂ] H.E :=
  (U).symm.toLinearMap.comp ((Z B).comp Y)

local notation "A" => newtonSpinScaled S hu hh hV

theorem newtonSpinScaled_adjoint (v w : movingEnergyCore J) :
    ⟪A B v,w.val⟫_ℂ = ⟪v.val,A B.adjoint w⟫_ℂ := by
  change ⟪(U).symm (Z B (Y v)),w.val⟫_ℂ =
    ⟪v.val,(U).symm (Z B.adjoint (Y w))⟫_ℂ
  rw [(U).symm.inner_map_eq_flip, ← (U).inner_map_eq_flip]
  exact newtonSpinSeries_adjoint S h (mul_pos hu hh) hV B (Y v) (Y w)

theorem newtonSpinScaled_coherent {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : movingEnergyCore J) (hv : v.val = S.expVec g) :
    ⟪S.expVec f,A B v⟫_ℂ =
      ⟪newtonSpinProduct l (newton_indicator_amp hV (dilate_valid hu hf)),
        B (newtonSpinProduct k (newton_indicator_amp hV (dilate_valid hu hg)))⟫_ℂ *
      Complex.exp (pairAmp f g) := by
  have hg' : (Y v).val = S.expVec (dilate u g) := by
    change U v.val = _
    rw [hv, S.scalingLaw u hu g hg]
  change ⟪S.expVec f,(U).symm (Z B (Y v))⟫_ℂ = _
  rw [← (U).inner_map_eq_flip, S.scalingLaw u hu f hf,
    newtonSpinSeries_coherent S h (mul_pos hu hh) hV B (dilate_valid hu hf) (dilate_valid hu hg)
      (Y v) hg', ← S.scalingLaw u hu f hf, ← S.scalingLaw u hu g hg,
    LinearIsometryEquiv.inner_map_map, S.coherent_pair hf hg]

/-- Retain the incident cap on all spectators. The added energy
and number of l outgoing spin legs fit in the common allowance d. -/
theorem newtonSpinScaled_cap {R d : ℝ} (hR : ∀ x ∈ V, ‖x‖ ≤ R)
    (hd : (l:ℝ)*(1+u*h*R) ≤ d) {n : ℕ} (hn : l+k ≤ n+n)
    {b : ℝ} (hb : 0 ≤ b) (v : movingEnergyCore J) (hv : (J).P (Iic b) v.val = v.val) :
    (J).P (Iic (b+d)) (A B v) = A B v ∧
    ‖A B v‖ ≤ (1+(l:ℝ))^l * ‖B‖ * (1+b)^n * ‖v.val‖ := by
  have hv' : (E).P (Iic b) (Y v).val = (Y v).val :=
    (newton_cubic_joint_cap_dilation S hu b _).trans (congrArg U hv)
  obtain ⟨hCap,hNorm⟩ := newtonSpinSeries_cap S h (mul_pos hu hh) hV B hR hb (Y v) hv'
  have hZ : U (A B v) = Z B (Y v) := (U).apply_symm_apply _
  constructor
  · apply (U).injective
    rw [← newton_cubic_joint_cap_dilation S hu, hZ]
    let y := Z B (Y v)
    let b₀ := b + l*(1+u*h*R)
    have hSub : Iic b₀ ⊆ Iic (b+d) := Iic_subset_Iic.mpr (add_le_add_right hd _)
    calc
      _ = (E).P (Iic (b+d)) ((E).P (Iic b₀) y) := congrArg _ hCap.symm
      _ = (E).P (Iic b₀) y := by
        change ((E).P (Iic (b+d)) * (E).P (Iic b₀)) y = _
        rw [← (E).inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hSub]
      _ = _ := hCap
  · have hPow : Real.sqrt ((1+b)^(l+k)) ≤ (1+b)^n := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by rw [pow_two, ← pow_add]; exact pow_le_pow_right₀ (by linarith) hn⟩
    rw [← (U).norm_map (A B v),hZ]
    have hVal : ‖(Y v).val‖ = ‖v.val‖ := (U).norm_map _
    rw [hVal,mul_comm ‖B‖] at hNorm
    exact hNorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPow (by positivity)) (norm_nonneg _))

end QG.Scalar.Fields
