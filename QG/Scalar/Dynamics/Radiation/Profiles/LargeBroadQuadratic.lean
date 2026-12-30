import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Scattering.RadialRegistration

/-! The quadratic shell on the dilated common free-energy core. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Pull a banded quadratic shell back to the incident frame. Its linear
cap price gives a loss of three free-energy orders on the common core. -/
theorem broad_quadratic_pull (c : Constants) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ {l r A : ℝ} (hl : 1 ≤ l), l ≤ r →
      ∀ Q, PulseQuadraticBand completedSectors c Q r d A →
        let E := (completedSectors.fock c.hbar).energy
        ∃ T : Module.End ℂ (movingEnergyCore E),
          (∀ v, (T v).1 = (completedSectors.scaling l).symm (Q (newtonCubicScaled c hl v))) ∧
          ∀ m, movingCoreBound T m (m+3) (C m*(A*(1+r/l))) := by
  choose C hC price using fun m : ℕ => newton_cubic_power m d hd
  refine ⟨C, hC, ?_⟩
  intro l r A hl hlr Q hBand E
  let V := completedSectors.scaling l
  let U := newtonCubicScaled c hl
  let T₀ := V.symm.toLinearMap.comp (Q.comp U)
  have hl₀ := zero_lt_one.trans_le hl
  have hr₀ := hBand.radius
  have hRatio : 0 ≤ r/l := div_nonneg hr₀.le hl₀.le
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  have hCore (t : ℝ) (ht : 0 ≤ t) (v : completedHilbert.E) (hv : E.P (Iic t) v = v) :
      v ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨z, hz, _⟩ := reached_wait_capped_power E hE ht (Nat.cast_nonneg m) hv
    exact graphExists.mpr ⟨z, hz⟩
  have hSym (u v : movingEnergyCore E) : ⟪T₀ u, v.val⟫_ℂ = ⟪u.val, T₀ v⟫_ℂ := by
    change ⟪V.symm (Q (U u)), v.val⟫_ℂ = ⟪u.val, V.symm (Q (U v))⟫_ℂ
    rw [← V.inner_map_map (V.symm (Q (U u))) v.val,
      ← V.inner_map_map u.val (V.symm (Q (U v))), V.apply_symm_apply, V.apply_symm_apply]
    exact hBand.symmetric (U u) (U v)
  have hScale (t : ℝ) (v : completedHilbert.E) :
      (E.P (Iic (t/l))) (V v) = V (E.P (Iic t) v) := by
    have h := rareReturn_reached_comoving_cap (x := base c) completedSectors rfl hl₀ t (V v)
    change V (E.P (Iic t) (V.symm (V v))) = E.P (Iic (t/l)) (V v) at h
    rw [V.symm_apply_apply] at h
    exact h.symm
  have hLab (t : ℝ) (v : movingEnergyCore E) (hv : E.P (Iic t) v.val = v.val) :
      boundedEnergy (base c) (t/l) (U v).val := by
    change E.P (Iic (t/l)) (V v.val) = V v.val
    rw [hScale, hv]
  have hWidth : (d-1)/r ≤ d/l :=
    (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hr₀.le).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hd) hl₀ hlr)
  have hTransfer (t : ℝ) (_ : 0 ≤ t) (v : movingEnergyCore E) (hv : E.P (Iic t) v.val = v.val) :
      E.P (Iic (t+d)) (T₀ v) = T₀ v := by
    have hOut : boundedEnergy (base c) (t/l + (d-1)/r) (Q (U v)) :=
      hBand.transfer (t/l) (U v) (hLab t v hv)
    have hLe : t/l + (d-1)/r ≤ (t+d)/l := by
      rw [add_div]
      exact add_le_add le_rfl hWidth
    apply V.injective
    change V (E.P (Iic (t+d)) (V.symm (Q (U v)))) = V (V.symm (Q (U v)))
    rw [← hScale (t+d), V.apply_symm_apply]
    exact boundedEnergy_mono hLe hOut
  have hCap (t : ℝ) (ht : 0 ≤ t) (v : movingEnergyCore E) (hv : E.P (Iic t) v.val = v.val) :
      ‖T₀ v‖ ≤ (A*(1+r/l))*(1+t)*‖v.val‖ := by
    let p := 1+t*(r/l)
    have hp : 1 ≤ p := le_add_of_nonneg_right (mul_nonneg ht hRatio)
    have hCut : t/l ≤ p/r := (le_div_iff₀ hr₀).mpr (calc
      _ = t*(r/l) := by ring
      _ ≤ p := le_add_of_nonneg_left zero_le_one)
    have hPrice : p ≤ (1+r/l)*(1+t) := calc
      _ ≤ p+(r/l+t) := le_add_of_nonneg_right (add_nonneg hRatio ht)
      _ = _ := by dsimp only [p]; ring
    have hBandCap := hBand.cap p hp (U v) (boundedEnergy_mono hCut (hLab t v hv))
    have hNorm : ‖(U v).val‖ = ‖v.val‖ := V.norm_map _
    rw [hNorm] at hBandCap
    change ‖V.symm (Q (U v))‖ ≤ _
    rw [V.symm.norm_map, mul_assoc A]
    exact hBandCap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPrice hBand.nonneg) (norm_nonneg _))
  have hK : 0 ≤ A*(1+r/l) := mul_nonneg hBand.nonneg (by positivity)
  have hBound (m : ℕ) (v : movingEnergyCore E) :
      E.graphBound m (T₀ v) (C m * (A*(1+r/l)) * ‖movingCorePower E (m+3) v‖) :=
    price m E hE (movingEnergyCore E) hCore T₀ hSym hK hTransfer hCap v
      (movingCorePower_graph E (m+3) v)
  have hMem (v : movingEnergyCore E) : T₀ v ∈ movingEnergyCore E :=
    (Submodule.mem_iInf _).mpr fun m => (hBound m v).choose_spec.1.1
  let T := T₀.codRestrict (movingEnergyCore E) hMem
  refine ⟨T, fun _ => rfl, ?_⟩
  intro m v
  obtain ⟨z, hz, hNorm⟩ := hBound m v
  rw [graphUnique (movingCorePower_graph E m (T v)) hz]
  exact hNorm

end QG.Scalar.Dynamics.Radiation
