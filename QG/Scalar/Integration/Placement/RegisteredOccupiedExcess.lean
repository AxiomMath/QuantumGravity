import QG.Scalar.Integration.Splitting.RegisteredOuterBands
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains

/-! The occupied carrier excludes excess count in laboratory energy units. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private growth from QG.Scalar.Integration.Splitting.RegisteredOuterBands

set_option autoImplicit false

variable {c : Constants} {W : Windows} {Ec : ℝ} {P : Op completedHilbert}

/-- Both orientations fix the excess-count subspace at order three. -/
theorem occupiedCarrier_fixes_excess (hP : Body.project P)
    (h : ∀ u n, ∀ᵐ k ∂volume, ∀ σ, (base c).F.wave n (P u) k σ ≠ 0 →
      Canonical.CellRegion.carrier c W Ec k)
    (U : Unitary completedHilbert completedHilbert)
    (hSandwich : ∀ u, U u - u = P (U (P u) - P u))
    {v : completedHilbert.E} (hv : ExcessCount (base c) 3 (c.mass⁻¹ ^ (3 : ℕ)) v) :
    U v = v ∧ U.symm v = v := by
  have hZero : P v = 0 := by
    apply projection_annihilates_of_inner (x := base c) hP
    apply inner_eq_zero_of_wave_disjoint (x := base c)
    intro n
    filter_upwards [hv n, h v n] with k hk hRange σ hvσ
    by_contra hpσ
    let e := (freeTotal c.hbar k).1
    have he : 0 ≤ e := by
      dsimp only [e]
      rw [freeTotal_time]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i)))
    have hn : (n : ℝ) ≤ (e / c.mass) ^ (3 : ℕ) := (hRange σ hpσ).2.2.1
    have hPrice : (e / c.mass) ^ (3 : ℕ) ≤ c.mass⁻¹ ^ (3 : ℕ) * (1 + e) ^ (3 : ℕ) := by
      rw [← mul_pow, inv_mul_eq_div]
      exact pow_le_pow_left₀ (div_nonneg he (mass_pos c).le)
        (div_le_div_of_nonneg_right (by linarith : e ≤ 1 + e) (mass_pos c).le) _
    exact (hk σ hvσ).not_ge (hn.trans hPrice)
  have hFix : U v = v := sub_eq_zero.mp (by
    rw [hSandwich v, hZero, map_zero, sub_zero, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

/-- Laboratory energy transfer and occupied carrier support give the joint
energy and count graph orders in both orientations. -/
theorem occupiedCarrier_joint (hP : Body.project P)
    (h : ∀ u n, ∀ᵐ k ∂volume, ∀ σ, (base c).F.wave n (P u) k σ ≠ 0 →
      Canonical.CellRegion.carrier c W Ec k)
    (U : Unitary completedHilbert completedHilbert)
    (hSandwich : ∀ u, U u - u = P (U (P u) - P u))
    {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (K * d) (U v) ∧ boundedEnergy (base c) (K * d) (U.symm v)) :
    JointOrders (base c).F U := by
  have hForward := growth (c := c) (V := U) hK
    (fun d hd v hv => (hTransfer d hd v hv).1)
  have hInverse := growth (c := c) (V := U.symm) hK
    (fun d hd v hv => (hTransfer d hd v hv).2)
  have hPrice : 0 ≤ c.mass⁻¹ ^ (3 : ℕ) := by positivity [mass_pos c]
  exact ⟨hForward.number (by norm_num) (by decide : 1 ≤ (3 : ℕ)) hPrice
      (fun _ hv => (occupiedCarrier_fixes_excess hP h U hSandwich hv).1),
    hInverse.number (by norm_num) (by decide : 1 ≤ (3 : ℕ)) hPrice
      (fun _ hv => (occupiedCarrier_fixes_excess hP h U hSandwich hv).2)⟩

end QG.Scalar.Integration.RegisteredSplitting
