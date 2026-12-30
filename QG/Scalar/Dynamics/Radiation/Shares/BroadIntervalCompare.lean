import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalGraph

/-! Duhamel comparison on the installed intervals at every inverse power. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private broad_interval_core from QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

local notation "Auto" => Unitary completedHilbert completedHilbert

variable (c : Constants)

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

/-- Bound the discrepancy on the moving unmasked column by its square
tail. The perturbation polynomial is absorbed uniformly at all counts. -/
theorem broad_interval_compare (p : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8 : ℝ),
    ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
      {C : ℝ} {A : Set ℝ} (D : Interval c s visible first stage K near T C A)
      (F : Interval c s visible first stage K near T' C A),
    OpeningSquareForm c D.generator d R →
    (∃ B : Op completedHilbert, ‖B‖ ≤ 4*d^102 ∧
      ∀ x ∈ collisionCore (base c), ∀ y z,
        Graph D.generator.operator x y → Graph F.generator.operator x z → y-z = B x) →
    (∀ x ∈ collisionCore (base c), (Sq).P (Iic R) x = x → ∀ y z,
      Graph D.generator.operator x y → Graph F.generator.operator x z → y = z) →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ → ∀ v : completedHilbert.E, (Sq).P (Iic (R/2)) v = v →
      BroadSquarePrice c R ((d^p)⁻¹) (D.flow t) (F.flow t) v := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4*c.hbar⁻¹),
    broad_square_flow_double c (p+103)] with d hd hCost hFlow
  intro R hR s visible first stage K near T T' C A D F hForm hDiff hSame t ht v hv
  obtain ⟨B,hN,hB⟩ := hDiff
  obtain ⟨hDom,hKill⟩ := broad_interval_graph (R := R) D F B hB hSame
  have hd₀ := zero_lt_one.trans_le hd
  refine ⟨?_,(hFlow R hR D hForm ht v hv).trans (mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hd₀ p)
    (pow_le_pow_right₀ hd (Nat.le_add_right p 103))) (norm_nonneg _))⟩
  apply broad_square_extend (c := c) (R := R/2)
    (P := {u | ‖D.flow t u - F.flow t u‖ ≤ (d^p)⁻¹ * ‖u‖})
    (isClosed_le (by fun_prop) (by fun_prop)) _ v hv
  intro u hu huSq
  obtain ⟨y,hy⟩ := broad_interval_core D hu
  let M := (4*d^102) * ((d^(p+103))⁻¹ * ‖u‖)
  have hGap : ‖D.flow t u - F.flow t u‖ ≤ |t| * M := by
    apply response_stone_wait_comparison F.stone D.stone
      (LinearIsometryEquiv.refl ℂ completedHilbert.E) hy t
    intro r hr
    have htr : |t*r| ≤ c.hbar⁻¹ := by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans ht
    let z := D.flow (t*r) u
    let Q := (Sq).P (Iic R)
    refine ⟨_,hDom _ _ (stoneAlong D.stone hy (t*r)).1,?_⟩
    change ‖D.flow (t*r) y - (D.flow (t*r) y - B z)‖ ≤ M
    rw [sub_sub_cancel,show B z = B (z - Q z) by rw [map_sub,hKill,sub_zero]]
    exact (B.le_of_opNorm_le hN _).trans
      (mul_le_mul_of_nonneg_left (hFlow R hR D hForm htr u huSq) (by positivity))
  have hCoeff : |t| * (4*d^102) * (d^(p+103))⁻¹ ≤ (d^p)⁻¹ := by
    have hT : |t| * 4 ≤ d := by linarith only [ht,hCost]
    rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos hd₀ _),pow_add,← mul_assoc,
      ← mul_assoc (d^p)⁻¹,inv_mul_cancel₀ (pow_ne_zero p hd₀.ne'),one_mul]
    calc
      _ ≤ d * d^102 := mul_le_mul_of_nonneg_right hT (pow_nonneg hd₀.le _)
      _ = d^103 := by ring
  exact hGap.trans ((show |t| * M = (|t| * (4*d^102) * (d^(p+103))⁻¹) * ‖u‖ by
    unfold M; ring).trans_le (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)))

end QG.Scalar.Dynamics.Radiation
