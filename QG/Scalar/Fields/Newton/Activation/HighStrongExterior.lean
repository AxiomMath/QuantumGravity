import QG.Scalar.Fields.Newton.Activation.HighActivationGraph
import QG.Scalar.Fields.Newton.Activation.HighApproxAlgebra
import QG.Scalar.Fields.Newton.Activation.HighExteriorRead

/-! Transfer from the smooth exterior to the physical strong exterior. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private high_approx_sum_price from QG.Scalar.Fields.Newton.Activation.HighApproxAlgebra

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {M : UpperMesh}

/-- The physical mass gate on the left of the strong guard at the trial taper. -/
def highStrongExterior (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) :
    Op completedHilbert :=
  let D : Op completedHilbert := movingOrderedWaitMassGate (base c) i (c.mass*a/16)
    (cut := fun _ => 0) measurable_const (movingOrderedWaitTaylorMassProfile c a)
    movingOrderedWaitHardCapProfile
  let G := movingOrderedWait_strongGuard completedSectors d F a start i
    (trialOrderedExteriorTaper d.windows i) (trialOrderedExteriorTaper_measurable d.windows i)
  D * G

/-- The smooth reading and the physical strong exterior have the same
expansion on the high broad columns at all cofinal choices of dates. -/
theorem high_strong_exterior (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a)
    (start : ℝ) {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp} {i : ℕ → ℕ}
    {t : ℕ → Amp → ℝ} {B Q : ℕ → ℝ →
      Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (hL : Tendsto L atTop atTop)
    (hFloor : ∀ᶠ n in atTop, ∀ s ∈ I, L n^(99/100:ℝ)/4 ≤ L n*xNorm 0 (y n s)^2)
    (hInterval : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c d.windows (L ∘ φ) (fun n => y (φ n) (s n)))
    (h : HighExpansion c I L y (fun n => highExteriorRead d F a (i n)) t B Q) :
    HighExpansion c I L y (fun n => highStrongExterior d F a start (i n)) t B Q := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass*a/16 := by positivity
  have hCut : Measurable (fun _ : Space3 => (0 : ℝ)) := measurable_const
  refine ⟨?_, h.scalar, h.continuous, h.line, h.regular, h.quadratic, h.form, h.first, h.second, ?_⟩
  · intro ξ hξ
    filter_upwards [((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop (2/a)] with n hn
    rw [abs_of_nonneg (norm_nonneg _), zero_add]
    let ζ := trialOrderedExteriorTaper d.windows (i n)
    have hζ := trialOrderedExteriorTaper_measurable d.windows (i n)
    let D : Op completedHilbert := movingOrderedWaitMassGate (base c) (i n) (c.mass*a/16)
      hCut (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
    let G := movingOrderedWait_strongGuard completedSectors d F a start (i n) ζ hζ
    have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec (base c) (i n) ha hσ le_rfl hCut).2.1
    have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm completedSectors d F a start (i n) ζ hζ
    exact (norm_mul_le D G).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hG).trans (hD.trans hn))
  · intro k hk
    obtain ⟨P, hP, hOrder, hApprox⟩ := h.expansion k hk
    refine ⟨P, hP, hOrder, ?_⟩
    intro φ hφ s hs hy R D v hv ξ hξ
    have hTop := hL.comp hφ
    have hHalf := half_pos hξ
    have hGraph := high_activation_graph d F ha start hTop hy (hInterval φ hφ s hs) hv k
    filter_upwards [hApprox φ hφ s hs hy R D v hv (ξ/2) hHalf, hGraph,
      hφ.eventually hFloor, hs, hv.1, hTop.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop hHalf).comp hTop).eventually_ge_atTop 2]
      with n hnApprox hnGraph hnFloor hsn hR hl hTwo
    let l := L (φ n)
    let V : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
    let u := V (v n).val
    let g := (l⁻¹ * Real.sqrt (R n))^k
    have hDiff : ‖highStrongExterior d F a start (i (φ n)) u -
        highExteriorRead d F a (i (φ n)) u‖ ≤ (l^k)⁻¹ * D n := by
      rw [(high_exterior_read_product d F ha (i (φ n))).1]
      exact (hnGraph (hnFloor (s n) hsn) (i (φ n))
        (trialOrderedExteriorTaper_measurable d.windows (i (φ n))) hσ le_rfl hCut).1
    have hl₀ : 0 < l := hl
    have hg₀ : 0 ≤ l⁻¹ * Real.sqrt (R n) := by positivity
    have hg : 0 ≤ g := pow_nonneg hg₀ _
    have hD := (norm_nonneg _).trans hR.2.2
    have hSqrt : 1 ≤ Real.sqrt (R n) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR.1
    have hPower : (l^k)⁻¹ ≤ g := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hl₀.le)
        (le_mul_of_one_le_right (inv_nonneg.mpr hl₀.le) hSqrt) k
    have hPay : (l^k)⁻¹ * D n ≤ l^(ξ/2)*g*D n :=
      mul_le_mul_of_nonneg_right
        (hPower.trans (le_mul_of_one_le_left hg ((by norm_num : (1 : ℝ) ≤ 2).trans hTwo))) hD
    have hSum := norm_sub_le_norm_sub_add_norm_sub
      (highStrongExterior d F a start (i (φ n)) u) (highExteriorRead d F a (i (φ n)) u)
      (V (P (φ n) (s n) (v n)).val)
    exact hSum.trans ((add_le_add (hDiff.trans hPay) hnApprox).trans
      (high_approx_sum_price hl hTwo hg hD))

end QG.Scalar.Fields
