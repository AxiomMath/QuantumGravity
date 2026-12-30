import QG.Scalar.Integration.ClockLines.RegisteredLineBandRadius
import QG.Scalar.Integration.ClockLines.RegisteredLineCoreRows
import QG.Scalar.Integration.ClockLines.RegisteredLineUniformPrice

/-! Choose the regular compression after the clock schedule. The
ambient floor precedes all seeds and the requested guard base. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Canonical.BH (bandProject)

set_option autoImplicit false

/-- Retain the uniform price estimate while choosing the physical
windows and closing the form. Both plateaus and all three seed
sandwiches refer to this compression, at every later band. -/
theorem eventually_lineCompression :
    ∀ᶠ n : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ},
    n ≤ s.floor → 0 < J → ∀ (S : Sectors x.H), x.F = S.fock c.hbar →
    ∀ (baseMin : ℝ) (energy counts : Plateau) (K D Z : ℕ → Op x.H),
    (∀ j, IsSelfAdjoint (K j)) → (∀ j, IsSelfAdjoint (D j)) → (∀ j, IsSelfAdjoint (Z j)) →
    subpower atTop r (fun j => ‖D j‖) 0 →
    ∃ d : Canonical.BH.Compression x J s, baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧
      d.guard.w = selectorWeight ∧ GuardInput S d.guard d.P d.G ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧
      regularFormPriceBounds d.P d.C ∧
      (∀ j,
        let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window x.F.number j ((r j) ^ 2)
        (d.windows.fit j).operator = everywhere (T * K j * T) ∧
          d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U) ∧
      ∀ j ≥ s.floor,
        let P := bandProject d j
        let Q := QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100))
        Commute Q P → ∀ u, Q (P u) = P u := by
  obtain ⟨C₀, hC₀, upper⟩ := exists_uniformRoundedPrice
  obtain ⟨m, cut⟩ := eventually_atTop.mp
    (eventually_bandProject_cut_fixed (mul_pos hC₀ (by norm_num : (0 : ℝ) < 2)))
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn₀
  intro c x s J late hJ S hF baseMin energy counts K D Z hK hD hZ hsmall
  obtain ⟨κ, hκ, fit⟩ := fittedColumn_integral_le_selector
  obtain ⟨D₀, _, corr⟩ := correctionMajorant_power_le_regularWide (fun j => ‖D j‖) hsmall
    (δ := κ / 4) (by positivity)
  have decay : Tendsto (fun b : ℝ => 2 * b ^ (-1 / 128 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 128)).const_mul (2 : ℝ)
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (decay.eventually (eventually_lt_nhds (by positivity : 0 < κ / 4)))
  let b := max (max baseMin (2 * r s.floor)) (max D₀ a)
  have hb : 2 * r s.floor ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨g, P, G, hI, hbase, steps, hw⟩ := guardInput_exists S hF (hn₀.trans_le late) hb hJ
  obtain ⟨W, _, he, hc, _, hξ, seed⟩ :=
    regularWindows g hw S hF energy counts K D Z hK hD hZ hsmall
  have gap : 2 * g.base ^ (-1 / 128 : ℝ) ≤ κ / 4 := by
    rw [hbase]
    exact (ha b ((le_max_right _ _).trans (le_max_right _ _))).le
  have hd : D₀ ≤ g.base := hbase.symm ▸ (le_max_left _ _).trans (le_max_right _ _)
  have small (v : x.H.E) (hv : ∀ᵐ e ∂x.F.energy.law v, g.base ≤ e / c.mass) :=
    corr W hξ (fun j => regularWindows_correction_norm_le W D j (seed j).2.1)
      v (hv.mono fun _ he => hd.trans he)
  obtain ⟨C, hC, price⟩ :=
    regularCompressedFormWithPrice S hF hI hw W hκ gap (fit g hw W) small
  let d : Canonical.BH.Compression x J s := ⟨C, P, g, hI.first, G, hI.localizer, W, hC⟩
  have hmin : baseMin ≤ g.base := hbase.symm ▸ (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨d, hmin, steps, hw, hI, he, hc, price,
    fun j => ⟨(seed j).1, (seed j).2.1, (seed j).2.2.1⟩, ?_⟩
  intro j hj
  apply cut j ((hn.trans late).trans hj) d hw
  intro v hv
  have rows := lineCore_rows d S hF hI hκ gap (fit g hw W) small v hv
  refine (upper d S hF hI hw v).trans ?_
  rw [mul_assoc C₀, ENNReal.ofReal_mul hC₀.le]
  exact mul_le_mul_of_nonneg_left rows (by positivity)

end QG.Scalar.Integration.RegisteredClockBlocks
