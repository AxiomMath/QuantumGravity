import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPlacement

/-! The placed-unitary defect on columns at the moving incident scale. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

/-- Apply a family of one-order defect bounds to an incident column.
The input graph order may vary with the output order. -/
theorem scale_placed_defect_of_graph {H : Hilbert} {E : Spectrum H}
    {s : ResponseScale} {U : Unitary H H} {D : ℕ → Unitary H H}
    (hGraph : ∀ j : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ {u : H.E} {B : ℝ},
      ‖u‖ ≤ B → E.graphBound k u (B * (s.R n)^k) →
        E.graphBound j ((D n).symm (U (D n u)) - u) ((s.L n)^(-(2:ℝ)) * B))
    {p : ℕ → ℝ} {v : ℕ → H.E} (hv : ScaleColumn E s p v) :
    ScaleColumn E s ((s.L * s.L)⁻¹ * p) (fun n => (D n).symm (U (D n (v n))) - v n) := by
  choose k hBound using hGraph
  refine ⟨hv.1.mono (fun n hp => mul_nonneg (inv_nonneg.mpr (mul_self_nonneg (s.L n))) hp), ?_⟩
  intro m ε hε
  let orders := Finset.range (m+1)
  let kMax := orders.sup k
  obtain ⟨C, _, hInput⟩ := hv.2 kMax ε hε
  have hReady := (eventually_all_finset orders).mpr (fun j _ => hBound j)
  refine ⟨max 1 C, zero_le_one.trans (le_max_left _ _), ?_⟩
  filter_upwards [hReady, s.band, s.large.eventually_ge_atTop (1 : ℝ), hv.1,
    hv.norm hε, hInput] with n hReady hBand hLn hp hNorm hInput j hj
  let B := max 1 C * (s.L n)^ε * p n
  have hL₀ := zero_le_one.trans hLn
  have hR₀ := zero_le_one.trans hBand.1
  have hLε : 0 ≤ (s.L n)^ε := Real.rpow_nonneg hL₀ _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hLε) hp
  have hj' : j ∈ orders := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hNorm' : ‖v n‖ ≤ B := hNorm.trans (by
    change _ ≤ max 1 C * (s.L n)^ε * p n
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hLε (le_max_left _ _)) hp)
  have hTop : E.graphBound (k j) (v n) (B * (s.R n)^(k j)) := by
    apply bound_enlarge (hInput (k j) (Finset.le_sup hj'))
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hLε) hp)
      (pow_nonneg hR₀ _)
  apply bound_enlarge (hReady j hj' hNorm' hTop)
  change (s.L n)^(-(2 : ℝ)) * B ≤
    (s.R n)^j * (max 1 C * (s.L n)^ε * ((s.L n * s.L n)⁻¹ * p n))
  rw [Real.rpow_neg hL₀, Real.rpow_two, pow_two]
  calc
    _ ≤ (s.R n)^j * ((s.L n * s.L n)⁻¹ * B) :=
      le_mul_of_one_le_left (mul_nonneg (inv_nonneg.mpr (mul_self_nonneg _)) hB) (one_le_pow₀ hBand.1)
    _ = _ := by unfold B; ring

/-- Fixing a physical square cap gives an inverse-square price for the
comoving placement defect at every fixed graph order. -/
theorem scale_placed_defect {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → U v = v)
    {s : ResponseScale} {y : ℕ → Amp} {M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hy : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ (∀ i, xNorm i (y n) ≤ M i) ∧
      Amplitude (toAmp c (y n))) (hSmall : Tendsto (fun n => xNorm 1 (y n)) atTop (𝓝 0))
    {p : ℕ → ℝ} {v : ℕ → x.H.E} (hv : ScaleColumn x.F.energy s p v) :
    let D := fun n => (S.displacement (s.L n • toAmp c (y n))).trans (S.scaling (s.L n))
    ScaleColumn x.F.energy s ((s.L * s.L)⁻¹ * p) (fun n => (D n).symm (U (D n (v n))) - v n) := by
  intro D
  obtain ⟨δ, hδ, hPlacement⟩ := movingPlacement_reached_graph S hF U hU hr hFix
  have hCentre : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ δ := hSmall.eventually (eventually_le_nhds hδ)
  refine scale_placed_defect_of_graph (D := D) (U := U) ?_ hv
  intro j
  obtain ⟨k,_,hBound⟩ := hPlacement M hM j 2
  refine ⟨k,?_⟩
  filter_upwards [s.large.eventually hBound,hy,hCentre,s.band,s.large.eventually_ge_atTop 1]
    with n hn hY hC hR hL u B hu hTop
  have hRange := hR.2.trans (Real.rpow_le_rpow_of_exponent_le hL
    (show (2/3:ℝ) ≤ 9/10 by norm_num))
  exact (hn hY.1 hY.2.1 hY.2.2 hC hR.1 hRange hu hTop).1

end QG.Scalar.Fields
