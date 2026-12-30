import QG.Scalar.Fields.Newton.Evolution.HighInactiveGraph
import QG.Scalar.Fields.Newton.Evolution.HighLiveShell

/-! The live row sum on the original column is rapidly small on the high angular miss. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open RadialRegistration (base before)
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private share_xNorm_zero_le_one from QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The graph comparison for the inactive part of a radial product.
It is uniform in the choice of dates and the precision. -/
def HighInactiveRows {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) : Prop :=
    ∀ {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
    R₀.upper.fit.flat = S.fit.flat →
    ∀ {L d₀ R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp} {B : ℕ → Finset ℕ},
    Tendsto L atTop atTop → BroadLabels c L y → BroadIntervals c R₀.d.windows L y →
    (∀ᶠ n in atTop,
      let d := L n * xNorm 0 (y n)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n)) →
    (∀ᶠ n in atTop, L n * xNorm 0 (y n)^2 - ‖L n • flux (y n)‖ ≤ (L n)^(95/100:ℝ)) →
    BroadInputs (base c) L R D v → ∀ k : ℕ,
    ∀ᶠ n in atTop,
      let l := L n
      let f := toAmp c (y n)
      let u : (before c σ).H.E := pulseLabFrame (base c) completedSectors l (l • f) (v n)
      let rows : completedHilbert.E :=
        ∑ i ∈ B n, (trial.stages.rows S.design i : Op completedHilbert) u
      ∃ (w : completedHilbert.E) (z : (before c σ).H.E), Graph (base c).F.energy.operator u w ∧
        Graph (before c σ).F.energy.operator (F.radial u) z ∧
        ‖z - F.radial (w + rows)‖ ≤ (l^k)⁻¹*D n

/-- The active projection kills the band approximant. The live
rows on the uncut displaced column are small to every inverse power. -/
theorem high_inactive_live_graph {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hW : R₀.d.windows = S.design.windows)
    (hOrder : QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial univ 1 1) :
    HighInactiveRows S R₀ := by
  intro bits ℓ C₀ trial hFlat L d₀ R D v y B hL hy hI hLive hGap hv k
  rw [hW] at hI
  let ζ := 24 * (c.mass / 4800) / c.mass
  have hζ : ζ ≤ 1 := (EinsteinStages.small c).trans (by norm_num)
  have hScale : 0 < c.mass*S.blocks.a := trial.bounds.scale_pos
  filter_upwards [high_inactive_graph S trial R₀ hFlat hW hOrder hL hy hI hv (k+1),
    high_inactive_cut S trial hL hy hI hv (k+2), hLive, hGap,
    hL.eventually_ge_atTop 3, hy.smooth, hy.small.eventually_le_const one_pos, hv.1]
    with n hGraph hCut hLiveN hGapN hLarge hSmooth hSmall hInput
  intro l f u rows
  let d := l * xNorm 0 (y n)^2
  let u₀ : completedHilbert.E := u
  let row (i : ℕ) : Op completedHilbert := trial.stages.rows S.design i
  let ε := (l^(k+1))⁻¹ * D n
  have hl : 0 < l := (by norm_num : (0:ℝ) < 3).trans_le hLarge
  have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hStep (j : ℕ) : l * ((l^(j+1))⁻¹ * D n) = (l^j)⁻¹ * D n := by
    rw [pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  obtain ⟨hd, hd₀, hCollar, hList⟩ := hLiveN
  obtain ⟨w, e, hw, hRadial, he⟩ := hGraph hd hGapN
  obtain ⟨t, htNear, _, htActive, _, _⟩ := hCut hd hGapN
  have hdMax : d ≤ l := by
    have hNorm := (share_xNorm_zero_le_one (hSmooth.1 0) (hSmooth.1 1)).trans hSmall
    have hSquare := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2).trans_eq (one_pow _)
    exact mul_le_of_le_one_right hl.le hSquare
  have hRow (i : ℕ) (hi : i ∈ B n) : ‖row i‖ ≤ l := by
    have hRadius : c.mass*S.blocks.a*scale i ≤ 2*d := ((hList.move hd₀ hCollar).1 i hi).2
    have hRadius₀ : 0 ≤ c.mass*S.blocks.a*scale i :=
      mul_nonneg hScale.le (by unfold scale; positivity)
    have hPrice : ‖row i‖ ≤ ζ * (c.mass*S.blocks.a) * scale i / 6 :=
      trial.bounds.price i
    rw [mul_assoc] at hPrice
    have hCheap : ζ * (c.mass*S.blocks.a*scale i) ≤ 1 * (c.mass*S.blocks.a*scale i) :=
      mul_le_mul_of_nonneg_right hζ hRadius₀
    linarith only [hPrice, hCheap, hRadius, hdMax, hl.le]
  have hZero (i : ℕ) : row i t = 0 := by
    have h := DFunLike.congr_fun (trial.stages.support S.design i).1 t
    change row i (S.fit.region.active t) = row i t at h
    calc
      row i t = row i (S.fit.region.active t) := h.symm
      _ = row i (0 : completedHilbert.E) := congrArg (row i) htActive
      _ = 0 := (row i).map_zero
  have hRowCut (i : ℕ) (hi : i ∈ B n) : ‖row i u₀‖ ≤ ε := calc
    _ = ‖row i (u₀-t)‖ := by rw [map_sub, hZero i, sub_zero]
    _ ≤ ‖row i‖ * ‖u₀-t‖ := (row i).le_opNorm (u₀-t)
    _ ≤ l * ((l^(k+2))⁻¹ * D n) := mul_le_mul (hRow i hi) htNear (norm_nonneg _) hl.le
    _ = ε := hStep (k+1)
  have hRows : ‖rows‖ ≤ 2*ε := calc
    _ ≤ ∑ i ∈ B n, ‖row i u₀‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ B n, ε := Finset.sum_le_sum hRowCut
    _ ≤ 2*ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hList.card hScale) hε
  refine ⟨w, F.radial w + e, hw, hRadial, ?_⟩
  let rows₀ : (before c σ).H.E := rows
  change ‖F.radial w + e - F.radial (w + rows₀)‖ ≤ (l^k)⁻¹ * D n
  rw [F.radial.map_add, add_sub_add_left_eq_sub]
  calc
    _ ≤ ‖e‖ + ‖F.radial rows₀‖ := norm_sub_le _ _
    _ = ‖e‖ + ‖rows₀‖ := by rw [F.radial.norm_map]
    _ ≤ ε + 2*ε := add_le_add he hRows
    _ = 3*ε := by ring
    _ ≤ l*ε := mul_le_mul_of_nonneg_right hLarge hε
    _ = _ := hStep k

end QG.Scalar.Fields
