import QG.Scalar.Fields.Transfers.MovingEvolutionDerivative
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! Initial differentiation of a strong limit of unitary columns. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private movingCut_secant_bound movingCut_width
  from QG.Scalar.Fields.Transfers.MovingEvolutionDerivative

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A convergent generator on the incident column and a bounded generator
on the proposed derivative suffice to differentiate the limiting orbit. -/
theorem broad_cut_derivative {H : Hilbert} {A : ℕ → ℝ → Op H}
    {U : ℕ → ℝ → Unitary H H} {u : ℝ → H.E} {r : ℝ} {v w : H.E}
    (hD : ∀ n s x, HasDerivAt (fun t => U n t x) (A n s (U n s x)) s)
    (h0 : ∀ n x, U n r x = x)
    (hU : ∀ t, Tendsto (fun n => U n t v) atTop (𝓝 (u t)))
    {g : ℝ → H.E} (hg : ContinuousAt g r) (hgr : g r = w)
    (hG : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s, ‖A n s v - g s‖ ≤ ε)
    (hw : ∃ B ≥ (0 : ℝ), ∀ n s, ‖A n s w‖ ≤ B) :
    HasDerivAt u w r := by
  let p (s : ℝ) := v + (s-r) • w
  have hP (s : ℝ) : HasDerivAt p w s := by
    simpa only [p, id_eq, one_smul] using (((hasDerivAt_id s).sub_const r).smul_const w).const_add v
  have hInv (n : ℕ) (s : ℝ) :
      HasDerivAt (fun t => (U n t).symm (p t)) ((U n s).symm (w - A n s (p s))) s := by
    apply inverse_unitary_column_deriv (fun x => (hD n s x).continuousAt) _ (hP s)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hD n s ((U n s).symm (p s))
  have hInit (n : ℕ) : (U n r).symm (p r) = v := by
    apply (U n r).injective
    rw [LinearIsometryEquiv.apply_symm_apply, h0]
    simp [p]
  have hu₀ : u r = v := tendsto_nhds_unique (hU r)
    (tendsto_const_nhds.congr fun n => (h0 n v).symm)
  obtain ⟨B, _, hB⟩ := hw
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hThird : 0 < ε/3 := div_pos hε (by norm_num)
  have hCoeff : ContinuousAt (fun s : ℝ => ‖g s - w‖ + B * |s-r|) r :=
    (hg.sub continuousAt_const).norm.add (by fun_prop)
  have hSmall : ∀ᶠ s in 𝓝 r, ‖g s - w‖ + B * |s-r| < ε/3 :=
    hCoeff.tendsto (Iio_mem_nhds (by simpa [hgr] using hThird))
  obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp hSmall
  have hSec (t : ℝ) (ht : |t-r| < δ) : ‖u t - p t‖ ≤ (2*ε/3) * |t-r| := by
    apply le_of_tendsto ((hU t).sub_const (p t)).norm
    filter_upwards [hG (ε/3) hThird] with n hGn
    have hBound (s : ℝ) (hs : s ∈ uIcc r t) :
        ‖(U n s).symm (w - A n s (p s))‖ ≤ 2*ε/3 := by
      have hsSmall := hNear (by
        simpa only [Real.dist_eq] using (movingCut_width hs).trans_lt ht)
      have hMap : A n s (p s) = A n s v + (s-r) • A n s w := by
        dsimp only [p]
        rw [map_add, map_real_smul (A n s) (A n s).continuous]
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev, hMap]
      rw [show A n s v + (s-r) • A n s w - w =
        (A n s v - g s) + (g s - w) + (s-r) • A n s w by abel]
      calc
        _ ≤ ‖A n s v - g s‖ + ‖g s - w‖ + |s-r| * ‖A n s w‖ := by
          have hTriangle :=
            (norm_add_le ((A n s v - g s) + (g s - w)) ((s-r) • A n s w)).trans
              (add_le_add (norm_add_le (A n s v - g s) (g s - w)) le_rfl)
          simpa only [norm_smul, Real.norm_eq_abs] using hTriangle
        _ ≤ 2*ε/3 := by
          linarith [hGn s, mul_le_mul_of_nonneg_left (hB n s) (abs_nonneg (s-r))]
    have h := movingCut_secant_bound (r := r) (t := t) (fun s _ => hInv n s) hBound
    rw [hInit] at h
    calc
      ‖U n t v - p t‖ = ‖(U n t).symm (U n t v - p t)‖ :=
        ((U n t).symm.norm_map _).symm
      _ = ‖(U n t).symm (p t) - v‖ := by
        rw [map_sub, LinearIsometryEquiv.symm_apply_apply, norm_sub_rev]
      _ ≤ _ := h
  have hNhds : ∀ᶠ d : ℝ in 𝓝[≠] (0 : ℝ), |d| < δ :=
    (show ∀ᶠ d : ℝ in 𝓝[≠] (0 : ℝ), d ∈ Metric.ball 0 δ from
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)).mono fun d hd => by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hd
  filter_upwards [hNhds, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with d hd hd₀
  have hd' : d ≠ 0 := hd₀
  have hTime : r + d - r = d := by ring
  have hApprox : ‖u (r+d) - v - d • w‖ ≤ (2*ε/3) * |d| := by
    have h := hSec (r+d) (by rwa [hTime])
    dsimp only [p] at h
    rwa [hTime, sub_add_eq_sub_sub] at h
  rw [hu₀, dist_eq_norm]
  change ‖d⁻¹ • (u (r+d) - v) - w‖ < ε
  rw [show d⁻¹ • (u (r+d) - v) - w = d⁻¹ • (u (r+d) - v - d • w) by
    rw [smul_sub _ (u (r+d) - v), smul_smul, inv_mul_cancel₀ hd', one_smul]]
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hAbs : 0 < |d| := abs_pos.mpr hd'
  calc
    _ ≤ |d|⁻¹ * ((2*ε/3) * |d|) := mul_le_mul_of_nonneg_left hApprox (by positivity)
    _ = 2*ε/3 := by field_simp
    _ < ε := by linarith

end QG.Scalar.Dynamics.Radiation
