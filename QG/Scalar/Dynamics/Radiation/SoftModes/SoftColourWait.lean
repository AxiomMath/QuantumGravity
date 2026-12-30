import QG.Scalar.Dynamics.Radiation.SoftModes.SoftColourGraph
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

/-! Comparison of the literal clock with the inner two-colour clock. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem soft_clock_triangle (P Z Q R U : Unitary x.H x.H)
    (hU : ∀ v, U v = R (Q (Z (P v)))) (v : x.H.E) (t : ℝ) :
    let u := x.F.free t (Z v)
    let w := Z.symm u
    ‖U.symm (x.F.free t (U v)) - w‖ ≤
      (‖P v - v‖ + ‖Q (Z v) - Z v‖) +
        ‖x.F.free t (R (Z v)) - R u‖ + (‖P w - w‖ + ‖Q u - u‖) := by
  intro u w
  have hOne (y : x.H.E) : ‖U y - R (Z y)‖ ≤ ‖P y - y‖ + ‖Q (Z y) - Z y‖ := by
    rw [hU,← map_sub,R.norm_map]
    calc
      _ ≤ ‖Q (Z (P y)) - Q (Z y)‖ + ‖Q (Z y) - Z y‖ := by
        simpa only [dist_eq_norm] using dist_triangle (Q (Z (P y))) (Q (Z y)) (Z y)
      _ = _ := by rw [← map_sub,Q.norm_map,← map_sub,Z.norm_map]
  have hBack := hOne w
  have hW : Z w = u := Z.apply_symm_apply u
  rw [hW, norm_sub_rev (U w)] at hBack
  rw [← U.norm_map,map_sub,U.apply_symm_apply]
  calc
    _ ≤ ‖x.F.free t (U v) - R u‖ + ‖R u - U w‖ := by
      simpa only [dist_eq_norm] using dist_triangle (x.F.free t (U v)) (R u) (U w)
    _ ≤ _ := by
      refine add_le_add ?_ hBack
      calc
        _ ≤ ‖x.F.free t (U v) - x.F.free t (R (Z v))‖ +
            ‖x.F.free t (R (Z v)) - R u‖ := by
          simpa only [dist_eq_norm] using
            dist_triangle (x.F.free t (U v)) (x.F.free t (R (Z v))) (R u)
        _ ≤ _ := by rw [← map_sub,Scattering.free_norm]; exact add_le_add (hOne v) le_rfl

private theorem soft_clock_error {K C Y H a w : ℝ} (hC : 1 ≤ C)
    (hY : 0 ≤ Y) (hH : 0 ≤ H) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    (2*Y*(C*w) + 2*Y*(C*w)) + K*(1+a)*(H+Y)*(C*w) +
      (2*Y*(C*w) + 2*Y*(C*w)) ≤ (8+K)*C*(1+a)*(H+Y)*w := by
  have hC₀ := zero_le_one.trans hC
  have hT : Y ≤ (1+a)*(H+Y) := (le_add_of_nonneg_left hH).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ha))
  calc
    _ = 8*Y*(C*w)+K*(1+a)*(H+Y)*(C*w) := by ring
    _ ≤ 8*((1+a)*(H+Y))*(C*w)+K*(1+a)*(H+Y)*(C*w) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1700000 in
/-- The first and last comparisons use the same physical prefix and
outer map. The middle one moves the radial product through the exact
free orbit, with no generator estimate on a displaced residual. -/
theorem soft_clock_comparison (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (hRadial : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R S)
    (Z Q : Unitary x.H x.H) (hReg : f.regular = Z.trans Q)
    (hZ : GraphControl x.F.energy Z) (hInv : GraphControl x.F.energy Z.symm)
    {r : ℝ} (hr : 0 < r)
    (hP : ∀ v, QG.Scalar.Integration.SquareCap x r v → f.placement
      (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v)
    (hQ : ∀ {a : ℝ}, 1 ≤ a → ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → Q v = v)
    (j : ℕ) {loss : ℝ} (hloss : 0 < loss) (hloss' : loss < 1) :
    ∃ m : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ h : ℝ, 0 ≤ h → h ≤ L^(-(1/16 : ℝ)) → ∀ {v z : x.H.E},
        RareReturnLegCap x (L^(-(1/16 : ℝ))) v → RareReturnLegCap x h (Z v) →
        (∀ u, RareReturnLegCap x h u → RareReturnLegCap x (L^(-(1/16 : ℝ))) (Z.symm u)) →
        Graph (x.F.energy.power m) v z → ∀ t : ℝ,
        let U := x.J.trans x.energyMap
        ‖U.symm (x.F.free t (U v)) - Z.symm (x.F.free t (Z v))‖ ≤
          K * (1+|t|/c.hbar) * (h^(3-loss) + L^(-(j:ℝ))) * ‖z‖ := by
  let P := (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans f.placement
  obtain ⟨p,hp,K,hK,hRad⟩ := softRadial_free R S hF hRadial hLower hUpper j hloss hloss'
  let q : ℝ := max p (256*j)
  obtain ⟨m,C,hC,hGraphs⟩ := soft_colour_graphs Z hZ hInv (p := q) (hp.trans (le_max_left _ _))
  have hE := (freeOrbit x.F c.quantum).positive
  refine ⟨m,(8+K)*C,by positivity [zero_le_one.trans hC],?_⟩
  filter_upwards [hRad,soft_fixes_rapid S hF P Q hr hP hQ j,eventually_ge_atTop (1:ℝ)]
    with L hRad hFix hL
  intro h hh hhL v z hv hZv hBack hz t U
  let D := L^(-(1/16 : ℝ))
  have hU (u : x.H.E) : U u = f.radial (Q (Z (P u))) := by
    dsimp only [U]
    rw [hAssigned.1,hAssigned.2.1,Factors.finalMap,hReg]
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
    rfl
  obtain ⟨g₁,g₂,hFlight⟩ := hGraphs hz
  obtain ⟨g₃,g₄⟩ := hFlight t
  let Y := L^(-(j:ℝ))
  let price := 2*Y*(C*‖z‖)
  have hEnds {y : x.H.E} (hy : RareReturnLegCap x D y)
      (hg : x.F.energy.graphBound q y (C*‖z‖)) : ‖P y-y‖ ≤ price ∧ ‖Q y-y‖ ≤ price := by
    obtain ⟨u,hu,huN⟩ := hg
    obtain ⟨d,hd,hdN⟩ := powerMono hE (le_max_right _ _) hu
    have hN : 2*Y*‖d‖ ≤ price := mul_le_mul_of_nonneg_left (hdN.trans huN)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hL) _))
    obtain ⟨h₁,h₂⟩ := hFix hy hd
    exact ⟨h₁.trans hN,h₂.trans hN⟩
  have hMon {y : x.H.E} (hy : RareReturnLegCap x h y) : RareReturnLegCap x D y := by
    intro n
    exact (hy n).mono fun _ hk ⟨i,hi⟩ => hk ⟨i,hhL.trans_lt hi⟩
  have h₁ := (hEnds hv g₁).1
  have h₂ := (hEnds (hMon hZv) g₂).2
  have hf := hZv.free S hF t
  have h₃ := (hEnds (hMon hf) g₃).2
  have h₄ := (hEnds (hBack _ hf) g₄).1
  obtain ⟨a,ha,haN⟩ := g₂
  obtain ⟨b,hb,hbN⟩ := powerMono hE (le_max_left _ _) ha
  have hM := hRad h hh hhL hZv hb t
  have hY : 0 ≤ Y := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hH := Real.rpow_nonneg hh (3-loss)
  have hT := div_nonneg (abs_nonneg t) c.quantum.le
  refine (soft_clock_triangle P Z Q f.radial U hU v t).trans ?_
  refine le_trans (add_le_add (add_le_add (add_le_add h₁ h₂) ?_) (add_le_add h₄ h₃))
    (soft_clock_error hC hY hH hT (norm_nonneg _))
  exact hM.trans (mul_le_mul_of_nonneg_left (hbN.trans haN)
    (mul_nonneg (by positivity) (add_nonneg hH hY)))

end QG.Scalar.Dynamics.Radiation
