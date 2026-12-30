import QG.Scalar.BlackHoles.Records.Histories.Route

/-! Uniform timing bounds for the driven route. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}

/-- The guide's spatial scale resolves the energy-level spacing at large radius. -/
theorem eventually_guideWidth_gap (d : Mesh) :
    ∀ᶠ R : ℝ in atTop, 1 < guideWidth d R * gap d R := by
  have hδ := d.positive.2.1
  have hζ : 0 < d.ζ / 2 := half_pos d.positive.2.2.1.1
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hζ).eventually_gt_atTop d.δ⁻¹] with R hR hlarge
  have heq : guideWidth d R * gap d R = d.δ * R ^ (d.ζ/2) := by
    rw [guideWidth, gap, Real.rpow_add hR, Real.rpow_one]
    field_simp
  rw [heq]
  simpa only [mul_inv_cancel₀ hδ.ne'] using mul_lt_mul_of_pos_left hlarge hδ

private theorem aperture_flow_upper (a : Aperture d R) (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    a.G s (4 * Lw d R) ≤ 5.4 * Lw d R := by
  let g := fun q => a.G q (4 * Lw d R)
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hg0 : g 0 = 4 * Lw d R := (a.flow _).1
  have hmono : MonotoneOn g (Ici 0) := aperture_flow_monotone_nonneg a hR
  have hdiff : Differentiable ℝ g := fun q => ((a.flow _).2 q).differentiableAt
  change g s ≤ 5.4 * Lw d R
  by_contra h
  have hgs : 5.4 * Lw d R < g s := lt_of_not_ge h
  let y := (5.4 * Lw d R + g s) / 2
  have hy : 5.4 * Lw d R < y := by dsimp [y]; linarith
  have hys : y < g s := by dsimp [y]; linarith
  obtain ⟨r, hr, hgr⟩ :=
    intermediate_value_Icc hs hdiff.continuous.continuousOn
      (show y ∈ Icc (g 0) (g s) from ⟨by rw [hg0]; linarith, hys.le⟩)
  have hanti : AntitoneOn g (Icc r s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r s) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro q hq
    have hrq : r ≤ q := (interior_subset hq : q ∈ Icc r s).1
    have hgq : 5.4 * Lw d R < g q :=
      (hy.trans_eq hgr.symm).trans_le (hmono hr.1 (hr.1.trans hrq) hrq)
    have hratio : 5.4 < g q / Lw d R := (lt_div_iff₀ hL).mpr hgq
    have hcut : a.cut (g q / Lw d R) = 0 := by
      by_contra hn
      exact hratio.not_ge (a.plateau.2.2.2 (subset_closure hn)).2
    rw [((a.flow _).2 q).deriv]
    change 2 * a.cut (g q / Lw d R) * Real.log (g q / Lw d R) ≤ 0
    rw [hcut, mul_zero, zero_mul]
  exact hys.not_ge (hgr ▸ hanti (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2)

/-- The aperture's cutoff bounds the receive delay uniformly over all
routes whose delayed energy is nonnegative, independently of the optics. -/
theorem route_receive_bound {t : Schedule F d R s₀} (L : Route t) (hR : 0 < R)
    (hm : ∀ q, 0 ≤ L.m q) (u : t.Port) :
    portTime t u ≤ L.recv u ∧ |L.recv u - t.date u| ≤ 9 * Lw d R := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hmin : 4 * Lw d R ≤ L.slit.G (L.m (L.recv u)) (4 * Lw d R) := by
    have h := aperture_flow_monotone_nonneg L.slit hR (self_mem_Ici (a := (0 : ℝ)))
      (mem_Ici.mpr (hm (L.recv u))) (hm (L.recv u))
    simpa only [(L.slit.flow _).1] using h
  have hmax := aperture_flow_upper L.slit hR (hm (L.recv u))
  have hdel := L.delivered.2 u
  have hport : portTime t u ≤ L.recv u := by linarith
  have hdate : 0 ≤ L.recv u - t.date u := by
    unfold portTime at hport
    linarith
  refine ⟨hport, ?_⟩
  rw [abs_of_nonneg hdate]
  unfold portTime at hdel
  linarith

private theorem eventually_route_scale (d : Mesh) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ 9 * Lw d R ≤ ε*R^3 := by
  have hζ : 0 < 2 - d.ζ := by linarith [d.positive.2.2.1.2]
  have ht := (tendsto_rpow_neg_atTop hζ).const_mul (9 : ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hε)] with R hR h
  refine ⟨hR, (div_le_iff₀ (pow_pos hR 3)).mp ?_⟩
  rw [Lw, mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hR,
    show 1 + d.ζ - (3 : ℕ) = -(2-d.ζ) by norm_num; ring]
  exact h.le

/-- The receive delay is (o(R^3)), uniformly over all schedules,
apertures and routes with nonnegative delayed energy. -/
theorem eventually_route_receive (d : Mesh) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧
      ∀ {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀} (L : Route t),
        (∀ q, 0 ≤ L.m q) → ∀ u : t.Port,
          portTime t u ≤ L.recv u ∧ |L.recv u - t.date u| ≤ ε*R^3 := by
  filter_upwards [eventually_route_scale d hε] with R h
  refine ⟨h.1, ?_⟩
  intro F s₀ t L hm u
  exact (route_receive_bound L h.1 hm u).imp_right (fun h' => h'.trans h.2)

/-- The delayed-energy law supplies nonnegativity for every constructed route. -/
theorem eventually_drivenRoute_receive (d : Mesh) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀) (U : Refinement)
        (hR : 0 < R) {a : Aperture d R} (optics : Optics a),
        let L := drivenRoute t U hR optics
        ∀ u : t.Port, portTime t u ≤ L.recv u ∧ |L.recv u - t.date u| ≤ ε*R^3 := by
  filter_upwards [eventually_route_receive d hε] with R h
  refine ⟨h.1, ?_⟩
  intro F s₀ t U hR a optics
  exact h.2 (drivenRoute t U hR optics) (fun q => ((delayedEnergy_law t U hR).2.2 q).1)

end QG.Scalar.Records
