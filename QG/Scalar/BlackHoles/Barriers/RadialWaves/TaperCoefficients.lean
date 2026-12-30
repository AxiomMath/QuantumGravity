import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenWave
import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenLimitTaper
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Uniqueness
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise

/-! Uniqueness identifies the prescribed coefficients of an arbitrary
aperture with the real Volterra exit. This supplies frequency regularity
even though the taper structure only requires the radial equation. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Barriers

private theorem frozenExit_unique {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hc : Continuous V) (hi : Integrable V) {f : Wave} {A B : ℂ}
    (hf : ContDiff ℝ 2 f)
    (he : ∀ x, -iteratedDeriv 2 f x + V x * f x = (k : ℂ)^2 * f x)
    (hin : asymptote f k atBot 1 0) (hout : asymptote f k atTop A B) :
    frozenExit V k = (A,B) := by
  obtain ⟨g, hg, he', hin', hout', _⟩ := frozenWave_exists hk hc hi
  have hn (x : ℝ) : f x ≠ 0 := by
    have h := current_eq hf he hin x
    intro hz
    rw [hz, map_zero, zero_mul, Complex.zero_im] at h
    exact hk.ne h
  have df := hf.differentiable (by decide)
  have dg := hg.differentiable (by decide)
  have eq : f = g := by
    funext x
    exact (incoming_data (V := V) (x := x)
      (fun t _ => ⟨df t, hasDerivAt_jost_deriv hf he t⟩)
      (fun t _ => ⟨dg t, hasDerivAt_jost_deriv hg he' t⟩)
      (fun t _ => hn t) hin hin').1
  rw [← eq] at hout'
  have pair (c d : ℂ) :
      (frozenExit V k).1 * d - (frozenExit V k).2 * c = A * d - B * c := by
    have ht : asymptote (planeField k c d) k atTop c d := by
      simp only [asymptote, planeField, add_sub_cancel_left, sub_self, deriv_const']
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    have ht' : ∀ᶠ x in atTop, DifferentiableAt ℝ (planeField k c d) x :=
      .of_forall fun x => (planeField_deriv k x c d).differentiableAt
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hk.ne')) (tendsto_nhds_unique
        (waveBracket_limit (.of_forall df) ht' hout' ht)
        (waveBracket_limit (.of_forall df) ht' hout ht))
  exact Prod.ext (by simpa using pair 0 1) (by simpa using pair 1 0)

theorem taper_exit (d : Taper) {i : Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    frozenExit (taperedV d.ζ i) k = (d.A i k, d.B i k) := by
  obtain ⟨hs, he, hin, hout, _⟩ := d.jost i hi k hk
  refine frozenExit_unique hk (taperedV_continuous d i (d.valid i hi))
    (taperedV_integrable d i (d.valid i hi)) hs ?_ hin hout
  intro x
  simpa only [taperedV, untaperedV, tortoise_radius, Complex.ofReal_mul] using
    he (radius x) (radius_gt x)

theorem full_exit (F : Barrier) (i : Multiplet) (hs : validMode i.1 i.2) {k : ℝ} (hk : 0 < k) :
    frozenExit (untaperedV i) k = (F.A i.1 i.2 k, F.B i.1 i.2 k) := by
  obtain ⟨f, hA, hB⟩ := F.solutions i.1 i.2 hs k hk
  rw [hA, hB]
  refine frozenExit_unique hk (continuous_radialV _ _ hs) (integrable_radialV _ _ hs)
    f.equation.1 ?_ f.inWave f.outWave
  intro x
  simpa only [tortoise_radius] using f.equation.2 (radius x) (radius_gt x)

theorem taper_A_lower (d : Taper) {i : Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    1 ≤ ‖d.A i k‖ := by
  have h := (d.jost i hi k hk).2.2.2.2
  nlinarith only [h, norm_nonneg (d.A i k), sq_nonneg ‖d.B i k‖]

theorem taper_exit_continuous (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    ContinuousOn (fun k => (d.A i k, d.B i k)) (Ioi 0) :=
  (frozenExit_continuousOn (taperedV_continuous d i (d.valid i hi))
    (taperedV_integrable d i (d.valid i hi))).congr fun _ hk => (taper_exit d hi hk).symm

theorem taper_capped_continuous (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    ContinuousOn (capped d i) (Ioi 0) := by
  have hA : ContinuousOn (d.A i) (Ioi 0) := (taper_exit_continuous d hi).fst
  have ht : ContinuousOn thermal (Ioi 0) := by
    unfold thermal
    refine (by fun_prop : ContinuousOn (fun z : ℝ => Real.exp (8*Real.pi*z) - 1) (Ioi 0)).inv₀ ?_
    intro k hk
    exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (by positivity) (mem_Ioi.mp hk))))
  have hn : ∀ k ∈ Ioi 0, d.A i k ≠ 0 := fun k hk =>
    norm_pos_iff.mp (zero_lt_one.trans_le (taper_A_lower d hi hk))
  exact ((hA.inv₀ hn).norm.pow 2).mul ht

theorem taper_capped_bounds (d : Taper) {i : Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    0 ≤ capped d i k ∧ capped d i k ≤ thermal k := by
  rw [capped, norm_inv]
  have ht := (thermal_pos hk).le
  refine ⟨mul_nonneg (sq_nonneg _) ht, mul_le_of_le_one_left ht ?_⟩
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (taper_A_lower d hi hk))

/-- At every strictly positive frequency the two complex coefficients,
including their phases, converge to the full scattering pair. -/
theorem taper_exit_limit (F : Barrier) {d : ℕ → Taper}
    (hd : Tendsto (fun n => (d n).D) atTop atTop)
    (i : Multiplet) (hs : validMode i.1 i.2) (hi : ∀ᶠ n in atTop, i ∈ (d n).list)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => ((d n).A i k, (d n).B i k)) atTop (𝓝 (F.A i.1 i.2 k, F.B i.1 i.2 k)) := by
  rw [← full_exit F i hs hk]
  exact (frozenExit_untaper hd i hs hk).congr' (hi.mono fun n hn => taper_exit (d n) hn hk)

end QG.Scalar.Barriers
