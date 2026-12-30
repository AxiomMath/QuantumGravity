import QG.Scalar.Scattering.Delay.DelaySectorFourier
import QG.Scalar.Scattering.Delay.DelayPairProduct
import QG.Scalar.Scattering.Delay.DelayPairPosition
import QG.Boson.GraphCore
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

/-! Relative position localization on the exact free Fock sectors. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology FourierTransform

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

open private toShell sectors lpMultiplier from QG.Canonical.RadialDelay

private theorem delayCoherentPairs {c : Constants} (x : Realized c)
    (ϑ : Cutoff) (g : Bump) (D : ℝ) (hD : D ≠ 0) {n : ℕ}
    (s : Spins n) (p : Fin n × Fin n) (hp : p.1 ≠ p.2)
    {f : Amp} (hf : Amplitude f) (hm : ∀ a, Measurable (fun k => f k a))
    {R : ℝ} (hs : ∀ k, k ∉ Metric.closedBall (0 : Space3) R → f k = 0) :
    Tendsto (fun t : ℝ => ∫ z, ‖(delayPairWeight c g D p z : ℂ) *
      delayPositionCoordinate x s (x.F.free t (x.F.expVec f)) z‖ ^ 2)
      (cocompact ℝ) (𝓝 0) := by
  let scale := 2 * Real.pi / (c.length * D)
  have hscale : scale ≠ 0 := by
    have hlength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
    exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (mul_ne_zero hlength.ne' hD)
  let r : ℂ := (Real.sqrt n.factorial : ℂ)⁻¹
  let ψ (t : ℝ) (i : Fin n) := delayLegPosition (fun k => f k (s i)) t
  let J := {a : Fin n // ¬ (a = p.1 ∨ a = p.2)}
  let F (t : ℝ) (z : Space3 × Space3) :=
    ‖(g.g (scale • (z.1 - z.2)) : ℂ) * (ψ t p.1 z.1 * ψ t p.2 z.2)‖ ^ 2
  let H (t : ℝ) (i : Fin n) (k : Space3) := ‖ψ t i k‖ ^ 2
  let C := ∏ a : J, ∫ k : Space3, ‖f k (s a)‖ ^ 2
  have hL1 (a : Component) : Integrable (fun k => f k a) :=
    delayCompact_integrable (hf.1 a) (fun k hk => congrFun (hs k hk) a)
  have hpair : Tendsto (fun t : ℝ => ∫ z, F t z ∂(volume : Measure Space3).prod volume)
      (cocompact ℝ) (𝓝 0) :=
    delayLegPair_bump_tendsto ϑ g hscale (hm (s p.1)) (hm (s p.2))
      (hf.1 (s p.1)) (hf.1 (s p.2))
      (fun k hk => congrFun (hs k hk) _) (fun k hk => congrFun (hs k hk) _)
  have hlim := (hpair.const_mul (‖r‖ ^ 2)).mul_const C
  rw [mul_zero, zero_mul] at hlim
  refine hlim.congr fun t => ?_
  have hvalue (z : Shell n) :
      ‖(g.g (scale • (z p.1 - z p.2)) : ℂ) * (r * ∏ i, ψ t i (z i))‖ ^ 2 =
        ‖r‖ ^ 2 * (F t (z p.1, z p.2) * ∏ a : J, H t a (z a)) := by
    rw [prod_separate_two_coordinates hp (fun i => ψ t i (z i))]
    simp only [F, H, norm_mul, norm_prod, mul_pow, Finset.prod_pow]
    ring
  calc
    _ = ‖r‖ ^ 2 * ((∫ z : Space3 × Space3, F t z ∂(volume : Measure Space3).prod volume) *
        ∏ a : J, ∫ k, H t a k) := by
      rw [mul_assoc]
      change ‖r‖ ^ 2 * ((∫ z, F t z ∂(volume : Measure Space3).prod volume) * C) = _
      congr 1
      congr 1
      apply Finset.prod_congr rfl
      intro a _
      exact (delayLegPosition_normSq (hL1 (s a)) (hf.1 (s a)) t).2.symm
    _ = ‖r‖ ^ 2 * ∫ z : Shell n, F t (z p.1, z p.2) * ∏ a : J, H t a (z a) := by
      rw [integral_two_coordinates_mul_rest hp]
    _ = ∫ z : Position n, ‖(delayPairWeight c g D p z : ℂ) *
          (r * ∏ i, ψ t i (toShell z i))‖ ^ 2 := by
      rw [← delayToShell_integral, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => (hvalue (toShell z)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [delayCoherentPosition_ae x s hf hL1 t] with z hz
      rw [hz]
      rfl

private theorem delayStrongZero_of_dense {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : ℝ → E →L[ℂ] Y} {K : ℝ} (hK : 0 ≤ K) (hA : ∀ t v, ‖A t v‖ ≤ K * ‖v‖)
    {S : Set E} (hS : Dense S)
    (h : ∀ v ∈ S, Tendsto (fun t => A t v) (cocompact ℝ) (𝓝 0)) (v : E) :
    Tendsto (fun t => A t v) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * (K + 1)) := by positivity
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp (hS v) _ hδ
  rw [dist_eq_norm] at hd
  have hclose : K * ‖v - w‖ < ε / 2 := by
    have hl : ‖v - w‖ * (2 * (K + 1)) < ε := (lt_div_iff₀ (by positivity)).mp hd
    nlinarith [norm_nonneg (v - w)]
  have hwlim := tendsto_zero_iff_norm_tendsto_zero.mp (h w hw)
  filter_upwards [hwlim.eventually (gt_mem_nhds (half_pos hε))] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hnorm : ‖A t v‖ ≤ ‖A t (v - w)‖ + ‖A t w‖ := by
    simpa only [← map_add, sub_add_cancel] using norm_add_le (A t (v - w)) (A t w)
  linarith [hnorm, hA t (v - w)]

/-- For each ordered slot pair, the fixed relative position multiplier tends
strongly to zero on every free sector wave, at both signed time ends. -/
theorem delaySectorPair_free_tendsto {c : Constants} (x : Realized c)
    (g : Bump) (D : ℝ) (hD : D ≠ 0) {n : ℕ}
    (s : Spins n) (p : Fin n × Fin n) (hp : p.1 ≠ p.2) (v : x.H.E) :
    Tendsto (fun t : ℝ => ∫ z, ‖(delayPairWeight c g D p z : ℂ) *
      delayPositionCoordinate x s (x.F.free t v) z‖ ^ 2)
      (cocompact ℝ) (𝓝 0) := by
  let ϑ := radialCutoff c.mass (Real.sqrt_pos.2 (div_pos c.quantum c.gravity))
  let b (z : Position n) : ℂ := delayPairWeight c g D p z
  have hcont : Continuous b :=
    Complex.continuous_ofReal.comp (continuous_delayPairWeight c g D p)
  have hb (z : Position n) : ‖b z‖ ≤ 1 := by
    have hz := g.bounds ((2 * Real.pi / (c.length * D)) • (positionLeg z p.1 - positionLeg z p.2))
    change ‖(delayPairWeight c g D p z : ℂ)‖ ≤ 1
    exact (Complex.norm_real _).trans_le ((Real.norm_of_nonneg hz.1).trans_le hz.2)
  let hBorel : IsBoundedBorel b := ⟨hcont.measurable, 1, hb⟩
  let T := (lpMultiplier (μ := (volume : Measure (Position n))) b hBorel hb).comp
    (delayPositionCoordinate x s)
  let A (t : ℝ) := T.comp (x.F.free t)
  have hnorm (w : x.H.E) (t : ℝ) : ‖A t w‖ ^ 2 = ∫ z,
      ‖(delayPairWeight c g D p z : ℂ) * delayPositionCoordinate x s (x.F.free t w) z‖ ^ 2 :=
    lpMultiplier_normSq hBorel hb _
  let S := sectors x
  let E := S.annularSpan c.hbar
  have hcore (w : x.H.E) (hw : w ∈ E) :
      Tendsto (fun t => A t w) (cocompact ℝ) (𝓝 0) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
        obtain ⟨z, hz, rfl⟩ := hw
        obtain ⟨_, R, hR⟩ := hz
        let f := amplitude c.hbar z
        have hf : Amplitude f := Boson.amplitude_valid c.quantum z
        have he : S.expVec f = x.F.expVec f :=
          S.ext (fun m => (S.exponential hf m).trans (x.F.exponential f hf m).symm)
        have hm (a : Component) : Measurable (fun k => f k a) := by
          simp only [f, amplitude, Boson.Labels.fourierSlice_component]
          fun_prop
        have hs : ∀ k, k ∉ Metric.closedBall (0 : Space3) R → f k = 0 := by
          intro k hk
          apply hR
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hk
        change Tendsto (fun t => A t (S.expVec f)) (cocompact ℝ) (𝓝 0)
        rw [he]
        have hl := (delayCoherentPairs x ϑ g D hD s p hp hf hm hs).congr
          (fun t => (hnorm _ t).symm)
        have hr := hl.sqrt
        rw [Real.sqrt_zero] at hr
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (hr.congr (fun t => Real.sqrt_sq (norm_nonneg _)))
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add u w _ _ hu hw =>
        simpa only [map_add, add_zero] using hu.add hw
    | smul a w _ hw =>
        simpa only [map_smul, smul_zero] using (tendsto_const_nhds (x := a)).smul hw
  have hfull := delayStrongZero_of_dense (A := A) (K := ‖T‖) (norm_nonneg _)
    (fun t w => by
      change ‖T (x.F.free t w)‖ ≤ ‖T‖ * ‖w‖
      simpa only [free_norm] using T.le_opNorm (x.F.free t w))
    (S.annular_dense c.quantum) hcore v
  have hsq := (tendsto_zero_iff_norm_tendsto_zero.mp hfull).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
  exact hsq.congr (hnorm v)

theorem delayB_free_tendsto {c : Constants} (x : Realized c)
    (g : Bump) (n : ℕ) (D : ℝ) (hD : D ≠ 0) (v : x.H.E) :
    Tendsto (fun t : ℝ => B x g n D (x.F.free t v)) (cocompact ℝ) (𝓝 0) :=
  delayB_free_tendsto_of_sector_pairs x g n D v
    (fun s p hp => delaySectorPair_free_tendsto x g D hD s p (ne_of_lt hp) v)

theorem delayLna_free_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (v : x.H.E) :
    Tendsto (fun t : ℝ => Lna x A n a (x.F.free t v)) (cocompact ℝ) (𝓝 0) :=
  delayLna_free_tendsto_of_B x A n a (delayB_free_tendsto x A.g n (A.D n)
    (ne_of_gt ((pow_pos (by norm_num) _).trans_le (A.D_bounds n)))) v

theorem delayLI_free_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (j : ℕ) (v : x.H.E) :
    Tendsto (fun t : ℝ => LI x A j (x.F.free t v)) (cocompact ℝ) (𝓝 0) :=
  delayLI_free_tendsto_of_B x A j
    (fun n => delayB_free_tendsto x A.g n (A.D n) (ne_of_gt ((pow_pos (by norm_num) _).trans_le (A.D_bounds n)))) v


end QG.Scalar.Scattering
