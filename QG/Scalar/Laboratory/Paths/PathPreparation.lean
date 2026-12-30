import QG.Scalar.Laboratory.Paths.PathOrthogonality

/-! Preparation error on the original reached path-reset marginal. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.PathPreparation
open QG.ScalarModel QG.ScalarModel.Paths QG.Boson QG.Recognition QG.Witness
open PathOrthogonality (translation residual)

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c}

private theorem unitary_error_hasSum {H : Hilbert} (ρ : State H) (U : Unitary H H) :
    HasSum (fun n => ‖U (ρ.vec n) - ρ.vec n‖ ^ 2)
      (2 - 2 * (ρ.read (unitaryOp U)).re) := by
  have h := (ρ.trace_one.mul_left (2 : ℝ)).sub
    ((Complex.hasSum_re (readSum ρ (unitaryOp U))).mul_left (2 : ℝ))
  rw [mul_one] at h
  refine h.congr_fun fun n => ?_
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map]
  change ‖ρ.vec n‖ ^ 2 - 2 * (⟪ρ.vec n, U (ρ.vec n)⟫_ℂ).re + ‖ρ.vec n‖ ^ 2 =
    2 * ‖ρ.vec n‖ ^ 2 - 2 * (⟪ρ.vec n, U (ρ.vec n)⟫_ℂ).re
  ring

/-- The scalar readout of the squared preparation error. -/
def preparationSquare (w : Field x) (R : Paths.Reset l r c) (L : ℝ) (p : Test) : ℝ :=
  2 - 2 * (resetValue R 0 (translation R (momentumPulse p)) *
    ev x.o (unitaryOp (w.W (dilate L (amplitude c.hbar (residual R (momentumPulse p))))))).re

/-- The squared preparation error uses the fresh packet autocorrelations and
the physical vacuum reading of the commuting remainder. -/
theorem preparation_error_squared (s : Canonical.Paths.Stored w R L) {ρ : State x.H}
    (hρ : Reduced s.J.left.pull s.blank ρ) (hL : 0 < L) (h : Path → Test) (i : Path) :
    (∑' n, ‖load w l r L h i (ρ.vec n) - load w l r L 0 i (ρ.vec n)‖ ^ 2) =
      preparationSquare w R L (h i) := by
  let U := w.W (dilate L (amplitude c.hbar (momentumPulse (h i))))
  have hpoint (n : ℕ) :
      ‖load w l r L h i (ρ.vec n) - load w l r L 0 i (ρ.vec n)‖ =
        ‖U (ρ.vec n) - ρ.vec n‖ := by
    have hload := DFunLike.congr_fun (PathOrthogonality.load_eq_noiseless_mul
      (l := l) (r := r) w hL h i) (ρ.vec n)
    change load w l r L h i (ρ.vec n) = load w l r L 0 i (U (ρ.vec n)) at hload
    rw [hload, ← map_sub, LinearIsometryEquiv.norm_map]
  have hread := hρ (unitaryOp U)
  rw [PathOrthogonality.read_scaled_momentum s hL (z := momentumPulse (h i)) rfl] at hread
  simp_rw [hpoint]
  exact (unitary_error_hasSum ρ U).tsum_eq.trans (by rw [preparationSquare, ← hread])

private theorem packet_overlap_tendsto (R : Paths.Reset l r c) (k : Paths.Slot)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, ((R.packet k y * R.packet k (y - b n) : ℝ) : ℂ))
      atTop (𝓝 1) := by
  let p := R.packet k
  have hp : Continuous p := ((R.fresh k).1 0).continuous
  have hcompact : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun y hy =>
      Set.Ioo_subset_Icc_self ((R.fresh k).2.1 (subset_tsupport p hy))
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuous hp
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := volume) (F := fun n y => ((p y * p (y - b n) : ℝ) : ℂ))
    (f := fun y => ((p y * p y : ℝ) : ℂ)) (fun y => M * ‖p y‖)
    (fun n => Continuous.aestronglyMeasurable
      (Complex.continuous_ofReal.comp (hp.mul (hp.comp (continuous_id.sub continuous_const)))))
    ((hp.integrable_of_hasCompactSupport hcompact).norm.const_mul M)
    (fun n => ae_of_all _ fun y => by
      rw [Complex.norm_real, norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    (ae_of_all _ fun y => by
      have hshift : Tendsto (fun n => y - b n) atTop (𝓝 y) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hb (a := y)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((hp.tendsto y).comp hshift)))
  have hmass : (∫ y, ((p y * p y : ℝ) : ℂ)) = 1 := by
    rw [integral_complex_ofReal]
    simp only [← pow_two, p, (R.fresh k).2.2.2, Complex.ofReal_one]
  rw [hmass] at hlim
  exact hlim

private theorem resetValue_tendsto (R : Paths.Reset l r c) {b : ℕ → Paths.Slot → ℝ}
    (hb : ∀ k, Tendsto (fun n => b n k) atTop (𝓝 0)) :
    Tendsto (fun n => resetValue R 0 (b n)) atTop (𝓝 1) := by
  simpa only [resetValue, Pi.zero_apply, zero_mul, cis, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, ← Complex.ofReal_mul, Finset.prod_const_one] using
    tendsto_finsetProd Finset.univ fun k _ => packet_overlap_tendsto R k (hb k)

private theorem vacuum_read_tendsto (w : Field x) {L : ℕ → ℝ} {z : ℕ → Label}
    (hL : ∀ᶠ n in atTop, 0 < L n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => ev x.o (unitaryOp (w.W (dilate (L n) (amplitude c.hbar (z n))))))
      atTop (𝓝 1) := by
  let f n := dilate (L n) (amplitude c.hbar (z n))
  have hnorm : Tendsto (fun n => normAmp (amplitude c.hbar (z n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, amplitude_zero_label, normAmp_zero] using
      ((amplitude_continuous c.quantum).tendsto 0).comp hz
  have hd : L2Limit atTop f 0 := by
    refine ⟨zero_amplitude, hL.mono fun n hn => dilate_valid hn (amplitude_valid c.quantum _), ?_⟩
    apply hnorm.congr'
    filter_upwards [hL] with n hn
    simp only [f, sub_zero, normAmp, dilate_pair hn]
  have hzero : w.W 0 x.o = x.o := by
    rw [← amplitude_zero_label c.hbar, w.extend]
    exact x.C.zeroLabel x.o
  have hstrong := w.strong f 0 hd x.o
  rw [hzero] at hstrong
  have he := tendsto_const_nhds.inner (𝕜 := ℂ) hstrong (x := x.o)
  change Tendsto (fun n => ev x.o (unitaryOp (w.W (f n)))) atTop (𝓝 ⟪x.o, x.o⟫_ℂ) at he
  rwa [show ⟪x.o, x.o⟫_ℂ = 1 from x.D.S.normalized] at he

private theorem preparationSquare_tendsto (w : Field x) (R : Paths.Reset l r c)
    {L : ℕ → ℝ} {p : ℕ → Test} (hL : ∀ᶠ n in atTop, 0 < L n)
    (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n => preparationSquare w R (L n) (p n)) atTop (𝓝 0) := by
  have ht (k : Paths.Slot) :
      Tendsto (fun n => translation R (momentumPulse (p n)) k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show momentumPulse 0 = (0 : Label) from rfl,
      PathOrthogonality.translation_zero] using
      ((PathOrthogonality.continuous_translation R k).tendsto 0).comp hp
  have hz : Tendsto (fun n => residual R (momentumPulse (p n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show momentumPulse 0 = (0 : Label) from rfl,
      PathOrthogonality.residual_zero] using
      ((PathOrthogonality.continuous_residual R).tendsto 0).comp hp
  have hprod := (resetValue_tendsto R ht).mul (vacuum_read_tendsto w hL hz)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hprod
  simpa only [preparationSquare, Function.comp_def, mul_one, Complex.one_re, sub_self] using
    (tendsto_const_nhds.sub (hre.const_mul (2 : ℝ)) (a := 2))

/-- The neighbourhood controlling preparation can be chosen uniformly for
every positive scale. -/
theorem preparationSquare_small (w : Field x) (R : Paths.Reset l r c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Test in 𝓝 0, ∀ L > (0 : ℝ), preparationSquare w R L p ≤ ε ^ 2 := by
  by_contra h
  have hf : ∃ᶠ p : Test in 𝓝 0, ∃ L > (0 : ℝ), ε ^ 2 < preparationSquare w R L p := by
    simpa only [Filter.Frequently, not_exists, not_and, not_lt] using h
  obtain ⟨p, hp, hbad⟩ := exists_seq_forall_of_frequently hf
  choose L hL hlarge using hbad
  have hlim := preparationSquare_tendsto w R (.of_forall hL) hp
  have hsmall := (tendsto_order.mp hlim).2 (ε ^ 2) (pow_pos hε _)
  have hempty : ∀ᶠ n in atTop, False :=
    hsmall.mono fun n hn => (not_lt_of_ge (hlarge n).le) hn
  obtain ⟨_, hfalse⟩ := hempty.exists
  exact hfalse

/-- One eventual tail bounds all four branches, uniformly in the supplied
stored reset and every density decomposition of its original field marginal. -/
theorem eventually_preparation_error (w : Field x) (R : Paths.Reset l r c)
    {L : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ} (he : Paths.ErrorClass L h b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s : Canonical.Paths.Stored w R (L n)) (ρ : State x.H),
      Reduced s.J.left.pull s.blank ρ → ∀ i : Path,
        (∑' j, ‖load w l r (L n) (h n) i (ρ.vec j) -
          load w l r (L n) 0 i (ρ.vec j)‖ ^ 2) ≤ ε ^ 2 := by
  have hL : ∀ᶠ n in atTop, 0 < L n := he.1.eventually_gt_atTop 0
  have hsmall : ∀ᶠ n in atTop, ∀ i : Path,
      ∀ d > (0 : ℝ), preparationSquare w R d (h n i) ≤ ε ^ 2 := by
    apply eventually_all.mpr
    intro i
    exact (he.2.2.2 i).eventually (preparationSquare_small w R hε)
  filter_upwards [hL, hsmall] with n hn hs s ρ hρ i
  rw [preparation_error_squared s hρ hn]
  exact hs i (L n) hn

end QG.Scalar.Laboratory.PathPreparation
