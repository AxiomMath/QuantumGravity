import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-! Finite radial annular probe selection and cutoff hits on placed data. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

/-- A smooth radial scalar component that is nonzero at one nonzero
frequency admits a separating smooth radial annular scalar probe. -/
theorem exists_radial_annular_probe_of_nonzero {z : Amp} (hz : Amplitude z)
    (hr : radialScalar z)
    (hs : ∀ k : Space3, k ≠ 0 → ∀ m : ℕ, ContDiffAt ℝ m (fun l => z l sc) k)
    {k₀ : Space3} (hk₀ : k₀ ≠ 0) (hval : z k₀ sc ≠ 0) :
    ∃ q : Amp, Annular q ∧ scalar q = q ∧ radialScalar q ∧
      pairAmp q (scalar z) ≠ 0 := by
  let r := ‖k₀‖
  have hrp : 0 < r := norm_pos_iff.mpr hk₀
  let a := r / 2
  let b := 2 * r
  have hap : 0 < a := half_pos hrp
  have hab : a < b := by dsimp [a, b]; linarith
  have har : a ^ 2 < r ^ 2 := by
    apply pow_lt_pow_left₀ _ hap.le (by decide)
    exact half_lt_self hrp
  have hrb : r ^ 2 < b ^ 2 := by
    apply pow_lt_pow_left₀ _ hrp.le (by decide)
    dsimp [b]
    linarith
  let W (k : Space3) :=
    Real.smoothTransition ((‖k‖ ^ 2 - a ^ 2) / (r ^ 2 - a ^ 2)) *
      Real.smoothTransition ((b ^ 2 - ‖k‖ ^ 2) / (b ^ 2 - r ^ 2))
  have hW (m : ℕ) : ContDiff ℝ m W :=
    (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
  have hWnonneg (k : Space3) : 0 ≤ W k :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hWlo (k : Space3) (hk : ‖k‖ ≤ a) : W k = 0 := by
    have h := pow_le_pow_left₀ (norm_nonneg k) hk (2 : ℕ)
    exact (show Real.smoothTransition _ * Real.smoothTransition _ = 0 by
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (sub_nonneg.mpr har.le)), zero_mul])
  have hWhi (k : Space3) (hk : b ≤ ‖k‖) : W k = 0 := by
    have h := pow_le_pow_left₀ (hap.le.trans hab.le) hk (2 : ℕ)
    exact (show Real.smoothTransition _ * Real.smoothTransition _ = 0 by
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (sub_nonneg.mpr hrb.le)), mul_zero])
  have hWone : W k₀ = 1 := by
    change Real.smoothTransition ((r ^ 2 - a ^ 2) / (r ^ 2 - a ^ 2)) *
      Real.smoothTransition ((b ^ 2 - r ^ 2) / (b ^ 2 - r ^ 2)) = 1
    rw [div_self (sub_pos.mpr har).ne', div_self (sub_pos.mpr hrb).ne',
      Real.smoothTransition.one, one_mul]
  let u (k : Space3) := (W k : ℂ) * z k sc
  have hu (m : ℕ) : ContDiff ℝ m u := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(0 : Space3)‖ < a by simpa)] with k hk
      simp [u, hWlo k hk.le]
    · exact ((Complex.ofRealCLM.contDiff.comp (hW m)).contDiffAt).mul (hs k hk m)
  have hU : HasCompactSupport u := by
    refine (isCompact_closedBall (0 : Space3) b).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    intro k hk
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hk (by simp [u, hWhi k h.le])
  let q (k : Space3) : Fibre := Sum.elim (fun _ => 0) (fun _ => u k)
  have hq : Amplitude q := by
    constructor
    · rintro (c | ⟨⟩)
      · exact MemLp.zero
      · exact (hu 0).continuous.memLp_of_hasCompactSupport hU
    · exact .of_forall fun k => by simp [Screen, q, tt]
  refine ⟨q, ⟨hq, ?_, a, b, hap, hab, ?_⟩, ?_, ?_, ?_⟩
  · rintro (c | ⟨⟩) m
    · exact contDiff_const
    · exact hu m
  · intro k hk
    have hzero : W k = 0 := by
      rcases not_and_or.mp hk with h | h
      · exact hWlo k (le_of_lt (not_le.mp h))
      · exact hWhi k (le_of_lt (not_le.mp h))
    funext c
    cases c <;> simp [q, u, hzero]
  · funext k c
    cases c <;> rfl
  · intro k l h
    change u k = u l
    simp only [u, W, h, hr k l h]
  · let g (k : Space3) := W k * ‖z k sc‖ ^ 2
    have hpair k : (∑ i : Component, conj (q k i) * scalar z k i).re = g k := by
      rw [Fintype.sum_sum_type]
      simp only [q, u, g, scalar, sc, Sum.elim_inl, Sum.elim_inr, map_zero, zero_mul,
        Finset.sum_const_zero, Fintype.sum_unique, zero_add, map_mul, Complex.conj_ofReal]
      rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.sq_norm]
    have hi := (amplitude_integrable hq (amplitude_scalar_part hz)).re
    have hgI : Integrable g volume := hi.congr (.of_forall hpair)
    have hgC : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro k
      by_cases hk : k = 0
      · subst k
        apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖(0 : Space3)‖ < a by simpa)] with k hk
        simp [g, hWlo k hk.le]
      · exact ((hW 0).continuous.continuousAt).mul ((hs k hk 0).continuousAt.norm.pow 2)
    have hgpos : 0 < ∫ k, g k :=
      integral_pos_of_integrable_nonneg_nonzero (x := k₀) hgC hgI
        (fun k => mul_nonneg (hWnonneg k) (sq_nonneg _)) (by
          simp [g, hWone, hval])
    intro h
    have hzero : (pairAmp q (scalar z)).re = 0 := by simp [h]
    rw [pairAmp, ← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hq
      (amplitude_scalar_part hz))] at hzero
    change (∫ k, (∑ i : Component, conj (q k i) * scalar z k i).re) = 0 at hzero
    rw [integral_congr_ae (.of_forall hpair)] at hzero
    exact hgpos.ne' hzero

/-- Pointwise separation by radial annular scalar tests on a compact
scalar L² family supplies a finite list with a strictly positive common
probe-power lower bound. The edge can be chosen with a factor-four margin. -/
theorem select_radial_annular_probes {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (f : ι → Amp) (hf : ∀ t, Amplitude (f t))
    (hc : Continuous (fun t => ampLp (scalar (f t))))
    (hsep : ∀ t, ∃ q : Amp, Annular q ∧ scalar q = q ∧ radialScalar q ∧
      pairAmp q (scalar (f t)) ≠ 0) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e > (0 : ℝ),
      (∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) ∧
      ∀ t, 4 * e ≤ probePower p (f t) := by
  classical
  by_cases hn : Nonempty ι
  · choose q hAnn hScalar hRad hPair using hsep
    have hCont (i : ι) : Continuous (fun t => ‖pairAmp (q i) (scalar (f t))‖ ^ 2) := by
      simp only [← ampLp_inner (hAnn i).1 (amplitude_scalar_part (hf _))]
      exact (continuous_const.inner (𝕜 := ℂ) hc).norm.pow 2
    let U (i : ι) := {t | 0 < ‖pairAmp (q i) (scalar (f t))‖ ^ 2}
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U
      (fun i => isOpen_lt continuous_const (hCont i)) (fun t _ => mem_iUnion.mpr
        ⟨t, pow_pos (norm_pos_iff.mpr (hPair t)) _⟩)
    let p (i : Fin F.card) := q (F.equivFin.symm i)
    have hpos (t : ι) : 0 < probePower p (f t) := by
      obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp (hF (mem_univ t))
      let l : Fin F.card := F.equivFin ⟨i, hi⟩
      have hl : p l = q i := by simp [p, l]
      rw [probePower]
      exact (show 0 < ‖pairAmp (p l) (scalar (f t))‖ ^ 2 by rwa [hl]).trans_le
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖pairAmp (p k) (scalar (f t))‖)
          (Finset.mem_univ l))
    have hPc : Continuous (fun t => probePower p (f t)) :=
      continuous_finsetSum _ fun i _ => hCont (F.equivFin.symm i)
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn
      (let ⟨t⟩ := hn; ⟨t, mem_univ t⟩) hPc.continuousOn
    refine ⟨F.card, p, probePower p (f t) / 4, by positivity [hpos t],
      fun i => ⟨hAnn _, hScalar _, hRad _⟩, fun u => ?_⟩
    calc
      _ = probePower p (f t) := by ring
      _ ≤ _ := ht (mem_univ u)
  · exact ⟨0, Fin.elim0, 1, zero_lt_one, (fun i => i.elim0), fun t => (hn ⟨t⟩).elim⟩

/-- A compact family of nonzero radial Fourier profiles, smooth
away from frequency zero, admits a common finite radial annular
probe list and a strictly positive stage edge. -/
theorem select_radial_annular_probes_of_smooth {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (f : ι → Amp) (hf : ∀ t, Amplitude (f t))
    (hc : Continuous (fun t => ampLp (scalar (f t))))
    (hr : ∀ t, radialScalar (f t))
    (hs : ∀ t, ∀ k : Space3, k ≠ 0 →
      ∀ m : ℕ, ContDiffAt ℝ m (fun l => f t l sc) k)
    (hval : ∀ t, ∃ k : Space3, k ≠ 0 ∧ f t k sc ≠ 0) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e > (0 : ℝ),
      (∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) ∧
      ∀ t, 4 * e ≤ probePower p (f t) := by
  apply select_radial_annular_probes f hf hc
  intro t
  obtain ⟨k, hk, hnonzero⟩ := hval t
  exact exists_radial_annular_probe_of_nonzero (hf t) (hr t) (hs t) hk hnonzero

/-- If a fixed native stage has the selected probe-power margin at a
reference, its cutoff is one at that reference's placed origin. -/
theorem stage_weight_one_at_placed_origin {s : Schedule} {j : ℕ} (S : Stage s j)
    {w : Amp} (hpower : 2 * S.edge ≤ probePower S.probe w) :
    weight S.probe S.cutoff w 0 = 1 := by
  have hzero : DS.translate (0 : Space3) w = w := by
    funext k i
    simp [DS.translate, cis]
  rw [weight, hzero]
  exact S.cutoffStep.2.2.2.2 _ hpower

/-- The cutoff hit of an origin-centred reference moves to the
opposite integration displacement when the reference is placed. -/
theorem stage_weight_one_at_placed_translate {s : Schedule} {j : ℕ} (S : Stage s j)
    {w : Amp} (hpower : 2 * S.edge ≤ probePower S.probe w) (a : Space3) :
    weight S.probe S.cutoff (DS.translate a w) (-a) = 1 := by
  rw [stage_weight_translate, neg_add_cancel]
  exact stage_weight_one_at_placed_origin S hpower

/-- A radial test list supplies the Stage centred-power field by
reflection invariance of physical-frequency Lebesgue measure. -/
theorem radial_probes_centredPower {n : ℕ} (p : Fin n → Amp)
    (hp : ∀ i, radialScalar (p i)) {z : Amp} (hz : radialScalar z) (y : Space3) :
    probePower p (DS.translate (-y) z) = probePower p (DS.translate y z) := by
  unfold probePower
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : pairAmp (p i) (scalar (DS.translate (-y) z)) =
      pairAmp (p i) (scalar (DS.translate y z)) := by
    let G (k : Space3) := ∑ c : Component, conj (p i k c) * scalar (DS.translate y z) k c
    have h : pairAmp (p i) (scalar (DS.translate (-y) z)) = ∫ k, G (-k) := by
      unfold pairAmp
      apply integral_congr_ae
      exact .of_forall fun k => by
        change (∑ c : Component, conj (p i k c) * scalar (DS.translate (-y) z) k c) =
          ∑ c : Component, conj (p i (-k) c) * scalar (DS.translate y z) (-k) c
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hprobe := hp i (-k) k (norm_neg k)
        have hdata := hz (-k) k (norm_neg k)
        simp [scalar, sc, DS.translate, inner_neg_left, inner_neg_right]
        change conj (p i k sc) * (cis ⟪k,y⟫_ℝ * z k sc) =
          conj (p i (-k) sc) * (cis ⟪k,y⟫_ℝ * z (-k) sc)
        rw [hprobe, hdata]
    exact h.trans (integral_neg_eq_self G volume)
  rw [he]

/-- A power margin strictly above the cutoff plateau at one reference
translation survives a scalar L² placement error. The same theorem
applies to a projected input using the scalar mesh error estimate. -/
theorem stage_weight_one_near_reference {s : Schedule} {j : ℕ} (S : Stage s j)
    {w : Amp} (hw : Amplitude w) (a : Space3)
    (hpower : 2 * S.edge < probePower S.probe (DS.translate a w)) :
    ∃ δ > (0 : ℝ), ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < δ →
      weight S.probe S.cutoff z a = 1 := by
  let B := lpNorm (fun k => w k sc) 2 volume
  let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
  let g (D : ℝ) := D * (2 * B + D) * C
  have hg : Continuous g := (continuous_id.mul (continuous_const.add continuous_id)).mul continuous_const
  have hsmall : ∀ᶠ D in 𝓝 0,
      g D < probePower S.probe (DS.translate a w) - 2 * S.edge :=
    hg.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa [g] using sub_pos.mpr hpower))
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  refine ⟨δ, hδ, fun z hz hdist => S.cutoffStep.2.2.2.2 _ ?_⟩
  have h := (stage_probePower_sub_bound S hz hw a).trans_lt
    (hδsmall _ (by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]))
  linarith [(abs_lt.mp h).1]

end QG.Scalar.Geometry
