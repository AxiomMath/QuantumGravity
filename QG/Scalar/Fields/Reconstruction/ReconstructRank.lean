import QG.ScalarModel.MetricRead
import QG.Boson.AmpSpace

/-! Finite orthogonal reconstruction in the weighted physical amplitude space. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson InnerProductSpace

private theorem bracket_pos (k : Space3) : 0 < bracket k := by
  unfold bracket
  positivity

private theorem bracket_contDiff (m : ℕ) : ContDiff ℝ m bracket :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ => by positivity

private theorem energyRoot_pos (c : Constants) {k : Space3} (hk : k ≠ 0) :
    0 < Real.sqrt (c.hbar * ‖k‖) :=
  Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.2 hk))

private theorem energyRoot_contDiffAt (c : Constants) (m : ℕ) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ m (fun k => Real.sqrt (c.hbar * ‖k‖)) k :=
  (contDiffAt_const.mul (contDiffAt_norm ℝ hk)).sqrt
    (mul_ne_zero c.quantum.ne' (norm_ne_zero_iff.2 hk))

private theorem annular_mul {f : Amp} (hf : Annular f) {w : Space3 → ℂ}
    (hw : ∀ (m : ℕ) (k : Space3), k ≠ 0 → ContDiffAt ℝ m w k) :
    Annular (fun k => w k • f k) := by
  obtain ⟨hf₀, hs, a, b, ha, hab, hbound⟩ := hf
  have hzero (k : Space3) (hk : ‖k‖ ∉ Set.Icc a b) : w k • f k = 0 := by
    rw [hbound k hk, smul_zero]
  have hsm (i : Component) (m : ℕ) : ContDiff ℝ m (fun k => (w k • f k) i) := by
    apply contDiff_iff_contDiffAt.2
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hlt : ∀ᶠ k : Space3 in 𝓝 0, ‖k‖ < a :=
        (continuous_norm.continuousAt.tendsto.eventually_lt_const (by simpa using ha))
      filter_upwards [hlt] with k hk
      exact congrFun (hzero k (fun h => hk.not_ge h.1)) i
    · exact (hw m k hk).mul (hs i m).contDiffAt
  refine ⟨⟨fun i => (hsm i 0).continuous.memLp_of_hasCompactSupport ?_,
    hf₀.2.mono fun k hk => screen_smul (w k) hk⟩, hsm, a, b, ha, hab, hzero⟩
  apply HasCompactSupport.intro (isCompact_closedBall 0 b)
  intro k hk
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hk
  exact congrFun (hzero k (fun h => hk.not_ge h.2)) i

private theorem annular_weight_away {f : Amp} (hf : Annular f) {w : Space3 → ℝ}
    (hw : ∀ (m : ℕ) (k : Space3), k ≠ 0 → ContDiffAt ℝ m w k) :
    Annular (weightedAmp f w) := by
  exact annular_mul (w := fun k => (w k : ℂ)) hf fun m k hk =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp k (hw m k hk)

private theorem annular_xWeight {f : Amp} (hf : Annular f) (m : ℕ) :
    Annular (xWeight m f) :=
  annular_weight_away hf fun q _ _ => ((bracket_contDiff q).pow m).contDiffAt

/-- Each coordinate is smooth and supported in the same annulus as its basis amplitude. -/
theorem coordinate_annular (c : Constants) {b : ℕ → Amp} (hb : XBasis b) (j : ℕ) :
    Annular (coordinate c b j) := by
  have he : Annular (toEnergy c (xWeight 4 (b j))) :=
    annular_weight_away (annular_xWeight (hb.1 j) 4) fun m _ hk =>
      energyRoot_contDiffAt c m hk
  exact annular_mul (w := fun _ => Complex.I / 2) he fun _ _ _ => contDiffAt_const

/-- The annular coordinate also satisfies every probe moment condition. -/
theorem coordinate_probe (c : Constants) {b : ℕ → Amp} (hb : XBasis b) (j : ℕ) :
    Probe c (coordinate c b j) := by
  have h := coordinate_annular c hb j
  refine ⟨h.1, fun m => (annular_weight_away h fun q k hk => ?_).1⟩
  exact ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_norm ℝ hk))).pow m).mul
    (contDiffAt_const.add ((energyRoot_contDiffAt c q hk).inv (energyRoot_pos c hk).ne'))

/-- The coordinate phase reads the real weighted inner product. -/
theorem ell_coordinate (c : Constants) (b : ℕ → Amp) (j : ℕ) (y : Amp) :
    ell c (coordinate c b j) y = (pairAmp (xWeight 2 y) (xWeight 2 (b j))).re := by
  have hcancel : toAmp c (coordinate c b j) =ᵐ[volume] (Complex.I / 2) • xWeight 4 (b j) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let a := Real.sqrt (c.hbar * ‖k‖)
    change a⁻¹ • ((Complex.I / 2) • (a • xWeight 4 (b j) k)) =
      (Complex.I / 2) • xWeight 4 (b j) k
    rw [smul_comm a⁻¹ (Complex.I / 2), inv_smul_smul₀ (energyRoot_pos c hk).ne']
  have hweight : pairAmp y (xWeight 4 (b j)) =
      pairAmp (xWeight 2 y) (xWeight 2 (b j)) := by
    apply integral_congr_ae
    refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
    simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
      map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  rw [ell, realFrame_pair_congr EventuallyEq.rfl hcancel, pair_smul_right, hweight]
  norm_num [Complex.mul_im, Complex.div_re, Complex.div_im]
  ring

private def weightLinear (m : ℕ) : Amp →ₗ[ℝ] Amp where
  toFun := xWeight m
  map_add' y z := by
    funext k
    exact smul_add (bracket k ^ m) (y k) (z k)
  map_smul' t y := by
    funext k
    exact smul_comm (bracket k ^ m) t (y k)

private theorem xWeight_two_sub (f g : Amp) :
    xWeight 2 (f - g) = xWeight 2 f - xWeight 2 g :=
  map_sub (weightLinear 2) f g

private theorem ampLp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    Amplitude (∑ i ∈ s, f i) ∧ ampLp (∑ i ∈ s, f i) = ∑ i ∈ s, ampLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using And.intro zero_amplitude ampLp_zero
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨amplitude_add (hf i) hs.1, (ampLp_add (hf i) hs.1).trans (congrArg _ hs.2)⟩

private theorem ampLp_real_smul (t : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (t • f) ∧ ampLp (t • f) = t • ampLp f := by
  have he : t • f = (t : ℂ) • f := by
    ext k i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he]
  exact ⟨amplitude_smul _ hf, ampLp_smul _ hf⟩

private def basisVector (b : ℕ → Amp) (j : ℕ) : RealFrameAmbient :=
  ampLp (xWeight 2 (b j))

private theorem basisVector_valid {b : ℕ → Amp} (hb : XBasis b) (j : ℕ) : X 2 (b j) :=
  (annular_xWeight (hb.1 j) 2).1

private theorem weighted_combination {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (a : Fin n → ℝ) :
    X 2 (combination b a) ∧
      ampLp (xWeight 2 (combination b a)) = ∑ j, a j • basisVector b j.val := by
  have hsum : xWeight 2 (combination b a) = ∑ j, a j • xWeight 2 (b j.val) := by
    change weightLinear 2 (∑ j, a j • b j.val) = _
    simp only [map_sum, map_smul]
    rfl
  unfold X
  rw [hsum]
  obtain ⟨hv, he⟩ := ampLp_finset_sum Finset.univ _ fun j : Fin n =>
    (ampLp_real_smul (a j) (basisVector_valid hb j.val)).1
  exact ⟨hv, he.trans (Finset.sum_congr rfl fun j _ =>
    (ampLp_real_smul (a j) (basisVector_valid hb j.val)).2)⟩

/-- Reconstruction from the first `n` coordinate readings. -/
def reconstructRank (c : Constants) (b : ℕ → Amp) (n : ℕ) (y : Amp) : Amp :=
  combination b (fun j : Fin n => ell c (coordinate c b j.val) y)

/-- Every finite reconstruction lies in the weighted amplitude space. -/
theorem reconstructRank_valid (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (n : ℕ) (y : Amp) : X 2 (reconstructRank c b n y) :=
  (weighted_combination hb _).1

theorem ambient_real_inner (u v : RealFrameAmbient) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def]
  change (∫ k, ⟪u k, v k⟫_ℝ) = RCLike.re (K := ℂ) (∫ k, ⟪u k, v k⟫_ℂ)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) u v)]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [PiLp.inner_apply]
  exact (map_sum Complex.reCLM (fun i => ⟪u k i, v k i⟫_ℂ) Finset.univ).symm

private theorem basisVector_orthonormal {b : ℕ → Amp} (hb : XBasis b) :
    Orthonormal ℝ (basisVector b) := by
  classical
  apply orthonormal_iff_ite.2
  intro i j
  rw [ambient_real_inner, basisVector, basisVector,
    ampLp_inner (basisVector_valid hb i) (basisVector_valid hb j)]
  exact hb.2.1 i j

theorem combination_xNorm_two_sq {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (u : Fin n → ℝ) :
    (xNorm 2 (combination b u)) ^ 2 = ∑ j, (u j) ^ 2 := by
  obtain ⟨hv, he⟩ := weighted_combination hb u
  rw [xNorm, ← ampLp_norm hv, he, ← real_inner_self_eq_norm_sq]
  have ho : Orthonormal ℝ (fun j : Fin n => basisVector b j.val) :=
    (basisVector_orthonormal hb).comp Fin.val Fin.val_injective
  rw [ho.inner_sum u u Finset.univ]
  simp only [RCLike.conj_to_real, pow_two]

private theorem coordinate_inner (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (j : ℕ) {y : Amp} (hy : X 2 y) :
    ell c (coordinate c b j) y = ⟪basisVector b j, ampLp (xWeight 2 y)⟫_ℝ := by
  rw [real_inner_comm (ampLp (xWeight 2 y)) (basisVector b j), ambient_real_inner,
    basisVector, ampLp_inner hy (basisVector_valid hb j), ell_coordinate]

private theorem reconstructRank_sum (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (n : ℕ) {y : Amp} (hy : X 2 y) :
    ampLp (xWeight 2 (reconstructRank c b n y)) =
      ∑ j : Fin n, ⟪basisVector b j.val, ampLp (xWeight 2 y)⟫_ℝ • basisVector b j.val := by
  rw [reconstructRank, (weighted_combination hb _).2]
  simp only [coordinate_inner c hb _ hy]

/-- The real span of the first `n` weighted basis amplitudes in `L²`. -/
def reconstructRankSpan (b : ℕ → Amp) (n : ℕ) : Submodule ℝ RealFrameAmbient :=
  Submodule.span ℝ (Set.range fun j : Fin n => basisVector b j.val)

instance reconstructRankSpan_hasOrthogonalProjection (b : ℕ → Amp) (n : ℕ) :
    (reconstructRankSpan b n).HasOrthogonalProjection := by
  let : FiniteDimensional ℝ (reconstructRankSpan b n) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let : CompleteSpace (reconstructRankSpan b n) := FiniteDimensional.complete ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Weighting the finite reconstruction gives the real orthogonal projection in `L²`. -/
theorem reconstructRank_projection (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (n : ℕ) {y : Amp} (hy : X 2 y) :
    ampLp (xWeight 2 (reconstructRank c b n y)) =
      (reconstructRankSpan b n).starProjection (ampLp (xWeight 2 y)) := by
  rw [reconstructRank_sum c hb n hy]
  let u := ampLp (xWeight 2 y)
  let v (j : Fin n) := basisVector b j.val
  let a (j : Fin n) := ⟪v j, u⟫_ℝ
  let p := ∑ j, a j • v j
  change p = (reconstructRankSpan b n).starProjection u
  have hv : Orthonormal ℝ v := (basisVector_orthonormal hb).comp Fin.val Fin.val_injective
  have hp : p ∈ reconstructRankSpan b n :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp ?_).symm
  have hker : reconstructRankSpan b n ≤ (innerSL ℝ (u - p)).ker := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    change ⟪u - p, v j⟫_ℝ = 0
    rw [real_inner_comm (v j) (u - p), inner_sub_right]
    change a j - ⟪v j, ∑ i, a i • v i⟫_ℝ = 0
    rw [hv.inner_right_fintype a j, sub_self]
  exact fun w hw => hker hw

/-- Finite reconstruction is contractive in the `X₂` norm. -/
theorem reconstructRank_contract (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (n : ℕ) {y : Amp} (hy : X 2 y) :
    xNorm 2 (reconstructRank c b n y) ≤ xNorm 2 y := by
  unfold xNorm
  rw [← ampLp_norm (reconstructRank_valid c hb n y), ← ampLp_norm hy,
    reconstructRank_projection c hb n hy]
  exact (reconstructRankSpan b n).norm_starProjection_apply_le _

/-- Finite reconstruction is nonexpansive on the whole `X₂` domain. -/
theorem reconstructRank_nonexpansive (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (n : ℕ) {y z : Amp} (hy : X 2 y) (hz : X 2 z) :
    xNorm 2 (reconstructRank c b n y - reconstructRank c b n z) ≤ xNorm 2 (y - z) := by
  have hpy := reconstructRank_valid c hb n y
  have hpz := reconstructRank_valid c hb n z
  unfold xNorm
  rw [xWeight_two_sub, xWeight_two_sub, ← ampLp_norm (amplitude_sub hpy hpz),
    ← ampLp_norm (amplitude_sub hy hz), ampLp_sub hpy hpz, ampLp_sub hy hz,
    reconstructRank_projection c hb n hy, reconstructRank_projection c hb n hz, ← map_sub]
  exact (reconstructRankSpan b n).norm_starProjection_apply_le _

private theorem screen_ampLp {f : Amp} (hf : Amplitude f) :
    ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k) := by
  filter_upwards [hf.2, frameRep_ampLp hf] with k hsk hk
  exact hk ▸ hsk

private theorem screen_limit {u : ℕ → RealFrameAmbient} {v : RealFrameAmbient}
    (hu : ∀ n, ∀ᵐ k ∂volume, Screen k (frameRep (u n) k))
    (ht : Tendsto u atTop (𝓝 v)) : ∀ᵐ k ∂volume, Screen k (frameRep v k) := by
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hs, ae_all_iff.2 fun n => hu (s n)] with k hk hsk
  change frameRep v k ∈ {w : Fibre | Screen k w}
  refine (frame_screen_closed k).mem_of_tendsto
    (b := atTop) (f := fun n => frameRep (u (s n)) k) ?_ (Eventually.of_forall hsk)
  exact tendsto_pi_nhds.mpr fun i =>
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp hk

private theorem basisVector_complete {b : ℕ → Amp} (hb : XBasis b) {v : RealFrameAmbient}
    (hv : ∀ᵐ k ∂volume, Screen k (frameRep v k))
    (ho : ∀ j, ⟪v, basisVector b j⟫_ℝ = 0) : v = 0 := by
  let f := frameRep v
  have hf : Amplitude f :=
    ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp v, hv⟩
  have hrep : ampLp f = v := frameRep_ext (frameRep_ampLp hf)
  let y := weightedAmp f fun k => (bracket k ^ 2)⁻¹
  have hweight : xWeight 2 y = f := by
    funext k
    exact smul_inv_smul₀ (pow_ne_zero 2 (bracket_pos k).ne') (f k)
  have hy : X 2 y := by
    unfold X
    rwa [hweight]
  have hn : y =ᵐ[volume] 0 := hb.2.2 y hy fun j => by
    have h := ho j
    rw [ambient_real_inner, basisVector] at h
    rwa [hweight, ← ampLp_inner hf (basisVector_valid hb j), hrep]
  apply frameRep_ext
  refine (show f =ᵐ[volume] 0 from ?_).trans realFrame_rep_zero.symm
  filter_upwards [hn] with k hk
  rw [← hweight]
  change (bracket k ^ 2) • y k = 0
  change y k = (0 : Fibre) at hk
  rw [hk, smul_zero]

private theorem reconstructRank_lp_tendsto (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    {y : Amp} (hy : X 2 y) :
    Tendsto (fun n => ampLp (xWeight 2 (reconstructRank c b n y))) atTop
      (𝓝 (ampLp (xWeight 2 y))) := by
  let u := ampLp (xWeight 2 y)
  let a (j : ℕ) := ⟪basisVector b j, u⟫_ℝ
  let p (n : ℕ) := ampLp (xWeight 2 (reconstructRank c b n y))
  let v := ∑' j, a j • basisVector b j
  have hv := basisVector_orthonormal hb
  have hs : Summable fun j => a j • basisVector b j := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using!
      (hv.orthogonalFamily.summable_iff_norm_sq_summable a).2 (hv.inner_products_summable u)
  have ht : Tendsto p atTop (𝓝 v) := by
    apply hs.hasSum.tendsto_sum_nat.congr
    intro n
    rw [← Fin.sum_univ_eq_sum_range]
    exact (reconstructRank_sum c hb n hy).symm
  have hr : Tendsto (fun n => u - p n) atTop (𝓝 (u - v)) := tendsto_const_nhds.sub ht
  have hscreen : ∀ᵐ k ∂volume, Screen k (frameRep (u - v) k) := by
    refine screen_limit (fun n => ?_) hr
    rw [← ampLp_sub hy (reconstructRank_valid c hb n y)]
    exact screen_ampLp (amplitude_sub hy (reconstructRank_valid c hb n y))
  have horth (j : ℕ) : ⟪u - v, basisVector b j⟫_ℝ = 0 := by
    have hlim := hr.inner (𝕜 := ℝ) (tendsto_const_nhds (x := basisVector b j))
    apply tendsto_nhds_unique hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [show p n = (reconstructRankSpan b n).starProjection u from
      reconstructRank_projection c hb n hy]
    exact ((reconstructRankSpan b n).starProjection_inner_eq_zero u (basisVector b j)
      (Submodule.subset_span ⟨⟨j, hn⟩, rfl⟩)).symm
  have he : u = v := sub_eq_zero.mp (basisVector_complete hb hscreen horth)
  change Tendsto p atTop (𝓝 u)
  rwa [he]

/-- Finite coordinate reconstruction converges for every amplitude in `X₂`. -/
theorem reconstructRank_tendsto (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    {y : Amp} (hy : X 2 y) :
    Tendsto (fun n => xNorm 2 (reconstructRank c b n y - y)) atTop (𝓝 0) := by
  have ht := (ampLp_tendsto (fun n => reconstructRank_valid c hb n y) hy).1
    (reconstructRank_lp_tendsto c hb hy)
  simpa only [xNorm, xWeight_two_sub] using ht

end QG.Scalar.Fields
