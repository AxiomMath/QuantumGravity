import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Canonical.Evolution

/-! Finite reconstruction tests, compact convergence and stationary branch membership. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

private def multiplierLinear (w : Space3 → ℝ) : Amp →ₗ[ℝ] Amp where
  toFun f := weightedAmp f w
  map_add' f g := by
    funext k
    exact smul_add (w k) (f k) (g k)
  map_smul' t f := by
    funext k
    exact smul_comm (w k) t (f k)

private theorem multiplier_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (f : ι → Amp)
    (w : Space3 → ℝ) :
    weightedAmp (∑ i, a i • f i) w = ∑ i, a i • weightedAmp (f i) w := by
  change multiplierLinear w (∑ i, a i • f i) = _
  simp only [map_sum, map_smul]
  rfl

private theorem amp_real_smul (t : ℝ) {f : Amp} (hf : Amplitude f) : Amplitude (t • f) :=
  amplitude_smul (t : ℂ) hf

private theorem amp_sum {ι : Type*} (s : Finset ι) (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i)) : Amplitude (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert i s hi hs =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (hf i) hs

theorem xWeight_annular_amp {f : Amp} (hf : Annular f) (m : ℕ) : X m f := by
  obtain ⟨hv, hs, a, b, _, _, hsupport⟩ := hf
  have hweight : Continuous fun k => bracket k ^ m :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).pow m
  refine ⟨fun i => (hweight.smul (hs i 0).continuous).memLp_of_hasCompactSupport ?_,
    hv.2.mono fun k hk => screen_smul ((bracket k ^ m : ℝ) : ℂ) hk⟩
  apply HasCompactSupport.intro (isCompact_closedBall 0 b)
  intro k hk
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hk
  change (bracket k ^ m) • f k i = 0
  have hzero : f k i = 0 := congrFun (hsupport k fun h => hk.not_ge h.2) i
  rw [hzero, smul_zero]

/-- Any real finite combination of the basis amplitudes belongs to every weighted domain. -/
theorem combination_smoothEnergy {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (u : Fin n → ℝ) :
    SmoothEnergy (combination b u) := by
  intro m
  unfold X xWeight combination
  rw [multiplier_sum]
  exact amp_sum Finset.univ _ fun j => amp_real_smul (u j) (xWeight_annular_amp (hb.1 j.val) m)

/-- Every finite rank test is an admissible probe. -/
theorem rankTest_probe (c : Constants) {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (u : Fin n → ℝ) :
    Probe c (rankTest c b u) := by
  unfold Probe rankTest
  refine ⟨amp_sum Finset.univ _ fun j => amp_real_smul (u j) (coordinate_probe c hb j.val).1,
    fun m => ?_⟩
  unfold probeWeight
  rw [multiplier_sum]
  exact amp_sum Finset.univ _ fun j => amp_real_smul (u j) ((coordinate_probe c hb j.val).2 m)

private theorem pairAmp_re_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (f : ι → Amp)
    {y : Amp} (hy : Amplitude y) (hf : ∀ i, Amplitude (f i)) :
    (pairAmp y (∑ i ∈ s, a i • f i)).re = ∑ i ∈ s, a i * (pairAmp y (f i)).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_right
      (amp_real_smul (a i) (hf i)) (amp_sum s _ fun j => amp_real_smul (a j) (hf j)) hy]
    change (pairAmp y ((a i : ℂ) • f i) + _).re = _
    rw [Complex.add_re, pair_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hs]

/-- A rank probe reads the prescribed real linear combination of coordinates. -/
theorem ell_rankTest (c : Constants) {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (u : Fin n → ℝ)
    {y : Amp} (hy : X 2 y) :
    ell c (rankTest c b u) y = ∑ j, u j * ell c (coordinate c b j.val) y := by
  have hr : rankTest c b u = coordinate c (fun _ => combination b u) 0 := by
    unfold rankTest coordinate toEnergy xWeight combination
    rw [multiplier_sum u, multiplier_sum u, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm (u j) (Complex.I / 2) _
  rw [hr, ell_coordinate]
  simp_rw [ell_coordinate]
  have hw : xWeight 2 (combination b u) = ∑ j, u j • xWeight 2 (b j.val) :=
    multiplier_sum u (fun j => b j.val) _
  rw [hw]
  exact pairAmp_re_sum Finset.univ u (fun j => xWeight 2 (b j.val)) hy fun j =>
    xWeight_annular_amp (hb.1 j.val) 2

theorem xNorm_sub_dist {y z : Amp} (hy : X 2 y) (hz : X 2 z) :
    xNorm 2 (y - z) = dist (ampLp (xWeight 2 y)) (ampLp (xWeight 2 z)) := by
  have hw : xWeight 2 (y - z) = xWeight 2 y - xWeight 2 z :=
    map_sub (multiplierLinear fun k => bracket k ^ 2) y z
  rw [xNorm, hw, dist_eq_norm, ← ampLp_sub hy hz, ampLp_norm (amplitude_sub hy hz)]

/-- Rank reconstruction converges uniformly over amplitudes with compact weighted `L²` image. -/
theorem reconstructRank_uniform (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    {S : Set Amp} (hS : ∀ y ∈ S, X 2 y)
    (hcompact : IsCompact ((fun y => ampLp (xWeight 2 y)) '' S)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ S, xNorm 2 (reconstructRank c b n y - y) < ε := by
  intro ε hε
  let F (y : Amp) := ampLp (xWeight 2 y)
  obtain ⟨T, hTS, hT, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hcompact.totallyBounded (ε / 3) (by positivity)
  have hn : ∀ᶠ n in atTop, ∀ v ∈ T,
      dist ((reconstructRankSpan b n).starProjection v) v < ε / 3 := by
    apply (eventually_all_finite hT).mpr
    intro v hv
    obtain ⟨y, hy, rfl⟩ := hTS hv
    filter_upwards [(reconstructRank_tendsto c hb (hS y hy)).eventually_lt_const
      (show (0 : ℝ) < ε / 3 by positivity)] with n h
    rw [xNorm_sub_dist (reconstructRank_valid c hb n y) (hS y hy),
      reconstructRank_projection c hb n (hS y hy)] at h
    exact h
  filter_upwards [hn] with n hn y hy
  obtain ⟨v, hv, hvy⟩ := Set.mem_iUnion₂.mp (hcover ⟨y, hy, rfl⟩)
  obtain ⟨z, hz, rfl⟩ := hTS hv
  let P := (reconstructRankSpan b n).starProjection
  have hvy' : dist (F y) (F z) < ε / 3 := Metric.mem_ball.mp hvy
  have hdist : dist (P (F y)) (P (F z)) ≤ dist (F y) (F z) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (reconstructRankSpan b n).norm_starProjection_apply_le _
  have htriangle := dist_triangle4 (P (F y)) (P (F z)) (F z) (F y)
  rw [dist_comm (F z) (F y)] at htriangle
  rw [xNorm_sub_dist (reconstructRank_valid c hb n y) (hS y hy),
    reconstructRank_projection c hb n (hS y hy)]
  change dist (P (F y)) (F y) < ε
  linarith [hn (F z) hv]

/-- A finite basis combination in the radius ball lies on the stationary branch. -/
theorem combination_onBranch {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (u : Fin n → ℝ)
    (hu : xNorm 2 (combination b u) < e.radius) :
    Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b u) := by
  have hs := combination_smoothEnergy hb u
  exact e.onBranch ⟨hs 2, hu⟩ hs

/-- The rank projection of any input in the radius ball stays on the stationary branch. -/
theorem reconstructRank_onBranch {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {b : ℕ → Amp} (hb : XBasis b) (n : ℕ) {y : Amp} (hy : inBall e.radius y) :
    Canonical.TangentBuffer.OnBranch e.stationaryBranch (reconstructRank c b n y) :=
  combination_onBranch e hb _ ((reconstructRank_contract c hb n hy.1).trans_lt hy.2)

end QG.Scalar.Fields
