import QG.Scalar.Fields.Peierls.WaitRankCutoff
import QG.Scalar.Fields.Reconstruction.ReadingMollify

/-! Rank approximation of the actual spatial stress readout on stored waits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields.WaitRankStress

open ScalarModel Canonical Canonical.BH.RegularFlow
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Fields.ReadingOrbit QG.Scalar.Fields.WaitRankCutoff

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

def stressDensity (m g : Tensor) (d : Form4) : ℝ :=
  contract m (raise g (Canonical.stressAt g d)) * massElement g

def sliceStressDensity {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (m : Metric4) (y : Amp) (p : Four) : ℝ :=
  stressDensity (m p) (liftMetric c y (e.lift y) p.2)
    (Canonical.scalarGradient c y (e.lift y) p.2)

def sliceStress {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (m : Metric4) (y : Amp) (t : ℝ) : ℝ :=
  ∫ r : Space3, sliceStressDensity e m y (t, r)

private theorem stressDensity_zero (g : Tensor) (d : Form4) : stressDensity 0 g d = 0 := by
  simp [stressDensity, contract]

theorem stressDensity_continuousAt {m g : Tensor} {d : Form4} (hg : g.det ≠ 0) :
    ContinuousAt (fun q : Tensor × (Tensor × Form4) => stressDensity q.1 q.2.1 q.2.2)
      (m, g, d) := by
  have hm : ContinuousAt (fun q : Tensor × (Tensor × Form4) => q.1) (m, g, d) :=
    continuous_fst.continuousAt
  have hG : ContinuousAt (fun q : Tensor × (Tensor × Form4) => q.2.1) (m, g, d) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hInv : ContinuousAt (fun q : Tensor × (Tensor × Form4) => q.2.1⁻¹) (m, g, d) :=
    (continuousAt_matrix_inv g (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hg)).comp hG
  have hT : ContinuousAt (fun q : Tensor × (Tensor × Form4) =>
      Canonical.stressAt q.2.1 q.2.2) (m, g, d) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hp : ContinuousAt (fun q : Tensor × (Tensor × Form4) => q.2) (m, g, d) :=
      continuous_snd.continuousAt
    exact (stressAt_component_continuousAt g d hg i j).comp_of_eq hp rfl
  have hR : ContinuousAt (fun q : Tensor × (Tensor × Form4) =>
      raise q.2.1 (Canonical.stressAt q.2.1 q.2.2)) (m, g, d) :=
    (hInv.mul hT).mul hInv
  have hmass : ContinuousAt (fun q : Tensor × (Tensor × Form4) => massElement q.2.1) (m, g, d) :=
    Real.continuous_sqrt.continuousAt.comp (continuous_id.matrix_det.continuousAt.comp hG).neg
  unfold stressDensity contract
  refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).mul hmass
  exact ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hm)).mul
    ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hR))

open scoped Matrix.Norms.Frobenius in
private theorem metricSource_continuous {m : Metric4} (hm : MetricSource m) : Continuous m :=
  (hm.2.1 0).continuous

variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C) (B : StationaryEnergy c)

private def strongStressDensity (m : Metric4) (p : Phase × Four) : ℝ :=
  stressDensity (m p.2) (strongReadingMetric B p.1 p.2.2) (strongReadingGradient B p.1 p.2.2)

private theorem strongStressDensity_continuousAt {m : Metric4} (hm : Continuous m)
    {p : Phase × Four} (hp : p.1 ∈ readingBall B)
    (hsp : 0 < (spatialBlock (strongReadingMetric B p.1 p.2.2)).det)
    (hdet : (strongReadingMetric B p.1 p.2.2).det ≠ 0) :
    ContinuousAt (strongStressDensity B m) p := by
  let P (q : Phase × Four) : Phase × Space3 := (q.1, q.2.2)
  have hz : ContinuousAt P p :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hg : ContinuousAt (fun q : Phase × Four => strongReadingMetric B q.1 q.2.2) p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (strongReadingMetric_continuousAt B (p := P p) hp i j).comp hz
  have hd : ContinuousAt (fun q : Phase × Four => strongReadingGradient B q.1 q.2.2) p := by
    apply continuousAt_pi.mpr
    intro i
    exact (strongReadingGradient_continuousAt B (p := P p) hp hsp i).comp hz
  let F (q : Phase × Four) : Tensor × (Tensor × Form4) :=
    (m q.2, strongReadingMetric B q.1 q.2.2, strongReadingGradient B q.1 q.2.2)
  have hF : ContinuousAt F p :=
    (hm.comp continuous_snd).continuousAt.prodMk (hg.prodMk hd)
  exact (stressDensity_continuousAt (m := m p.2) (d := strongReadingGradient B p.1 p.2.2)
    hdet).comp (f := F) hF

private theorem strongStressDensity_eq
    (hl : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) (m : Metric4) (p : Four) :
    strongStressDensity B m (coordinates 2 y, p) = sliceStressDensity e m y p := by
  unfold strongStressDensity sliceStressDensity
  rw [strongReadingMetric_eq B hs, strongReadingGradient_eq B hs, hl y hy hs]

private theorem strongStressDensity_continuousAt_slice (hr : e.radius ≤ B.radius) {y : Amp}
    (hy : inBall e.radius y) (hs : SmoothEnergy y) {m : Metric4} (hm : Continuous m) (p : Four) :
    ContinuousAt (strongStressDensity B m) (coordinates 2 y, p) := by
  have hb : inBall B.radius y := ⟨hy.1, hy.2.trans_le hr⟩
  have hdet : (strongReadingMetric B (coordinates 2 y) p.2).det ≠ 0 := by
    rw [strongReadingMetric_eq B hs]
    have hneg := ((B.constrained y hb hs).1.margins p.2).2.2.2
    change (liftMetric c y (B.lift y) p.2 + (0 : Tensor)).det < 0 at hneg
    rw [add_zero] at hneg
    exact hneg.ne
  exact strongStressDensity_continuousAt B hm (p := (coordinates 2 y, p))
    (reading_coordinates_ball B hb) (reading_metric_det_pos B hb hs p.2) hdet

private theorem reached_inBall {D : Set History} (hD : GoodFamily e D) {y : Amp}
    (hy : y ∈ reachedStates e D) : SmoothEnergy y ∧ inBall e.radius y := by
  obtain ⟨hs, h6⟩ := reachedStates_bound hD hy
  have hl := lower_X (by decide : 2 ≤ 6) (hs 6)
  exact ⟨hs, hl.1, (hl.2.trans h6).trans_lt e.positive.2.2.2.2⟩

private theorem sliceStressDensity_zero {m : Metric4} {y : Amp} {p : Four} (hp : m p = 0) :
    sliceStressDensity e m y p = 0 := by
  simp only [sliceStressDensity, hp, stressDensity_zero]

/-- Uniform approximation of the prescribed density, over all reached signed
wait states and all spacetime arguments of the compactly supported source. -/
theorem reached_rank_stressDensity_uniform (hr : e.radius ≤ B.radius)
    (hl : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    (he : OrbitStability e) {D : Set History} (hD : GoodFamily e D)
    {b : ℕ → Amp} (hb : XBasis b) {m : Metric4} (hm : MetricSource m) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ reachedStates e D, ∀ p : Four,
      |sliceStressDensity e m (reconstructRank c b n y) p - sliceStressDensity e m y p| < ε := by
  intro ε hε
  let K := (coordinates 2 '' reachedStates e D) ×ˢ tsupport m
  have hK : IsCompact K := (isCompact_reachedStates he hD).prod hm.1
  have hF : ∀ q ∈ K, ContinuousAt (strongStressDensity B m) q := by
    rintro ⟨_, p⟩ ⟨⟨y, hy, rfl⟩, _⟩
    obtain ⟨hs, hball⟩ := reached_inBall e hD hy
    exact strongStressDensity_continuousAt_slice e B hr hball hs (metricSource_continuous hm) p
  obtain ⟨δ, hδ, hclose⟩ := compact_continuousAt_uniform hK hF hε
  filter_upwards [reachedStates_rank_uniform he hD hb δ hδ] with n hn
  intro y hy p
  by_cases hp : p ∈ tsupport m
  · obtain ⟨hs, hball⟩ := reached_inBall e hD hy
    let Y := reconstructRank c b n y
    have hY := reconstructRank_onBranch e hb n hball
    have hdist : dist (coordinates 2 Y, p) (coordinates 2 y, p) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
        ← coordinates_sub hY.ball.1 hball.1]
      exact (coordinates_norm_le_xNorm (x_sub hY.ball.1 hball.1)).trans_lt (hn y hy)
    have hsD := hclose (coordinates 2 y, p) ⟨mem_image_of_mem _ hy, hp⟩ (coordinates 2 Y, p) hdist
    rw [Real.dist_eq, strongStressDensity_eq e B hl hY.ball hY.smooth,
      strongStressDensity_eq e B hl hball hs] at hsD
    exact hsD
  · have hz : m p = 0 := Function.notMem_support.mp fun hs => hp (subset_closure hs)
    simp only [sliceStressDensity_zero e hz, sub_self, abs_zero, hε]

private theorem sliceStressDensity_integrable (hr : e.radius ≤ B.radius)
    (hl : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y)
    {m : Metric4} (hm : MetricSource m) (t : ℝ) :
    Integrable (fun r : Space3 => sliceStressDensity e m y (t, r)) volume := by
  let K := Prod.snd '' tsupport m
  have hK : IsCompact K := hm.1.image continuous_snd
  have hz (r : Space3) (hrK : r ∉ K) : sliceStressDensity e m y (t, r) = 0 :=
    sliceStressDensity_zero e (Function.notMem_support.mp fun h =>
      hrK (mem_image_of_mem Prod.snd (subset_closure h)))
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK hz)
  rw [continuous_iff_continuousAt]
  intro r
  have hcont := strongStressDensity_continuousAt_slice e B hr hy hs (metricSource_continuous hm) (t, r)
  have hparam : Continuous (fun r : Space3 => (coordinates 2 y, t, r)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def, strongStressDensity_eq e B hl hy hs] using hcont.comp (f := fun r : Space3 => (coordinates 2 y, t, r)) hparam.continuousAt

/-- Uniform convergence after integrating over space against the prescribed
source. The compact support supplies one finite-volume spatial carrier. -/
theorem reached_rank_sliceStress_uniform (hr : e.radius ≤ B.radius)
    (hl : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    (he : OrbitStability e) {D : Set History} (hD : GoodFamily e D)
    {b : ℕ → Amp} (hb : XBasis b) {m : Metric4} (hm : MetricSource m) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ reachedStates e D, ∀ t : ℝ,
      |sliceStress e m (reconstructRank c b n y) t - sliceStress e m y t| < ε := by
  intro ε hε
  let K := Prod.snd '' tsupport m
  have hK : IsCompact K := hm.1.image continuous_snd
  let V := (volume : Measure Space3).real K
  have hV : 0 ≤ V := measureReal_nonneg
  let a := ε / (V + 1)
  have ha : 0 < a := div_pos hε (by positivity)
  filter_upwards [reached_rank_stressDensity_uniform e B hr hl he hD hb hm a ha] with n hn
  intro y hy t
  obtain ⟨hs, hball⟩ := reached_inBall e hD hy
  let Y := reconstructRank c b n y
  have hY := reconstructRank_onBranch e hb n hball
  let F (r : Space3) := sliceStressDensity e m Y (t, r) - sliceStressDensity e m y (t, r)
  have hz (r : Space3) (hrK : r ∉ K) : F r = 0 := by
    have hz' : m (t, r) = 0 := Function.notMem_support.mp fun h =>
      hrK (mem_image_of_mem Prod.snd (subset_closure h))
    simp only [F, sliceStressDensity_zero e hz', sub_self]
  have hi := sliceStressDensity_integrable e B hr hl hY.ball hY.smooth hm t
  have hj := sliceStressDensity_integrable e B hr hl hball hs hm t
  have hbnd : ‖∫ r in K, F r‖ ≤ a * V := by
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro r _
    rw [Real.norm_eq_abs]
    exact (hn y hy (t, r)).le
  have haV : a * V < ε := by
    have heq : a * (V + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  change |(∫ r, sliceStressDensity e m Y (t, r)) - ∫ r, sliceStressDensity e m y (t, r)| < ε
  rw [← integral_sub hi hj]
  change |∫ r, F r| < ε
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← Real.norm_eq_abs]
  exact hbnd.trans_lt haV

/-- The common cutoff leaves the reached rank readout unchanged near the
actual coordinate vector, and the spatial stress error tends uniformly to zero
on all stored signed waits. -/
theorem signed_wait_rank_sliceStress_cutoff_uniform (hr : e.radius ≤ B.radius)
    (hl : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    (he : OrbitStability e) {D : Set History} (hD : GoodFamily e D)
    {b : ℕ → Amp} (hb : XBasis b) {m : Metric4} (hm : MetricSource m) :
    ∃ (R : ℝ) (χ : (n : ℕ) → (Fin n → ℝ) → ℝ), R < e.radius ∧
      (∀ n, HasCompactSupport (χ n) ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ u ∈ tsupport (χ n), xNorm 2 (combination b u) ≤ R ∧
          TangentBuffer.OnBranch e.stationaryBranch (combination b u)) ∧
        ∀ d ∈ D, ∀ i < d.length, ∀ t ∈ uIcc 0 (waitTime d i),
          let u := fun j : Fin n => ell c (coordinate c b j.val) (Canonical.segment e d i t)
          χ n =ᶠ[𝓝 u] (fun _ => 1)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ d ∈ D, ∀ i < d.length, ∀ t ∈ uIcc 0 (waitTime d i),
        let y := Canonical.segment e d i t
        let u := fun j : Fin n => ell c (coordinate c b j.val) y
        |χ n u * sliceStress e m (combination b u) t - sliceStress e m y t| < ε := by
  obtain ⟨ρ, R, χ, _, _, hR, hχ⟩ := common_wait_rank_cutoff hD hb
  have hreach (d : History) (hd : d ∈ D) (i : ℕ) (hi : i < d.length) (t : ℝ)
      (ht : t ∈ uIcc 0 (waitTime d i)) : Canonical.segment e d i t ∈ reachedStates e D :=
    ⟨d, hd, i, hi, t, ht, rfl⟩
  refine ⟨R, χ, hR, ?_, ?_⟩
  · intro n
    exact ⟨(hχ n).1, (hχ n).2.1, (hχ n).2.2.2.1,
      fun d hd i hi t ht => ((hχ n).2.2.2.2 _ (hreach d hd i hi t ht)).2⟩
  · intro ε hε
    filter_upwards [reached_rank_sliceStress_uniform e B hr hl he hD hb hm ε hε] with n hn
    intro d hd i hi t ht
    let y := Canonical.segment e d i t
    have hy : y ∈ reachedStates e D := hreach d hd i hi t ht
    have hone := ((hχ n).2.2.2.2 y hy).2.self_of_nhds
    let u := fun j : Fin n => ell c (coordinate c b j.val) y
    change χ n u = 1 at hone
    change |χ n u * sliceStress e m (combination b u) t - sliceStress e m y t| < ε
    rw [hone, one_mul]
    exact hn y hy t

private theorem wait_scalar_d4_eq {d : History} {i : ℕ} (hd : Regular e d) (hi : i < d.length)
    {p : Four} (hp : p.1 ∈ uIcc 0 (waitTime d i)) (a : Index) :
    d4 (Canonical.waitScalar e d i) a p =
      Canonical.scalarGradient c (Canonical.segment e d i p.1)
        (e.lift (Canonical.segment e d i p.1)) p.2 a := by
  obtain ⟨_, _, _, hsub, _, hslices, _⟩ := regularWaitSolved e hd hi
  obtain ⟨I, hI, hTI, hsm⟩ := hslices.smooth
  let f := Canonical.segment e d i
  have hs : ContDiffAt ℝ ∞ (Canonical.waitScalar e d i) p := hsm.scalar.contDiffAt
    ((hI.prod isOpen_univ).mem_nhds ⟨hTI (hsub hp), mem_univ _⟩)
  have hD := hs.differentiableAt (by simp)
  refine Fin.cases ?_ (fun j => ?_) a
  · have hparam : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : Space3)) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
    have h := hD.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hparam rfl
    have hv := (hslices.velocity p.1 (hsub hp) p.2).scalarADM
    change (fderiv ℝ (Canonical.waitScalar e d i) p) (1, 0) = _
    rw [h.unique hv]
    simp only [Canonical.scalarGradient, Fin.cases_zero, CommonDevelopment.cauchyData]
    ring
  · have h := hD.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change fderiv ℝ (Canonical.waitScalar e d i) p (0, axis j) =
      fderiv ℝ (position (f p.1) sc) p.2 (axis j)
    change HasFDerivAt (position (f p.1) sc) _ p.2 at h
    rw [h.fderiv]
    rfl

/-- The stationary ADM gradient gives exactly the spatial integrand in the
canonical oriented stress, including both signed endpoints. -/
theorem sliceStress_eq_canonical {d : History} {i : ℕ} (hd : Regular e d) (hi : i < d.length)
    {t : ℝ} (ht : t ∈ uIcc 0 (waitTime d i)) (m : Metric4) :
    sliceStress e m (Canonical.segment e d i t) t =
      ∫ r : Space3, contract (m (t, r))
        (raise (Canonical.waitMetric e d i (t, r))
          (stress (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (t, r))) *
        massElement (Canonical.waitMetric e d i (t, r)) := by
  unfold sliceStress
  apply integral_congr_ae
  filter_upwards with r
  rw [← Canonical.stressAt_exact]
  have he : (fun a => d4 (Canonical.waitScalar e d i) a (t, r)) =
      Canonical.scalarGradient c (Canonical.segment e d i t)
        (e.lift (Canonical.segment e d i t)) r :=
    funext (wait_scalar_d4_eq e hd hi ht)
  rw [he]
  rfl

end QG.Scalar.Fields.WaitRankStress
