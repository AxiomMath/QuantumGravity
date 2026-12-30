import QG.Scalar.Geometry.Normalization.CalibrationGraphVariance
import QG.Scalar.Geometry.Normalization.CalibrationPhysicalPrior
import QG.Scalar.Geometry.Normalization.CalibrationSchedule
import QG.Scalar.Geometry.Normalization.PriorGaussianMoments

/-! The first-graph criterion on the original loaded and waited control. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson QG.Canonical.BH.Calibration PriorGaussian DifferenceProof

set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {p : Prior} {n : ℕ}
  {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} {w : Field x}
  {A : Canonical.BH.Continuation g J} {a : ℝ}

/-- The Gaussian is prepared by undoing the complete original load.
At the read date the graph error compares the physical field on those same
columns after the load and wait against the ordinary inverse-tangent probe.
Its scalar center is arbitrary and its size is measured in the square sum. -/
def loadedControlFirstGraph (T : Control p w A a n) (R t : ℝ) (f : Amp) (e : ℝ) : Prop :=
  ∃ s, recentered T.diff x R s ∧
    let L := length c R
    let U := loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity)
    let ρ := calibrationTransport U.symm (T.ρ R)
    let V := U.trans (x.wait (L * (t - a)))
    let h := (A.tangent a t).inverse f
    (∀ q, Amplitude q → ρ.read (unitaryOp (x.F.D (dilate L q))) =
      Complex.exp (-(gaussian p n (A.tangent a p.date) q / 2 : ℝ) : ℂ)) ∧
    ∃ (m : ℝ) (b d : ℕ → x.H.E),
      (∀ j, Graph (w.freeΦ (dilate L h)).operator (ρ.vec j) (b j)) ∧
      (∀ j, Graph (w.Φ (dilate L f)).operator (V (ρ.vec j)) (V (d j))) ∧
      Summable (fun j => ‖d j - m • ρ.vec j - b j‖ ^ 2) ∧
      (∑' j, ‖d j - m • ρ.vec j - b j‖ ^ 2) ≤ e ^ 2

/-- The variance error of the literal waited control, at one positive
scale, is bounded by its first-graph defect. The ordinary comparison law
uses the prior epoch and the actual inverse tangent at the read date. -/
theorem calibration_loadedVariance_of_firstGraph (T : Control p w A a n)
    {R t : ℝ} (hR : 0 < R) {f : Amp} (hf : Amplitude f) {e : ℝ}
    (hGraph : loadedControlFirstGraph T R t f e) :
    let G := gaussian p n (A.tangent a p.date) ((A.tangent a t).inverse f)
    MemLp id 2 (controlLaw T R t f) ∧
      |centred (controlLaw T R t) f - G| ≤ |e| * (2 * Real.sqrt G + |e|) := by
  obtain ⟨s, _, hρ, m, b, d, hb, hd, hSum, hBound⟩ := hGraph
  let L := length c R
  let U := loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity)
  let ρ := calibrationTransport U.symm (T.ρ R)
  let V := U.trans (x.wait (L * (t - a)))
  let q := (A.tangent a t).inverse f
  let B := w.freeΦ (dilate L q)
  let C := w.Φ (dilate L f)
  let G := gaussian p n (A.tangent a p.date) q
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hq : Amplitude q := mapValid (A.tangent a t).continuous.2 hf
  have hOrd : QG.Witness.stateLaw ρ B = gaussianReal 0 G.toNNReal :=
    ordinary_law_of_prior_characteristic w T.diff ρ hL hρ hq
  have hOrdLp : MemLp id 2 (QG.Witness.stateLaw ρ B) := by
    rw [hOrd]
    exact memLp_id_gaussianReal 2
  have hG : 0 ≤ G := by unfold G gaussian; positivity
  have hOrdVariance : variance id (QG.Witness.stateLaw ρ B) = G := by
    rw [hOrd, variance_id_gaussianReal, Real.coe_toNNReal _ hG]
  have hActual : QG.Witness.stateLaw (calibrationTransport V ρ) C = controlLaw T R t f := by
    unfold QG.Witness.stateLaw controlLaw linear
    congr 1
    funext j
    change C.law (x.wait (L * (t - a)) (U (U.symm ((T.ρ R).vec j)))) = _
    rw [U.apply_symm_apply]
  obtain ⟨hLp, hVar⟩ := state_graph_variance_compare ρ V B C m e hOrdLp b d hb hd hSum hBound
  rw [hActual] at hLp hVar
  rw [hOrdVariance, variance_eq_integral measurable_id.aemeasurable] at hVar
  change |Real.sqrt (centred (controlLaw T R t) f) - Real.sqrt G| ≤ |e| at hVar
  let v := centred (controlLaw T R t) f
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hUpper : Real.sqrt v + Real.sqrt G ≤ 2 * Real.sqrt G + |e| := by
    have h := (le_abs_self _).trans hVar
    linarith only [h]
  refine ⟨hLp, ?_⟩
  change |v - G| ≤ _
  rw [← Real.sq_sqrt hv, ← Real.sq_sqrt hG, sq_sub_sq, abs_mul, abs_of_nonneg
    (add_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg G))]
  simpa only [Real.sqrt_sq (Real.sqrt_nonneg G)] using
    (mul_le_mul hUpper hVar (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

open private part_pythagorean from QG.Scalar.Geometry.Normalization.RecenterBlank

/-- On compact entrance and read dates one bound on the prescribed
Gaussian standard deviation applies to every finite prior stage. -/
theorem calibration_transportedGaussian_root_bound (A : Canonical.BH.Continuation g J)
    (p : Prior) {K : Set ℝ} (hK : IsCompact K) {f : Amp} (hf : Amplitude f) :
    ∃ M ≥ (0 : ℝ), ∀ a ∈ K, ∀ t ∈ K, ∀ n,
      Real.sqrt (gaussian p n (A.tangent a p.date) ((A.tangent a t).inverse f)) ≤ M := by
  obtain ⟨_, _, _, _, B, hB, _, _, _, _, _, _, _, _, _, hMove⟩ :=
    A.moves (insert p.date K) (hK.insert _)
  refine ⟨Real.sqrt ((1 + B ^ 2) * (B * (B * normAmp f)) ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro a ha t ht n
  let S := A.tangent a p.date
  let T := A.tangent a t
  let q := T.inverse f
  let z := S.direct q
  let r := z - part p n z
  have hq : Amplitude q := mapValid T.continuous.2 hf
  have hz : Amplitude z := mapValid S.continuous.1 hq
  have hr : Amplitude r := amplitude_sub hz (part_amplitude p n)
  have hFamily := (hMove a (mem_insert_of_mem _ ha)).2.1
  have hPrior := (hFamily p.date (mem_insert _ _)).1
  have hRead := (hFamily t (mem_insert_of_mem _ ht)).1
  have hqB : normAmp q ≤ B * normAmp f :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hRead f hf)
  have hzB : normAmp z ≤ B * (B * normAmp f) :=
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hPrior q hq)).trans
      (mul_le_mul_of_nonneg_left hqB hB.le)
  have hrB : normAmp (S.inverse r) ≤ B * normAmp r :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hPrior r hr)
  have hSplit : normAmp (part p n z) ^ 2 + normAmp r ^ 2 = normAmp z ^ 2 :=
    part_pythagorean p n hz
  have hrSq : normAmp r ^ 2 ≤ normAmp z ^ 2 := by
    linarith only [hSplit, sq_nonneg (normAmp (part p n z))]
  apply Real.sqrt_le_sqrt
  change normAmp (part p n z) ^ 2 + normAmp (S.inverse r) ^ 2 ≤ _
  calc
    _ ≤ normAmp (part p n z) ^ 2 + B ^ 2 * normAmp r ^ 2 := by
      rw [← mul_pow]
      exact add_le_add_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrB 2) _
    _ ≤ (1 + B ^ 2) * normAmp z ^ 2 := by
      rw [add_mul, one_mul]
      exact add_le_add (by linarith only [hSplit, sq_nonneg (normAmp r)])
        (mul_le_mul_of_nonneg_left hrSq (sq_nonneg B))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hzB 2) (by positivity)

open QG.Scalar.Integration

/-- A first-graph test already certified at each stage of this schedule
implies the transported variance estimate on that same ladder. The error
envelope may depend on the compact date set and the fixed annular probe. -/
theorem calibration_loadedVariance_on_schedule (A : Canonical.BH.Continuation g J)
    (T : ∀ a n, Control p w A a n) {I : ScheduleInputs} (S : StageSchedule I)
    {K : Set ℝ} (hK : IsCompact K) {f : Amp} (hf : Annular f)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hTest : ∀ᶠ n in atTop, ∀ R, I.test n R → ∀ a ∈ K, ∀ t ∈ K, loadedControlFirstGraph
      (T a n) R t f (e n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ a ∈ K, ∀ t ∈ K,
      let n := S.calibrationLadder.index R
      let G := gaussian p n (A.tangent a p.date) ((A.tangent a t).inverse f)
      MemLp id 2 (controlLaw (T a n) R t f) ∧
        |centred (controlLaw (T a n) R t) f - G| ≤ ε := by
  obtain ⟨M, _, hBound⟩ := calibration_transportedGaussian_root_bound A p hK hf.1
  have hSmall : Tendsto (fun n => |e n| * (2 * M + |e n|)) atTop (𝓝 0) := by
    have h := he.abs
    simp only [abs_zero] at h
    simpa only [zero_mul] using h.mul (h.const_add (2 * M))
  have hScale := (hSmall.comp S.calibrationLadder.tends).eventually_le_const hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), S.indexEventually,
    S.calibrationLadder.tends.eventually hTest, hScale] with R hR hStage hGraph hTol a ha t ht
  let n := S.calibrationLadder.index R
  obtain ⟨hLp, hVar⟩ := calibration_loadedVariance_of_firstGraph (T a n) hR hf.1
    (hGraph R (hStage.2.1 n (Nat.le_succ n)).1 a ha t ht)
  refine ⟨hLp, hVar.trans (le_trans ?_ hTol)⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (hBound a ha t ht n) (by norm_num)) _)
    (abs_nonneg _)

/-- The graph supplier at the prior epoch for the same schedule gives
the measured net covariance against the actual stationary blank. -/
theorem calibration_prior_net_of_firstGraph_schedule
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    (A : Canonical.BH.Continuation g J) (T : ∀ a n, Control p w A a n)
    {I : ScheduleInputs} (S : StageSchedule I) {K : Set ℝ} (hK : IsCompact K)
    (hTest : ∀ f, Annular f → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ R, I.test n R → ∀ a ∈ insert p.date K, ∀ t ∈ insert p.date K,
        loadedControlFirstGraph (T a n) R t f (e n)) :
    ∀ f h, Annular f → Annular h → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |net (controlLaw (T a (S.calibrationLadder.index R)) R p.date)
        (column w a R p.date x.o) f h| ≤ ε := by
  apply calibration_prior_net_of_control_variance w hAssigned E F b hx A p
    S.calibrationLadder T hK
  intro f hf ε hε
  obtain ⟨e, he, hStage⟩ := hTest f hf
  filter_upwards [calibration_loadedVariance_on_schedule A T S (hK.insert p.date) hf
    e he hStage hε] with R hR a ha
  exact (hR a (mem_insert_of_mem _ ha) p.date (mem_insert _ _)).2

end QG.Scalar.Geometry
