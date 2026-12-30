import QG.Scalar.Fields.Reconstruction.ReadingFields
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! Uniform finite-rank approximation of all actual stationary reading fields. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

/-- Compactness of the order-two phase image suffices for uniform convergence
of the prescribed real orthogonal rank projections. -/
theorem reconstructRank_uniform_phase (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    {S : Set Amp} (hS : ∀ y ∈ S, X 2 y) (hcompact : IsCompact (coordinates 2 '' S)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ S, xNorm 2 (reconstructRank c b n y - y) < ε := by
  classical
  let D := coordinates 2 '' S
  let G (p : Phase) := if hp : p ∈ D then ampLp (xWeight 2 (Classical.choose hp)) else 0
  have hG (y : Amp) (hy : y ∈ S) : G (coordinates 2 y) = ampLp (xWeight 2 y) := by
    have hyD : coordinates 2 y ∈ D := mem_image_of_mem _ hy
    dsimp only [G]
    rw [dite_eq_left hyD]
    have hys := Classical.choose_spec hyD
    have he := Canonical.SmallBranch.ae_eq_of_coordinates_eq (hS _ hys.1) (hS y hy) hys.2
    exact ampLp_congr (hS _ hys.1) (hS _ hy) (he.mono fun _ he => by simp only [xWeight, weightedAmp, he])
  have hLip : LipschitzOnWith (Real.sqrt (Fintype.card Component)).toNNReal G D := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [hG y hy, hG z hz, ← xNorm_sub_dist (hS y hy) (hS z hz), dist_eq_norm,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _), ← coordinates_sub (hS y hy) (hS z hz)]
    exact xNorm_le_coordinates (x_sub (hS y hy) (hS z hz))
  have he : G '' D = (fun y => ampLp (xWeight 2 y)) '' S := by
    ext v
    constructor
    · rintro ⟨_, ⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(hG y hy).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨coordinates 2 y,mem_image_of_mem _ hy,hG y hy⟩
  apply reconstructRank_uniform c hb hS
  rw [← he]
  exact hcompact.image_of_continuousOn hLip.continuousOn

/-- Each canonical rank coordinate is continuous along a continuous
order-two phase family of admissible amplitudes. -/
theorem ell_coordinate_continuousOn {P : Type*} [TopologicalSpace P]
    (c : Constants) {b : ℕ → Amp} (hb : XBasis b) (j : ℕ) {U : Set P} {y : P → Amp}
    (hy : ∀ p ∈ U, X 2 (y p)) (hz : ContinuousOn (fun p => coordinates 2 (y p)) U) :
    ContinuousOn (fun p => ell c (coordinate c b j) (y p)) U := by
  have hL : ContinuousOn (fun p => ampLp (xWeight 2 (y p))) U := by
    intro p hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let C := 1 + Real.sqrt (Fintype.card Component)
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [self_mem_nhdsWithin (s := U) (a := p),
      Metric.tendsto_nhds.mp (hz p hp).tendsto (ε / C) (div_pos hε hC)] with q hq hdist
    rw [← xNorm_sub_dist (hy q hq) (hy p hp)]
    have hn := xNorm_le_coordinates (x_sub (hy q hq) (hy p hp))
    rw [coordinates_sub (hy q hq) (hy p hp), ← dist_eq_norm] at hn
    have hC' : Real.sqrt (Fintype.card Component) ≤ C := by dsimp [C]; linarith
    have hmul := mul_lt_mul_of_pos_left hdist hC
    rw [mul_comm C (ε / C), div_mul_cancel₀ _ hC.ne'] at hmul
    exact hn.trans_lt ((mul_le_mul_of_nonneg_right hC' dist_nonneg).trans_lt hmul)
  refine ((continuousOn_const (c := ampLp (xWeight 2 (b j)))).inner (𝕜 := ℝ) hL).congr ?_
  intro p hp
  change ell c (coordinate c b j) (y p) = ⟪ampLp (xWeight 2 (b j)), ampLp (xWeight 2 (y p))⟫_ℝ
  rw [ell_coordinate, real_inner_comm, ambient_real_inner, ampLp_inner (hy p hp) (xWeight_annular_amp (hb.1 j) 2)]

/-- Continuity at a compact set controls perturbations into the ambient
space with a single positive distance tolerance. -/
theorem compact_continuousAt_uniform {A E : Type*} [PseudoMetricSpace A] [PseudoMetricSpace E]
    {K : Set A} (hK : IsCompact K) {F : A → E} (hF : ∀ x ∈ K, ContinuousAt F x)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → dist (F y) (F x) < ε := by
  let U (x : A) := {y | dist (F y) (F x) < ε / 2}
  have hU (x : A) (hx : x ∈ K) : U x ∈ 𝓝 x :=
    (hF x hx).tendsto (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ,hδ,hs⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds hK hU
  refine ⟨δ,hδ,fun x hx y hy => ?_⟩
  obtain ⟨q,hq⟩ := hs x hx
  have hxq := hq (show dist x x < δ by simpa using hδ)
  have hyq := hq (show dist x y < δ by rwa [dist_comm])
  calc
    _ ≤ dist (F y) (F q) + dist (F q) (F x) := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (F q) (F x)]; linarith only [(show dist (F x) (F q) < ε / 2 from hxq), (show dist (F y) (F q) < ε / 2 from hyq)]

private theorem rank_phase_error_le (c : Constants) {b : ℕ → Amp} (hb : XBasis b)
    (n : ℕ) {y : Amp} (hy : X 2 y) :
    dist (coordinates 2 (reconstructRank c b n y)) (coordinates 2 y) ≤
      xNorm 2 (reconstructRank c b n y - y) := by
  rw [dist_eq_norm, ← coordinates_sub (reconstructRank_valid c hb n y) hy]
  exact coordinates_norm_le_xNorm (x_sub (reconstructRank_valid c hb n y) hy)

/-- The actual constrained metric, scalar and canonical gradient converge
uniformly under the prescribed rank reconstruction on compact strong data. -/
theorem strongReading_rank_uniform {c : Constants} (B : StationaryEnergy c)
    {b : ℕ → Amp} (hb : XBasis b) {S : Set Amp} (hS : ∀ y ∈ S, SmoothEnergy y ∧ inBall B.radius y)
    (hScompact : IsCompact (coordinates 2 '' S)) {K : Set Space3} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ S, ∀ r ∈ K,
      (∀ i j, |liftMetric c (reconstructRank c b n y) (B.lift (reconstructRank c b n y)) r i j -
        liftMetric c y (B.lift y) r i j| < ε) ∧
      |position (reconstructRank c b n y) sc r - position y sc r| < ε ∧
      ∀ i, |Canonical.scalarGradient c (reconstructRank c b n y) (B.lift (reconstructRank c b n y)) r i -
        Canonical.scalarGradient c y (B.lift y) r i| < ε := by
  let D := (coordinates 2 '' S) ×ˢ K
  have hD : IsCompact D := hScompact.prod hK
  have hρ (p : Phase × Space3) (hp : p ∈ D) : p.1 ∈ readingBall B ∧
      0 < (spatialBlock (strongReadingMetric B p.1 p.2)).det := by
    obtain ⟨y,hy,he⟩ := hp.1
    rw [← he]
    exact ⟨reading_coordinates_ball B (hS y hy).2,
      reading_metric_det_pos B (hS y hy).2 (hS y hy).1 _⟩
  have hC (F : Phase × Space3 → ℝ) (hF : ∀ x ∈ D, ContinuousAt F x) :
      ∀ᶠ n in atTop, ∀ y ∈ S, ∀ r ∈ K,
        |F (coordinates 2 (reconstructRank c b n y), r) - F (coordinates 2 y, r)| < ε := by
    obtain ⟨δ,hδ,h⟩ := compact_continuousAt_uniform hD hF hε
    filter_upwards [reconstructRank_uniform_phase c hb (fun y hy => (hS y hy).2.1) hScompact δ hδ] with n hn
    intro y hy r hr
    apply h (coordinates 2 y, r) ⟨mem_image_of_mem _ hy, hr⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (rank_phase_error_le c hb n (hS y hy).2.1).trans_lt (hn y hy)
  have hm : ∀ᶠ n in atTop, ∀ i j : Index, ∀ y ∈ S, ∀ r ∈ K,
      |strongReadingMetric B (coordinates 2 (reconstructRank c b n y)) r i j -
        strongReadingMetric B (coordinates 2 y) r i j| < ε :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      hC _ fun p hp => strongReadingMetric_continuousAt B (hρ p hp).1 i j
  have hφ := hC (fun zr => strongReadingScalar zr.1 zr.2) fun _ _ =>
    strongReadingScalar_continuous.continuousAt
  have hd : ∀ᶠ n in atTop, ∀ i : Index, ∀ y ∈ S, ∀ r ∈ K,
      |strongReadingGradient B (coordinates 2 (reconstructRank c b n y)) r i -
        strongReadingGradient B (coordinates 2 y) r i| < ε :=
    Filter.eventually_all.mpr fun i =>
      hC _ fun p hp => strongReadingGradient_continuousAt B (hρ p hp).1 (hρ p hp).2 i
  filter_upwards [hm,hφ,hd] with n hm hφ hd
  intro y hy r hr
  have hy' : SmoothEnergy (reconstructRank c b n y) := combination_smoothEnergy hb _
  have hyS := (hS y hy).1
  refine ⟨fun i j => ?_, ?_, fun i => ?_⟩
  · simpa only [strongReadingMetric_eq B hy', strongReadingMetric_eq B hyS] using hm i j y hy r hr
  · simpa only [strongReadingScalar_eq hy', strongReadingScalar_eq hyS] using hφ y hy r hr
  · simpa only [strongReadingGradient_eq B hy', strongReadingGradient_eq B hyS] using hd i y hy r hr

end QG.Scalar.Fields
