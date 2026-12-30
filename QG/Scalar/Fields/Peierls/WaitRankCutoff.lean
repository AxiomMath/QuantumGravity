import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Fields.Reconstruction.ReadingRank
import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Geometry.Normalization.Vacuum
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A common smooth branch cutoff for all stored waits at each finite rank. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields.WaitRankCutoff

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Fields
open QG.Scalar.Fields.ReadingOrbit QG.Scalar.Geometry

set_option synthInstance.maxSize 2048

variable {c : Constants} {C : Chart c} {e : Canonical.Evolution C} {D : Set History}

def reachedStates (e : Canonical.Evolution C) (D : Set History) : Set Amp :=
  {y | ∃ d ∈ D, ∃ i < d.length, ∃ t ∈ uIcc 0 (waitTime d i), Canonical.segment e d i t = y}

private theorem common_length (hD : GoodFamily e D) :
    ∃ N, ∀ d ∈ D, d.length = N := by
  rcases hD with ⟨⟨N, K, _, rfl⟩, _, _⟩ | ⟨d, _, rfl⟩
  · exact ⟨N, by rintro _ ⟨p, _, rfl⟩; exact List.length_ofFn⟩
  · exact ⟨d.length, fun _ hd => congrArg List.length (mem_singleton_iff.mp hd)⟩

/-- The union of the actual phase images over all waits remains compact. -/
theorem isCompact_reachedStates (he : OrbitStability e) (hD : GoodFamily e D) :
    IsCompact (coordinates 2 '' reachedStates e D) := by
  obtain ⟨N, hN⟩ := common_length hD
  let K (i : Fin N) : Set Phase :=
    {v | ∃ d ∈ D, ∃ t ∈ uIcc 0 (waitTime d i), coordinates 2 (Canonical.segment e d i t) = v}
  have heq : coordinates 2 '' reachedStates e D = ⋃ i, K i := by
    ext v
    constructor
    · rintro ⟨_, ⟨d, hd, i, hi, t, ht, rfl⟩, rfl⟩
      have hiN : i < N := (hN d hd) ▸ hi
      exact mem_iUnion.mpr ⟨⟨i, hiN⟩, d, hd, t, ht, rfl⟩
    · intro hv
      obtain ⟨i, d, hd, t, ht, rfl⟩ := mem_iUnion.mp hv
      have hi : (i : ℕ) < d.length := (hN d hd).symm ▸ i.isLt
      exact ⟨_, ⟨d, hd, i, hi, t, ht, rfl⟩, rfl⟩
  rw [heq]
  exact isCompact_iUnion fun i => isCompact_reached_signed he hD
    (fun d hd => (hN d hd).symm ▸ i.isLt)

private theorem abs_le_of_signed {t T : ℝ} (ht : t ∈ uIcc 0 T) : |t| ≤ |T| := by
  change min 0 T ≤ t ∧ t ≤ max 0 T at ht
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans ht.1,
    ht.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

/-- Both endpoints and every intervening date obey the same strict branch margin. -/
theorem reachedStates_bound (hD : GoodFamily e D) {y : Amp} (hy : y ∈ reachedStates e D) :
    SmoothEnergy y ∧ xNorm 6 y ≤ e.bound * e.small := by
  obtain ⟨d, hd, i, hi, t, ht, rfl⟩ := hy
  exact regular_segment_bound e (regular_of_goodFamily e hD hd) hi (abs_le_of_signed ht)

/-- One rank works uniformly across all waits, including both signs and zero duration. -/
theorem reachedStates_rank_uniform (he : OrbitStability e) (hD : GoodFamily e D)
    {b : ℕ → Amp} (hb : XBasis b) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ reachedStates e D, xNorm 2 (reconstructRank c b n y - y) < ε :=
  reconstructRank_uniform_phase c hb (fun _ hy => (reachedStates_bound hD hy).1 2)
    (isCompact_reachedStates he hD)

/-- At each rank the exact finite coordinate vectors of all signed waits form
a compact set. The coordinate map descends through the order-two phase. -/
theorem isCompact_reached_rank_coordinates (he : OrbitStability e) (hD : GoodFamily e D)
    {b : ℕ → Amp} (hb : XBasis b) (n : ℕ) :
    IsCompact ((fun (y : Amp) (j : Fin n) => ell c (coordinate c b j.val) y) '' reachedStates e D) := by
  classical
  let K := coordinates 2 '' reachedStates e D
  let Y (p : Phase) := if hp : p ∈ K then Classical.choose hp else 0
  let F (p : Phase) (j : Fin n) := ell c (coordinate c b j.val) (Y p)
  have hY (p : Phase) (hp : p ∈ K) : Y p ∈ reachedStates e D ∧ coordinates 2 (Y p) = p := by
    simpa only [Y, dite_eq_left hp] using Classical.choose_spec hp
  have hX (p : Phase) (hp : p ∈ K) : X 2 (Y p) := (reachedStates_bound hD (hY p hp).1).1 2
  have hco : ContinuousOn (fun p => coordinates 2 (Y p)) K :=
    continuousOn_id.congr fun p hp => (hY p hp).2
  have hF : ContinuousOn F K :=
    continuousOn_pi.mpr fun j => ell_coordinate_continuousOn c hb j.val hX hco
  have heq : F '' K = (fun (y : Amp) (j : Fin n) => ell c (coordinate c b j.val) y) '' reachedStates e D := by
    ext u
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Y p, (hY p hp).1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hp : coordinates 2 y ∈ K := mem_image_of_mem _ hy
      refine ⟨coordinates 2 y, hp, ?_⟩
      have hx := (reachedStates_bound hD hy).1 2
      have hae := Canonical.SmallBranch.ae_eq_of_coordinates_eq (hX _ hp) hx (hY _ hp).2
      funext j
      exact congrArg (fun z : ℂ => 2 * z.im) (Boson.realFrame_pair_congr hae EventuallyEq.rfl)
  rw [← heq]
  exact (isCompact_reachedStates he hD).image_of_continuousOn hF

private def coefficientSquare {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ j, (u j) ^ 2

private theorem coefficientSquare_nonneg {n : ℕ} (u : Fin n → ℝ) :
    0 ≤ coefficientSquare u := Finset.sum_nonneg fun j _ => sq_nonneg (u j)

private theorem coefficientSquare_smooth (n : ℕ) (m : ℕ∞ω) :
    ContDiff ℝ m (coefficientSquare : (Fin n → ℝ) → ℝ) :=
  ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2

private theorem coefficient_square_body_compact (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {u : Fin n → ℝ | coefficientSquare u ≤ R ^ 2} := by
  have hclosed : IsClosed {u : Fin n → ℝ | coefficientSquare u ≤ R ^ 2} :=
    isClosed_le (coefficientSquare_smooth n 0).continuous continuous_const
  apply (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset hclosed
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  have hj : (u j) ^ 2 ≤ coefficientSquare u :=
    Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp (by rw [sq_abs]; exact hj.trans hu)

private theorem common_profile {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ χ : (n : ℕ) → (Fin n → ℝ) → ℝ,
      ∀ n, HasCompactSupport (χ n) ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ u, 0 ≤ χ n u ∧ χ n u ≤ 1) ∧
        tsupport (χ n) ⊆ {u | coefficientSquare u ≤ R ^ 2} ∧
        ∀ u, coefficientSquare u < ρ ^ 2 → χ n =ᶠ[𝓝 u] (fun _ => 1) := by
  have hR := hρ.trans hρR
  let β : ContDiffBump (0 : ℝ) :=
    ⟨ρ ^ 2, R ^ 2, by positivity, (sq_lt_sq₀ hρ.le hR.le).mpr hρR⟩
  let χ (n : ℕ) (u : Fin n → ℝ) := β (coefficientSquare u)
  refine ⟨χ, fun n => ?_⟩
  let Q := {u : Fin n → ℝ | coefficientSquare u ≤ R ^ 2}
  have hQ : IsCompact Q := coefficient_square_body_compact n hR.le
  have hz (u : Fin n → ℝ) (hu : u ∉ Q) : χ n u = 0 := by
    apply β.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (coefficientSquare_nonneg u)]
    exact le_of_lt (lt_of_not_ge hu)
  have hs : Function.support (χ n) ⊆ Q := fun u hu => by
    by_contra hout
    exact hu (hz u hout)
  refine ⟨HasCompactSupport.intro hQ hz, β.contDiff.comp (coefficientSquare_smooth n ∞),
    fun u => ⟨β.nonneg, β.le_one⟩, closure_minimal hs hQ.isClosed, ?_⟩
  intro u hu
  have hmem : {v : Fin n → ℝ | coefficientSquare v < ρ ^ 2} ∈ 𝓝 u :=
    (isOpen_lt (coefficientSquare_smooth n 0).continuous continuous_const).mem_nhds hu
  filter_upwards [hmem] with v hv
  exact β.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (coefficientSquare_nonneg v)]
    exact hv.le)

/-- Any two strict radii between the reached bound and the stationary
branch radius give a single rank-cutoff profile for all signed waits. -/
theorem wait_rank_cutoff_of_radii (hD : GoodFamily e D) {b : ℕ → Amp} (hb : XBasis b)
    {ρ R : ℝ} (hMρ : e.bound * e.small < ρ) (hρR : ρ < R) (hRe : R < e.radius) :
    ∃ χ : (n : ℕ) → (Fin n → ℝ) → ℝ,
      ∀ n, HasCompactSupport (χ n) ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ u, 0 ≤ χ n u ∧ χ n u ≤ 1) ∧
        (∀ u ∈ tsupport (χ n), xNorm 2 (combination b u) ≤ R ∧
          Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b u)) ∧
        ∀ y ∈ reachedStates e D,
          let u := fun j : Fin n => ell c (coordinate c b j.val) y
          xNorm 2 (combination b u) < ρ ∧ χ n =ᶠ[𝓝 u] (fun _ => 1) := by
  have hM : 0 < e.bound * e.small :=
    mul_pos (zero_lt_one.trans_le e.positive.2.2.2.1) e.positive.2.1
  have hρ : 0 < ρ := hM.trans hMρ
  obtain ⟨χ, hχ⟩ := common_profile hρ hρR
  refine ⟨χ, fun n => ?_⟩
  obtain ⟨hcomp, hdiff, hrange, hsup, hone⟩ := hχ n
  refine ⟨hcomp, hdiff, hrange, ?_, ?_⟩
  · intro u hu
    have hsq : (xNorm 2 (combination b u)) ^ 2 ≤ R ^ 2 := by
      rw [combination_xNorm_two_sq hb]
      exact hsup hu
    have huR := (sq_le_sq₀ (xNorm_nonneg _ _) (hρ.trans hρR).le).mp hsq
    exact ⟨huR, combination_onBranch e hb u (huR.trans_lt hRe)⟩
  · intro y hy
    let u := fun j : Fin n => ell c (coordinate c b j.val) y
    obtain ⟨hs, h6⟩ := reachedStates_bound hD hy
    have hlower := lower_X (by decide : 2 ≤ 6) (hs 6)
    have hu : xNorm 2 (combination b u) < ρ :=
      ((reconstructRank_contract c hb n hlower.1).trans (hlower.2.trans h6)).trans_lt hMρ
    refine ⟨hu, hone u ?_⟩
    change (∑ j, (u j) ^ 2) < ρ ^ 2
    rw [← combination_xNorm_two_sq hb]
    exact (sq_lt_sq₀ (xNorm_nonneg _ _) hρ.le).mpr hu

/-- The same pair of radii works for all ranks and all signed waits. At
every reached coordinate, the rank's cutoff is one in a neighbourhood.
All points in its compact support remain on the actual stationary branch. -/
theorem common_wait_rank_cutoff (hD : GoodFamily e D) {b : ℕ → Amp} (hb : XBasis b) :
    ∃ (ρ R : ℝ) (χ : (n : ℕ) → (Fin n → ℝ) → ℝ),
      e.bound * e.small < ρ ∧ ρ < R ∧ R < e.radius ∧
      ∀ n, HasCompactSupport (χ n) ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ u, 0 ≤ χ n u ∧ χ n u ≤ 1) ∧
        (∀ u ∈ tsupport (χ n), xNorm 2 (combination b u) ≤ R ∧
          Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b u)) ∧
        ∀ y ∈ reachedStates e D,
          let u := fun j : Fin n => ell c (coordinate c b j.val) y
          xNorm 2 (combination b u) < ρ ∧ χ n =ᶠ[𝓝 u] (fun _ => 1) := by
  let M := e.bound * e.small
  let ρ := (2 * M + e.radius) / 3
  let R := (M + 2 * e.radius) / 3
  have hMe : M < e.radius := e.positive.2.2.2.2
  have hMρ : M < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ, R]; linarith
  have hRe : R < e.radius := by dsimp [R]; linarith
  obtain ⟨χ, hχ⟩ := wait_rank_cutoff_of_radii hD hb hMρ hρR hRe
  exact ⟨ρ, R, χ, hMρ, hρR, hRe, hχ⟩

/-- The compactly supported cutoffs apply at every rank, and sufficiently
large ranks also reconstruct the full signed reached states uniformly in X₂. -/
theorem common_wait_rank_cutoff_and_convergence (he : OrbitStability e) (hD : GoodFamily e D)
    {b : ℕ → Amp} (hb : XBasis b) :
    ∃ (ρ R : ℝ) (χ : (n : ℕ) → (Fin n → ℝ) → ℝ),
      e.bound * e.small < ρ ∧ ρ < R ∧ R < e.radius ∧
      (∀ n, HasCompactSupport (χ n) ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ u, 0 ≤ χ n u ∧ χ n u ≤ 1) ∧
        (∀ u ∈ tsupport (χ n), xNorm 2 (combination b u) ≤ R ∧
          Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b u))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ reachedStates e D,
        let u := fun j : Fin n => ell c (coordinate c b j.val) y
        (χ n =ᶠ[𝓝 u] (fun _ => 1)) ∧ xNorm 2 (combination b u - y) < ε := by
  obtain ⟨ρ, R, χ, hMρ, hρR, hRe, hχ⟩ := common_wait_rank_cutoff hD hb
  refine ⟨ρ, R, χ, hMρ, hρR, hRe, ?_, ?_⟩
  · intro n
    exact ⟨(hχ n).1, (hχ n).2.1, (hχ n).2.2.1, (hχ n).2.2.2.1⟩
  · intro ε hε
    filter_upwards [reachedStates_rank_uniform he hD hb ε hε] with n hn
    exact fun y hy => ⟨((hχ n).2.2.2.2 y hy).2, hn y hy⟩

end QG.Scalar.Fields.WaitRankCutoff
