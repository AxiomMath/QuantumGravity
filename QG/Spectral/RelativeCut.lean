import QG.Spectral.SparseDisplacement
import QG.Spectral.PowerComparison

/-! A small relative commutator on finite vectors raises a graph comparison
by one order. The matrix may have infinitely many nonzero entries in a row
or column. The cutoff is bounded at every step, and the final inequalities
use the maximal spectral domains. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {ι : Type} {H : Hilbert} {b : HilbertBasis ι ℂ H.E}
    {T : ι → ι → ℂ} {G : PartialOp H} {a d : ι → ℝ} {B M p δ : ℝ}

/-- A first-order comparison with d on both full domains. -/
structure DiagonalComparison (G : PartialOp H) (b : HilbertBasis ι ℂ H.E)
    (d : ι → ℝ) (B : ℝ) : Prop where
  weight : ∀ i, 1 ≤ d i
  bound : 1 ≤ B
  domain : G.domain = ((weightSpectrum b d).power 1).domain
  norms : ∀ {x y f}, Graph ((weightSpectrum b d).power 1) x y → Graph G x f →
    ‖y‖ ≤ B * ‖f‖ ∧ ‖f‖ ≤ B * ‖y‖

theorem DiagonalComparison.ofPowers {A : Spectrum H} {C K : ℝ}
    (hd : ∀ i, 1 ≤ d i) (hl : PowerEstimate A (weightSpectrum b d) 1 1 C)
    (hu : PowerEstimate (weightSpectrum b d) A 1 1 K) :
    DiagonalComparison (A.power 1) b d (max 1 (max C K)) := by
  refine ⟨hd, le_max_left _ _, (hl.equiv hu).1, ?_⟩
  intro x y f hy hf
  obtain ⟨_, hv, hb⟩ := hl _ _ hf
  obtain ⟨_, hw, hc⟩ := hu _ _ hy
  rw [graphUnique hv hy] at hb
  rw [graphUnique hw hf] at hc
  exact ⟨hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
    (norm_nonneg _)), hc.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩

/-- The commutator matrix with a truncated power of a. -/
def cutEntry (T : ι → ι → ℂ) (a : ι → ℝ) (p : ℝ) (n : ℕ) (i j : ι) : ℂ :=
  (↑(min (a i ^ p) (n : ℝ) - min (a j ^ p) (n : ℝ)) : ℂ) * T i j

def cutWeight (d a : ι → ℝ) (p M : ℝ) (n : ℕ) (j : ι) : ℝ :=
  d j * (min (a j ^ p) (n : ℝ) + M)

/-- Only finite sections are required. A constant M absorbs low inputs. -/
def RelativeCut (T : ι → ι → ℂ) (d a : ι → ℝ) (p δ M : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (s t : Finset ι) (u : ι → ℂ),
    (∑ i ∈ t, ‖∑ j ∈ s, cutEntry T a p n i j * u j‖ ^ 2) ≤
      δ ^ 2 * ∑ j ∈ s, ‖(cutWeight d a p M n j : ℂ) * u j‖ ^ 2

theorem cutSum (b : HilbertBasis ι ℂ H.E) (ha : ∀ i, 1 ≤ a i) (hp : 0 ≤ p)
    (n : ℕ) (s : Finset ι) (u : ι → ℂ) :
    displacementPowerCut (weightSpectrum b a) p n (∑ j ∈ s, u j • b j) =
      ∑ j ∈ s, ((↑(min (a j ^ p) (n : ℝ)) : ℂ) * u j) • b j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, displacementPowerCut,
    (basisDiagonal b (fun i => a i - 1)).boundedAt (displacementCutSymbol_bb hp n)]
  simp only [displacementCutSymbol, abs_of_nonneg (sub_nonneg.mpr (ha j)),
    add_comm (1 : ℝ), sub_add_cancel, smul_smul, mul_comm]

theorem cutWeightGraph (b : HilbertBasis ι ℂ H.E) (ha : ∀ i, 1 ≤ a i) (hp : 0 ≤ p)
    (n : ℕ) {x y : H.E} (h : Graph ((weightSpectrum b d).power 1) x y) :
    Graph ((weightSpectrum b d).power 1)
      (displacementPowerCut (weightSpectrum b a) p n x)
      (displacementPowerCut (weightSpectrum b a) p n y) := by
  apply (weightGraph _ _ _ _ _).mpr
  intro i
  rw [cutRepr b ha hp, cutRepr b ha hp, (weightGraph b d _ _ _).mp h]
  ring

theorem RelativeCut.norm (h : RelativeCut T d a p δ M) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hc : MatrixColumns G b T) (ha : ∀ i, 1 ≤ a i) (hp : 0 ≤ p)
    {n : ℕ} (hn : 0 < n) {x y f z : H.E} (hx : x ∈ Submodule.span ℂ (Set.range b))
    (hy : Graph ((weightSpectrum b d).power 1) x y) (hf : Graph G x f)
    (hz : Graph G (displacementPowerCut (weightSpectrum b a) p n x) z) :
    ‖displacementPowerCut (weightSpectrum b a) p n f - z‖ ≤
      δ * (‖displacementPowerCut (weightSpectrum b a) p n y‖ + M * ‖y‖) := by
  let W := displacementPowerCut (weightSpectrum b a) p n
  obtain ⟨s, u, rfl⟩ := exists_basis_sum b hx
  obtain ⟨g, hg, he⟩ := hc.action s u
  rw [cutSum b ha hp] at hz
  obtain ⟨r, hr, he'⟩ := hc.action s (fun j => (↑(min (a j ^ p) (n : ℝ)) : ℂ) * u j)
  have heq (i : ι) : b.repr (W f - z) i = ∑ j ∈ s, cutEntry T a p n i j * u j := by
    rw [graphUnique hf hg, graphUnique hz hr, map_sub, lp.coeFn_sub, Pi.sub_apply,
      cutRepr b ha hp, he, he', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cutEntry, Complex.ofReal_sub]
    ring
  have hw : W y + (M : ℂ) • y = ∑ j ∈ s, ((cutWeight d a p M n j : ℂ) * u j) • b j := by
    rw [graphUnique hy (weightSum b d 1 s u), cutSum b ha hp, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← add_smul, cutWeight, Real.rpow_one, Complex.ofReal_mul, Complex.ofReal_add]
    congr 1
    ring
  have hb : ‖W f - z‖ ≤ δ * ‖W y + (M : ℂ) • y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, hw, basis_sum_norm_sq]
    apply le_of_tendsto' (repr_sq_sum b _)
    intro t
    simp only [heq]
    exact h n hn s t u
  refine hb.trans (mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) ?_) hδ)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]

namespace DiagonalComparison

private theorem cutBoundsFinite (h : DiagonalComparison G b d B) (hc : MatrixColumns G b T)
    (ha : ∀ i, 1 ≤ a i) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (ht : RelativeCut T d a p (1 / (2 * B)) M)
    {n : ℕ} (hn : 0 < n) {x y f : H.E} (hx : x ∈ Submodule.span ℂ (Set.range b))
    (hy : Graph ((weightSpectrum b d).power 1) x y) (hf : Graph G x f) :
    let W := displacementPowerCut (weightSpectrum b a) p n
    ‖W y‖ ≤ 2 * B * ‖W f‖ + M * ‖y‖ ∧ ‖W f‖ ≤ 2 * B * ‖W y‖ + M * ‖y‖ := by
  let W := displacementPowerCut (weightSpectrum b a) p n
  have hB := zero_lt_one.trans_le h.bound
  have hwy := cutWeightGraph b ha hp n hy
  obtain ⟨z, hz⟩ := graphExists.mp (show W x ∈ G.domain by rw [h.domain]; exact hwy.choose)
  have he := ht.norm (by positivity) hM hc ha hp hn hx hy hf hz
  have hb := h.norms hwy hz
  have hs : B * ‖W f - z‖ ≤ (‖W y‖ + M * ‖y‖) / 2 := by
    refine (mul_le_mul_of_nonneg_left he hB.le).trans_eq ?_
    field_simp
    rfl
  have h' := (le_abs_self _).trans (abs_norm_sub_norm_le (W f) z)
  constructor
  · have hk := (neg_le_abs _).trans (abs_norm_sub_norm_le (W f) z)
    linarith only [hb.1, hs, mul_le_mul_of_nonneg_left hk hB.le]
  · have he' : ‖W f - z‖ ≤ ‖W y‖ + M * ‖y‖ :=
      he.trans (mul_le_of_le_one_left (by positivity)
        ((div_le_one₀ (by positivity)).mpr (by linarith [h.bound])))
    linarith only [hb.2, h', he', le_mul_of_one_le_left (norm_nonneg (W y)) h.bound]

theorem cutBounds (h : DiagonalComparison G b d B) (hc : MatrixColumns G b T)
    (ha : ∀ i, 1 ≤ a i) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (ht : RelativeCut T d a p (1 / (2 * B)) M)
    {n : ℕ} (hn : 0 < n) {x y f : H.E}
    (hy : Graph ((weightSpectrum b d).power 1) x y) (hf : Graph G x f) :
    let W := displacementPowerCut (weightSpectrum b a) p n
    ‖W y‖ ≤ 2 * B * ‖W f‖ + M * ‖y‖ ∧ ‖W f‖ ≤ 2 * B * ‖W y‖ + M * ‖y‖ := by
  let W := displacementPowerCut (weightSpectrum b a) p n
  obtain ⟨u, v, huv, _, hv⟩ := (weightCore b d 1).approximate hy
  choose g hg using fun m => graphExists.mp
    (show u m ∈ G.domain by rw [h.domain]; exact (huv m).2.choose)
  have hl : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd : Tendsto (fun m => B * dist (v m) y) atTop (𝓝 0) := by
      simpa using (hv.dist (tendsto_const_nhds (x := y))).const_mul B
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) hd
    rw [dist_eq_norm, dist_eq_norm]
    exact (h.norms (graphSub (huv m).2 hy) (graphSub (hg m) hf)).2
  have hb (m : ℕ) := h.cutBoundsFinite hc ha hp hM ht hn (huv m).1 (huv m).2 (hg m)
  have h1 := ((W.continuous.tendsto _).comp hv).norm
  have h2 := ((W.continuous.tendsto _).comp hl).norm
  exact ⟨le_of_tendsto_of_tendsto h1 ((h2.const_mul _).add (hv.norm.const_mul _))
    (Eventually.of_forall fun m => (hb m).1),
    le_of_tendsto_of_tendsto h2 ((h1.const_mul _).add (hv.norm.const_mul _))
      (Eventually.of_forall fun m => (hb m).2)⟩

/-- Both implications retain their full natural input domains. -/
theorem raise (h : DiagonalComparison G b d B) (hc : MatrixColumns G b T)
    (ha : ∀ i, 1 ≤ a i) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (ht : RelativeCut T d a p (1 / (2 * B)) M) {x y f : H.E}
    (hy : Graph ((weightSpectrum b d).power 1) x y) (hf : Graph G x f) :
    let A := weightSpectrum b a
    (∀ w, Graph (A.power p) f w → A.graphBound p y (B * (2 + M) * ‖w‖)) ∧
      (∀ w, Graph (A.power p) y w → A.graphBound p f (B * (2 + M) * ‖w‖)) := by
  have hs := weightNonnegative b a ha
  have hB := zero_lt_one.trans_le h.bound
  constructor
  · intro w hw
    apply graphBound_of_displacementPowerCuts _ hs hp
    intro n hn
    have hb := (h.norms hy hf).1.trans
      (mul_le_mul_of_nonneg_left (powerExpansive hs hp hw) hB.le)
    exact (h.cutBounds hc ha hp hM ht hn hy hf).1.trans
      ((add_le_add (mul_le_mul_of_nonneg_left (displacementPowerCut_norm_le _ hs hp n hw)
        (by positivity)) (mul_le_mul_of_nonneg_left hb hM)).trans_eq (by ring))
  · intro w hw
    apply graphBound_of_displacementPowerCuts _ hs hp
    intro n hn
    have hb := (powerExpansive hs hp hw).trans (le_mul_of_one_le_left (norm_nonneg _) h.bound)
    exact (h.cutBounds hc ha hp hM ht hn hy hf).2.trans
      ((add_le_add (mul_le_mul_of_nonneg_left (displacementPowerCut_norm_le _ hs hp n hw)
        (by positivity)) (mul_le_mul_of_nonneg_left hb hM)).trans_eq (by ring))

end DiagonalComparison
end QG.Spectral
