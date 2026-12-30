import QG.Boson.RealFrame.Space
import Mathlib.SetTheory.Cardinal.SchroederBernstein

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate Function InnerProductSpace

namespace QG.Boson
open ScalarModel

private def scalarShell (n : ℕ) : Set Space3 :=
  {k | (n : ℝ) < ‖k‖ ∧ ‖k‖ < (n : ℝ) + 1}

private theorem scalarShell_open (n : ℕ) : IsOpen (scalarShell n) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

private theorem scalarShell_pos (n : ℕ) : 0 < volume (scalarShell n) := by
  apply (scalarShell_open n).measure_pos (volume : Measure Space3)
  refine ⟨((n : ℝ) + 1 / 2) • axis 0, ?_⟩
  have hn : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
  have hnorm : ‖axis 0‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Axis => ℝ) 0 1‖ = 1
    rw [PiLp.norm_single, norm_one]
  change (n : ℝ) < ‖((n : ℝ) + 1 / 2) • axis 0‖ ∧
    ‖((n : ℝ) + 1 / 2) • axis 0‖ < (n : ℝ) + 1
  rw [norm_smul, Real.norm_of_nonneg hn, hnorm, mul_one]
  constructor <;> linarith

private theorem scalarShell_fin (n : ℕ) : volume (scalarShell n) ≠ ⊤ := by
  have hh : scalarShell n ⊆ Metric.ball (0 : Space3) ((n : ℝ) + 1) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    exact hk.2
  exact ((measure_mono hh).trans_lt measure_ball_lt_top).ne

private theorem scalarShell_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (scalarShell i) (scalarShell j) := by
  apply Set.disjoint_left.mpr
  intro k hi hj
  change (i : ℝ) < ‖k‖ ∧ ‖k‖ < (i : ℝ) + 1 at hi
  change (j : ℝ) < ‖k‖ ∧ ‖k‖ < (j : ℝ) + 1 at hj
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [hi.2, hj.1]
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [hj.2, hi.1]

private def shellAmp (n : ℕ) : Amp :=
  fun k a => if a = sc then (scalarShell n).indicator (fun _ => (1 : ℂ)) k else 0

private theorem shellAmp_scalar_mem (n : ℕ) {k : Space3} (hk : k ∈ scalarShell n) :
    shellAmp n k sc = 1 := by
  simp [shellAmp, Set.indicator_of_mem hk]

private theorem shellAmp_zero (n : ℕ) {k : Space3} (hk : k ∉ scalarShell n) :
    shellAmp n k = 0 := by
  funext a
  simp [shellAmp, Set.indicator_of_notMem hk]

private theorem shellAmp_real (n : ℕ) : RealSection (shellAmp n) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a
    by_cases ha : a = sc
    · simp only [shellAmp, ite_eq_left ha]
      exact memLp_indicator_const 2 (scalarShell_open n).measurableSet.nullMeasurableSet (1 : ℂ)
        (Or.inr (scalarShell_fin n))
    · simp [shellAmp, ha]
  · exact Eventually.of_forall fun k => by simp [Screen, shellAmp, tt, sc]
  · refine Eventually.of_forall fun k => ?_
    have hm : -k ∈ scalarShell n ↔ k ∈ scalarShell n := by simp [scalarShell]
    by_cases hk : k ∈ scalarShell n
    · funext a
      by_cases ha : a = sc <;>
        simp [realMate, shellAmp, Set.indicator_of_mem hk, Set.indicator_of_mem (hm.mpr hk), ha]
    · rw [shellAmp_zero _ hk]
      funext a
      simp [realMate, shellAmp_zero n (fun h => hk (hm.mp h))]

private theorem shellAmp_pair {i j : ℕ} (hij : i ≠ j) : pairAmp (shellAmp i) (shellAmp j) = 0 := by
  rw [pairAmp, ← integral_zero (α := Space3) (G := ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change (∑ a, conj (shellAmp i k a) * shellAmp j k a) = 0
  by_cases hk : k ∈ scalarShell i
  · rw [shellAmp_zero j (fun h => Set.disjoint_left.mp (scalarShell_disjoint hij) hk h)]
    simp
  · rw [shellAmp_zero i hk]
    simp

private def shellElt (n : ℕ) : realFrameSpace := realFrameOfAmp (shellAmp n) (shellAmp_real n)

private theorem shellElt_ne_zero (n : ℕ) : shellElt n ≠ 0 := by
  intro h
  have hv : frameRep (shellElt n) =ᵐ[volume] 0 := by
    rw [h]
    exact realFrame_rep_zero
  have hz := (realFrameOfAmp_rep (shellAmp n) (shellAmp_real n)).symm.trans hv
  have hnull : ∀ᵐ k ∂volume, k ∉ scalarShell n := by
    filter_upwards [hz] with k hk
    intro hm
    have hc := congrFun hk sc
    rw [shellAmp_scalar_mem n hm] at hc
    exact one_ne_zero hc
  have hh := ae_iff.mp hnull
  exact (scalarShell_pos n).ne' (by simpa using hh)

private theorem shellElt_linearIndependent : LinearIndependent ℝ shellElt := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero shellElt_ne_zero
  intro i j hij
  rw [realFrame_inner_rep]
  simp only [shellElt]
  rw [realFrame_pair_congr
      (realFrameOfAmp_rep (shellAmp i) (shellAmp_real i))
      (realFrameOfAmp_rep (shellAmp j) (shellAmp_real j)), shellAmp_pair hij, Complex.zero_re]

private theorem hilbertFrame_countable {ι : Type*} (b : HilbertBasis ι ℝ realFrameSpace) :
    Countable ι := by
  let B (i : ι) := Metric.ball (b i) (1 / 2 : ℝ)
  have hdisj : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hi : ⟪b i, b j⟫_ℝ = 0 := by
      rw [(orthonormal_iff_ite.mp b.orthonormal) i j, ite_eq_right hij]
    have hs : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, hi]
      norm_num
    nlinarith [norm_nonneg (b i - b j)]
  exact hdisj.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

private theorem hilbertFrame_infinite {ι : Type*} (b : HilbertBasis ι ℝ realFrameSpace) :
    Infinite ι := by
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.Finite ℝ realFrameSpace := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  exact Module.Finite.not_linearIndependent_of_infinite shellElt shellElt_linearIndependent

private theorem hilbertFrame_index {ι : Type*} (b : HilbertBasis ι ℝ realFrameSpace) :
    Nonempty (ℕ ≃ ι) := by
  let : Countable ι := hilbertFrame_countable b
  let : Infinite ι := hilbertFrame_infinite b
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  exact Function.Embedding.antisymm (Infinite.natEmbedding ι) ⟨g, hg⟩

abbrev WhiteBasis := HilbertBasis ℕ ℝ realFrameSpace

theorem white_basis_exists : Nonempty WhiteBasis := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := realFrameSpace)
  obtain ⟨r⟩ := hilbertFrame_index b
  refine ⟨HilbertBasis.mk (b.orthonormal.comp r r.injective) ?_⟩
  rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, b.dense_span]

def whiteBasis : WhiteBasis := Classical.choice white_basis_exists

def frame (b : WhiteBasis) (i : ℕ) : Amp := frameRep (b i)

theorem frame_real (b : WhiteBasis) : RealFrame (frame b) := by
  refine ⟨fun i => frameRep_real (b i), ?_, ?_⟩
  · intro i j
    rw [frame, frame, realFrame_pair_rep, (orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases h : i = j <;> simp [h]
  · intro f hf hp
    let v := realFrameOfAmp f hf
    have hv : b.repr v = 0 := by
      ext j
      change b.repr v j = 0
      rw [b.repr_apply_apply, realFrame_inner_rep,
        realFrame_pair_congr Filter.EventuallyEq.rfl (realFrameOfAmp_rep f hf)]
      exact congrArg Complex.re (hp j)
    have hz : v = 0 := b.repr.injective (by simpa only [map_zero] using hv)
    refine (realFrameOfAmp_rep f hf).symm.trans ?_
    change frameRep (v : RealFrameAmbient) =ᵐ[volume] 0
    rw [hz]
    exact realFrame_rep_zero

theorem real_frame_exists : ∃ e : ℕ → Amp, RealFrame e := ⟨_, frame_real whiteBasis⟩

end QG.Boson
