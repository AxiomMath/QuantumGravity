import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Boson.PhaseGroup.Limit

/-! The two-sided unitary limit of finite occupation compressions follows
from generator-difference prices on the compressed evolution's columns. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE

variable {H : Hilbert}

private theorem strongly_continuous_apply {A : ℝ → Op H}
    (hc : ∀ v, Continuous (fun t => A t v))
    (hB : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    {v : ℝ → H.E} (hv : Continuous v) :
    Continuous (fun t => A t (v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨M,hM⟩ := hB (t-1) (t+1)
  have hbound : ∀ᶠ s in 𝓝 t, ‖A s‖ ≤ (M : ℝ) :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Icc (t-1) (t+1) from
      Icc_mem_nhds (by linarith) (by linarith)).mono hM
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have ha := (hv.continuousAt (x := t)).tendsto.sub_const (v t) |>.norm |>.const_mul (M : ℝ)
  rw [sub_self,norm_zero,mul_zero] at ha
  have hb := tendsto_iff_dist_tendsto_zero.mp ((hc (v t)).continuousAt (x := t)).tendsto
  have hd := ha.add hb
  rw [zero_add] at hd
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [hbound] with s hs
  calc
    _ ≤ dist (A s (v s)) (A s (v t)) + dist (A s (v t)) (A t (v t)) := dist_triangle ..
    _ ≤ (M : ℝ) * ‖v s - v t‖ + dist (A s (v t)) (A t (v t)) := by
      rw [dist_eq_norm (A s (v s)), ← map_sub]
      exact add_le_add_left (((A s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) _

/-- The signed two-date evolution of a bounded skew compression. -/
def strongCutEvolution (A : ℝ → Op H)
    (hA : ∀ t, (A t).adjoint = -A t) (hc : ∀ v, Continuous (fun t => A t v))
    (hB : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (r t : ℝ) : Unitary H H :=
  (exists_strongUnitaryEvolution A hA hc hB r).choose t

theorem strongCutEvolution_at (A : ℝ → Op H)
    (hA : ∀ t, (A t).adjoint = -A t) (hc : ∀ v, Continuous (fun t => A t v))
    (hB : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (r : ℝ) (v : H.E) :
    strongCutEvolution A hA hc hB r r v = v :=
  (exists_strongUnitaryEvolution A hA hc hB r).choose_spec.1 v

theorem strongCutEvolution_deriv (A : ℝ → Op H)
    (hA : ∀ t, (A t).adjoint = -A t) (hc : ∀ v, Continuous (fun t => A t v))
    (hB : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (r t : ℝ) (v : H.E) :
    HasDerivAt (fun s => strongCutEvolution A hA hc hB r s v)
      (A t (strongCutEvolution A hA hc hB r t v)) t :=
  (exists_strongUnitaryEvolution A hA hc hB r).choose_spec.2 t v

theorem strongCutEvolution_comp (A : ℝ → Op H)
    (hA : ∀ t, (A t).adjoint = -A t) (hc : ∀ v, Continuous (fun t => A t v))
    (hB : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (r s t : ℝ) (v : H.E) :
    strongCutEvolution A hA hc hB s t (strongCutEvolution A hA hc hB r s v) =
      strongCutEvolution A hA hc hB r t v := by
  have hd := skewODE_unique hA
    (fun q => strongCutEvolution_deriv A hA hc hB s q (strongCutEvolution A hA hc hB r s v))
    (fun q => strongCutEvolution_deriv A hA hc hB r q v) (r := s)
    (strongCutEvolution_at A hA hc hB s _)
  exact congrFun hd t

set_option maxHeartbeats 1600000 in
/-- A Cauchy generator-difference price on the finite evolutions of a
total core suffices to construct the limiting two-date unitary on the
whole Hilbert space. The same price controls the forward and reverse
cuts, with no estimate required on the full bounded generator norms
uniformly in the cutoff. -/
theorem exists_strongGalerkin {ι : Type} {x : ι → H.E} (hx : Total x)
    (A : ℕ → ℝ → Op H) (hA : ∀ n t, (A n t).adjoint = -A n t)
    (hc : ∀ n v, Continuous (fun t => A n t v))
    (hB : ∀ n (a b : ℝ), ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A n t‖ ≤ M)
    (hTail : ∀ i (r t : ℝ) ε, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ n, ∀ s ∈ uIcc r t,
      ‖A n s (strongCutEvolution (A n) (hA n) (hc n) (hB n) r s (x i)) -
        A m s (strongCutEvolution (A n) (hA n) (hc n) (hB n) r s (x i))‖ ≤ ε) :
    ∃ U : ℝ → ℝ → Unitary H H,
      (∀ r t v, Tendsto (fun n => strongCutEvolution (A n) (hA n) (hc n) (hB n) r t v)
        atTop (𝓝 (U r t v))) ∧
      (∀ r v, U r r v = v) ∧ ∀ r s t v, U s t (U r s v) = U r t v := by
  let V n := strongCutEvolution (A n) (hA n) (hc n) (hB n)
  have hDer (n : ℕ) (r t : ℝ) (v : H.E) :
      HasDerivAt (fun s => V n r s v) (A n t (V n r t v)) t :=
    strongCutEvolution_deriv (A n) (hA n) (hc n) (hB n) r t v
  have hF (r t : ℝ) (i : ι) : CauchySeq (fun n => V n r t (x i)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ := ε / (1 + |t-r|)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := hTail i r t δ hδ
    have hOrdered (n : ℕ) (hn : N ≤ n) (m : ℕ) (hm : n ≤ m) :
        dist (V n r t (x i)) (V m r t (x i)) < ε := by
      have hv : Continuous (fun s => V n r s (x i)) :=
        continuous_iff_continuousAt.mpr fun s => (hDer n r s (x i)).continuousAt
      have hR := (strongly_continuous_apply (hc n) (hB n) hv).sub
        (strongly_continuous_apply (hc m) (hB m) hv)
      rw [dist_eq_norm]
      have hinit : V m r r (x i) = V n r r (x i) :=
        (strongCutEvolution_at (A m) (hA m) (hc m) (hB m) r (x i)).trans
          (strongCutEvolution_at (A n) (hA n) (hc n) (hB n) r (x i)).symm
      have hle := norm_strong_unitary_comparison r t (x i) δ
        (hDer m r) (hDer n r) hinit hR.continuousOn (hN n hn m hm)
      exact hle.trans_lt (by
        calc
          δ * |t-r| < δ * (1+|t-r|) := mul_lt_mul_of_pos_left (by linarith) hδ
          _ = ε := div_mul_cancel₀ _ (by positivity))
    exact ⟨N, fun m hm n hn => (le_total m n).elim (hOrdered m hm n)
      (fun h => by rw [dist_comm]; exact hOrdered n hn m h)⟩
  have hInv (n : ℕ) (r t : ℝ) (v : H.E) : (V n r t).symm v = V n t r v := by
    apply (V n r t).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ((strongCutEvolution_comp (A n) (hA n) (hc n) (hB n) t r t v).trans
      (strongCutEvolution_at (A n) (hA n) (hc n) (hB n) t v)).symm
  have hBack (r t : ℝ) (i : ι) : CauchySeq (fun n => (V n r t).symm (x i)) := by
    simpa only [hInv] using hF t r i
  choose U hU using fun r t => unitary_limit (x := x) hx (fun n => V n r t) (hF r t) (hBack r t)
  refine ⟨U,hU,?_,?_⟩
  · intro r v
    exact tendsto_nhds_unique (hU r r v)
      (tendsto_const_nhds.congr fun n => (strongCutEvolution_at (A n) (hA n) (hc n) (hB n) r v).symm)
  · intro r s t v
    have h := unitary_tendsto_apply (hU s t) (hU r s v)
    apply tendsto_nhds_unique (f := fun n => V n r t v) _ (hU r t v)
    exact h.congr fun n => strongCutEvolution_comp (A n) (hA n) (hc n) (hB n) r s t v

end QG.Scalar.Fields
