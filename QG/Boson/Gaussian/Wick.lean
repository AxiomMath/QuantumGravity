import QG.Boson.Gaussian.Representation
import QG.Boson.Cut

/-! Real Wick polynomials on one probability space. The limit in
Gaussian L² has the full second moment including the centred quadratic,
linear and deterministic terms. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace QG.Boson
open ScalarModel Recognition Gaussian

namespace Gaussian

variable (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ)

def wickVector (n : ℕ) : Lp ℝ 2 law :=
  ((wickPoly_mem _ _ _ (n := n) : MemLp (wickPrefix B u r n) 2 (gaussLaw 0)).comp_measurePreserving
    (preserving n)).toLp _

theorem wickVector_ae (n : ℕ) :
    ⇑(wickVector B u r n) =ᵐ[law] wickPrefix B u r n ∘ coords n := MemLp.coeFn_toLp _

private theorem norm_ae {n : ℕ} (v : Lp ℝ 2 law) {p : (Fin n → ℝ) → ℝ}
    (hp : Measurable p) (hv : ⇑v =ᵐ[law] p ∘ coords n) :
    ‖v‖^2 = ∫ x, (p x)^2 ∂gaussLaw 0 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_coords (f := fun x => (p x)^2) (hp.pow_const 2).aestronglyMeasurable]
  refine integral_congr_ae (hv.mono fun x hx => ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
  rfl

private theorem measurable_prefix (n : ℕ) : Measurable (wickPrefix B u r n) := by
  unfold wickPrefix wickPoly wickLinear wickQuad
  fun_prop

theorem wickVector_limit (hs : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2))
    (hu : Summable (fun i => u i ^ 2)) :
    ∃ w : Lp ℝ 2 law, Tendsto (wickVector B u r) atTop (𝓝 w) ∧
      ‖w‖^2 = 2 * (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) + (∑' i, u i ^ 2) + r^2 := by
  have hc : CauchySeq (wickVector B u r) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := wickPrefix_cauchy B u r hs hB hu (ε^2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    have hm := (measurable_prefix B u r n).sub
      ((measurable_prefix B u r N).comp (initial_preserving hn).measurable)
    rw [norm_ae _ hm]
    · exact hN N le_rfl n hn
    filter_upwards [Lp.coeFn_sub (wickVector B u r n) (wickVector B u r N),
      wickVector_ae B u r n,wickVector_ae B u r N] with x hx h1 h2
    rw [hx,Pi.sub_apply,h1,h2]
    rfl
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w,hw,tendsto_nhds_unique (hw.norm.pow 2) ?_⟩
  exact (wickPrefix_moment B u r hs hB hu).congr fun n =>
    (norm_ae _ (measurable_prefix B u r n) (wickVector_ae B u r n)).symm

end Gaussian

namespace WickForm
variable (P : WickForm) (b : WhiteBasis)

def random : Lp ℝ 2 law :=
  (wickVector_limit (P.matrix b) (P.linear b) P.r (fun _ _ => P.symm _ _) (P.hs b)
    (linear_square P.L b).1).choose

theorem random_limit :
    Tendsto (wickVector (P.matrix b) (P.linear b) P.r) atTop (𝓝 (P.random b)) ∧
    ‖P.random b‖ ^ 2 = 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) +
      (∑' i, P.linear b i ^ 2) + P.r^2 :=
  (wickVector_limit (P.matrix b) (P.linear b) P.r (fun _ _ => P.symm _ _) (P.hs b)
    (linear_square P.L b).1).choose_spec

theorem gaussian_action {H : Hilbert} (S : Sectors H) (t : ℝ) (v : H.E) :
    ∀ᵐ x ∂law, S.gaussian b (P.action S b t v) x =
      Recognition.wave t (P.random b x) * S.gaussian b v x := by
  obtain ⟨m,hm,hmx⟩ := (tendstoInMeasure_of_tendsto_Lp (P.random_limit b).1).exists_seq_tendsto_ae
  have hl := ((S.gaussian b).continuous.tendsto _).comp ((P.tendsto S b t v).comp hm.tendsto_atTop)
  obtain ⟨n,hn,hnx⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂law, ∀ k : ℕ,
      S.gaussian b (P.step S b t k v) x =
        Recognition.wave t (wickVector (P.matrix b) (P.linear b) P.r k x) * S.gaussian b v x := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [S.gaussian_bounded b (bb_comp (waveBB t) (P.measurable b k)) v,
      wickVector_ae (P.matrix b) (P.linear b) P.r k] with x hx hq
    rw [hq]
    exact hx
  filter_upwards [hmx,hnx,he] with x hx hy hz
  have hc : Continuous (Recognition.wave t) := by unfold Recognition.wave; fun_prop
  exact tendsto_nhds_unique (hy.congr fun i => hz _) (((hc.tendsto _).comp
    (hx.comp hn.tendsto_atTop)).mul_const _)

end WickForm

namespace Shear
variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

/-- The literal random polynomials approximate the phase variable in L². -/
theorem gaussian_difference (z : Label) :
    let P := a.form (shift (amplitude c.hbar z))
    ∃ v : ℕ → Lp ℝ 2 law, Tendsto v atTop (𝓝 (P.random b)) ∧
      ∀ n, ∀ᵐ x ∂law, v n x = wickDifference c a.cut (frame b) z (coords n x) := by
  intro P
  refine ⟨_,(P.random_limit b).1,fun n => ?_⟩
  filter_upwards [wickVector_ae (P.matrix b) (P.linear b) P.r n] with x hx
  rw [a.wickDifference_eq, hx]
  rfl

theorem gaussian_twist (z : Label) (v : H.E) :
    let P := a.form (shift (amplitude c.hbar z))
    ∀ᵐ x ∂law, S.gaussian b (((S.fock c.hbar).D (amplitude c.hbar z)).symm
      (((a.cutField S b).W z) v)) x = forward c.hbar 1 (P.random b x) * S.gaussian b v x := by
  intro P
  change ∀ᵐ x ∂law, S.gaussian b ((S.displacement _).symm
    (S.displacement (amplitude c.hbar z) (P.action S b (-1 / c.hbar) v))) x = _
  have he : Recognition.wave (-1 / c.hbar) = forward c.hbar 1 := by
    rw [waveForward c.quantum, neg_div, neg_neg, div_mul_cancel₀ _ c.quantum.ne']
  simp only [LinearIsometryEquiv.symm_apply_apply, ← he]
  exact P.gaussian_action b S _ v

end Shear

end QG.Boson
