import QG.Scalar.Laboratory.Paths.PathResidual
import QG.Spectral.Calculus
import QG.Witness.Frames
import QG.Witness.SpectralStock

/-! The centered ADM graph condition as an energy second moment. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory.PathEnergyGraph
open QG.ScalarModel QG.ScalarModel.Paths QG.Recognition QG.Spectral QG.Witness
open QG.Scalar.Laboratory.PathComparison QG.Scalar.Laboratory.PathResidual

private theorem centeredGraph {H : Hilbert} (B : Spectrum H) (a : ℝ) (u v : H.E) :
    Graph (B.mult fun e => ((e - a : ℝ) : ℂ)) u (v - a • u) ↔
      Graph B.operator u v := by
  simpa only [sub_eq_add_neg, neg_smul] using shiftGraph B (-a) u v

/-- The finite centered second moment of the energy law gives exactly the
applied RMS estimate on the state, including graph membership for every vector
of its density decomposition. -/
theorem appliesRms_iff_secondMoment {H : Hilbert} (ρ : State H) (B : Spectrum H)
    (a δ : ℝ) :
    appliesRms ρ B.operator a δ ↔
      (∫⁻ e, ENNReal.ofReal ((e - a) ^ 2) ∂stateLaw ρ B) ≤ ENNReal.ofReal (δ ^ 2) := by
  let f : ℝ → ℂ := fun e => ((e - a : ℝ) : ℂ)
  have hf : Measurable f := by unfold f; fun_prop
  have hsquare (e : ℝ) : ‖f e‖ ^ 2 = (e - a) ^ 2 := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hintegral {u z : H.E} (hg : Graph (B.mult f) u z) :
      (∫⁻ e, ENNReal.ofReal ((e - a) ^ 2) ∂B.law u) = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [graphNorm B hf hg,
      ofReal_integral_eq_lintegral_ofReal ((B.domain f hf u).mp hg.choose)
        (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [hsquare]
  rw [stateLaw, lintegral_sum_measure]
  constructor
  · rintro ⟨v, hv, hbound⟩
    simpa only [fun n => hintegral ((centeredGraph B a (ρ.vec n) (v n)).mpr (hv n))]
      using hbound
  · intro hbound
    have hgraph (n : ℕ) : ∃ z, Graph (B.mult f) (ρ.vec n) z := by
      apply graphExists.mp
      apply (B.domain f hf (ρ.vec n)).mpr
      have hn : (∫⁻ e, ENNReal.ofReal ((e - a) ^ 2) ∂B.law (ρ.vec n)) < ⊤ :=
        ((ENNReal.le_tsum n).trans hbound).trans_lt ENNReal.ofReal_lt_top
      refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
      simpa only [Real.enorm_of_nonneg (sq_nonneg _), hsquare] using hn
    choose z hz using hgraph
    let v := fun n => z n + a • ρ.vec n
    have hv (n : ℕ) : v n - a • ρ.vec n = z n := add_sub_cancel_right _ _
    refine ⟨v, fun n => (centeredGraph B a (ρ.vec n) (v n)).mp ?_, ?_⟩
    · rw [hv]
      exact hz n
    · simpa only [hv, ← fun n => hintegral (hz n)] using hbound

/-- The energy-law criterion for the actual noiseless loaded marginal. -/
theorem noiselessGraph_iff_secondMoment {c : Constants} {x : Realized c}
    (w : Field x) (l : Paths.Layout) (r L : ℝ) (ρ : State x.H) (i : Path) (δ : ℝ) :
    NoiselessGraph w l r L ρ i δ ↔
      (∫⁻ e, ENNReal.ofReal ((e - L * energy x l r i) ^ 2)
        ∂stateLaw (loaded w l r L ρ i) x.D.energy) ≤ ENNReal.ofReal ((L * δ) ^ 2) :=
  appliesRms_iff_secondMoment _ _ _ _

/-- The same criterion in units of energy divided by the positive load scale. -/
theorem noiselessGraph_iff_normalized_secondMoment {c : Constants} {x : Realized c}
    (w : Field x) (l : Paths.Layout) (r L : ℝ) (ρ : State x.H) (i : Path) (δ : ℝ)
    (hL : 0 < L) :
    NoiselessGraph w l r L ρ i δ ↔
      (∫⁻ e, ENNReal.ofReal ((e / L - energy x l r i) ^ 2)
        ∂stateLaw (loaded w l r L ρ i) x.D.energy) ≤ ENNReal.ofReal (δ ^ 2) := by
  let E := energy x l r i
  have hscale (e : ℝ) : e - L * E = L * (e / L - E) := by
    rw [mul_sub, mul_div_cancel₀ _ hL.ne']
  rw [noiselessGraph_iff_secondMoment]
  change (∫⁻ e, ENNReal.ofReal ((e - L * E) ^ 2) ∂_) ≤ _ ↔
    (∫⁻ e, ENNReal.ofReal ((e / L - E) ^ 2) ∂_) ≤ _
  simp_rw [hscale, mul_pow, ENNReal.ofReal_mul (sq_nonneg L)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hL 2)).ne'
      ENNReal.ofReal_ne_top]

private theorem lintegral_le_iff_truncated_reads {H : Hilbert} (ρ : State H) (B : Spectrum H)
    {q : ℝ → ℝ} (hq : Measurable q) (hq₀ : ∀ e, 0 ≤ q e) {C : ℝ} (hC : 0 ≤ C) :
    (∫⁻ e, ENNReal.ofReal (q e) ∂stateLaw ρ B) ≤ ENNReal.ofReal C ↔
      ∀ n : ℕ, (ρ.read (B.bounded (cost (n : ℝ) ∘ q))).re ≤ C := by
  let μ := stateLaw ρ B
  let f (n : ℕ) (e : ℝ) := ENNReal.ofReal (clip (n : ℝ) (q e))
  have hread (n : ℕ) :
      ENNReal.ofReal (ρ.read (B.bounded (cost (n : ℝ) ∘ q))).re = ∫⁻ e, f n e ∂μ := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hi : Integrable (clip (n : ℝ) ∘ q) μ := by
      apply Integrable.of_bound (C := (n : ℝ))
      · have hm : Measurable (clip (n : ℝ) ∘ q) := by unfold clip; fun_prop
        exact hm.aestronglyMeasurable
      · exact ae_of_all _ fun e => by
          rw [Function.comp_apply, Real.norm_of_nonneg (clipNonneg _ _)]
          exact clipLe hn _
    rw [readSpectral _ _ (QG.Boson.bb_comp (costBB hn) hq)]
    simp only [cost, Function.comp_def, integral_complex_ofReal, Complex.ofReal_re]
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => clipNonneg _ _)
  have hs : (∫⁻ e, ENNReal.ofReal (q e) ∂μ) = ⨆ n, ∫⁻ e, f n e ∂μ := by
    have hm (n : ℕ) : Measurable (f n) := by unfold f clip; fun_prop
    have ho : Monotone f := fun _ _ h e =>
      ENNReal.ofReal_le_ofReal (max_le_max le_rfl (min_le_min le_rfl (Nat.cast_le.mpr h)))
    rw [← lintegral_iSup hm ho]
    congr 1
    funext e
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (clipLtId (hq₀ e) _))
    obtain ⟨n, hn⟩ := exists_nat_gt (q e)
    apply le_iSup_of_le n
    change _ ≤ ENNReal.ofReal (clip (n : ℝ) (q e))
    rw [clipEq (hq₀ e) hn.le]
  simp_rw [← ENNReal.ofReal_le_ofReal_iff hC, hread]
  rw [hs, iSup_le_iff]

/-- Truncated centered energy-square tests determine the full second moment.
A single bound over all truncations is equivalent to the applied graph estimate. -/
theorem appliesRms_iff_truncated_reads {H : Hilbert} (ρ : State H) (B : Spectrum H)
    (a δ : ℝ) :
    appliesRms ρ B.operator a δ ↔
      ∀ n : ℕ, (ρ.read (B.bounded (cost (n : ℝ) ∘ fun e => (e - a) ^ 2))).re ≤ δ ^ 2 := by
  rw [appliesRms_iff_secondMoment]
  exact lintegral_le_iff_truncated_reads ρ B (by fun_prop) (fun _ => sq_nonneg _) (sq_nonneg _)

/-- The normalized tests can be supplied on the joint reset blank by pulling
back the physical spectral reading through the load and the field port. -/
theorem noiselessGraph_iff_reset_reads {c : Constants} {x : Realized c}
    {w : Field x} {l : Paths.Layout} {r L : ℝ} {R : Paths.Reset l r c}
    (s : Canonical.Paths.Stored w R L) {ρ : State x.H} (hρ : Reduced s.J.left.pull s.blank ρ)
    (hL : 0 < L) (i : Path) (δ : ℝ) :
    NoiselessGraph w l r L ρ i δ ↔
      ∀ n : ℕ, (s.blank.read (s.J.left.pull (pullOp (load w l r L 0 i)
        (x.D.energy.bounded (cost (n : ℝ) ∘ fun e => (e / L - energy x l r i) ^ 2))))).re ≤
        δ ^ 2 := by
  rw [noiselessGraph_iff_normalized_secondMoment _ _ _ _ _ _ _ hL,
    lintegral_le_iff_truncated_reads _ _ (by fun_prop) (fun _ => sq_nonneg _) (sq_nonneg _)]
  have hread (T : Op x.H) : (loaded w l r L ρ i).read T =
      s.blank.read (s.J.left.pull (pullOp (load w l r L 0 i) T)) :=
    (pushed (load w l r L 0 i) ρ T).trans (hρ _)
  simp only [hread]


end QG.Scalar.Laboratory.PathEnergyGraph
