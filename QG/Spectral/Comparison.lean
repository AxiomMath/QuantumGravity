import QG.Spectral.Compact
import QG.Spectral.FormInverse
import QG.Recognition.Uniform
import QG.ScalarModel.FitLaw

/-! Comparison through resolvents on a common carrier. For the oscillator,
the stored spectral measure describes the energy after subtraction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {T A : PartialOp H} {z : ℂ} {R S : Op H}

/-- For a symmetric operator the resolvent parameter at i has exactly
the Hilbert graph norm. -/
theorem normParameter (hs : T.IsFormalAdjoint T) {v w : H.E} (h : Graph T v w) :
    ‖w - Complex.I • v‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have he := symmetricPair hs h h
  have hi := congrArg Complex.im he
  rw [← inner_conj_symm (𝕜 := ℂ) v w, Complex.conj_im] at hi
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right,
    Complex.mul_re, Complex.I_re, Complex.I_im, norm_smul, Complex.norm_I]
  linarith

namespace InverseAt

/-- The resolvent error at any input is bounded by the graph residual. -/
theorem residual (h : InverseAt T z R) {v w : H.E} (hg : Graph T v w) (x : H.E) :
    dist (R x) v ≤ ‖R‖ * dist x (w - z • v) := by
  have hb := R.le_opNorm (x - (w - z • v))
  rwa [map_sub, (h v w).mp hg, ← dist_eq_norm, ← dist_eq_norm] at hb

/-- Resolvent comparison for perturbations defined on the first domain. -/
theorem normComparison (h : InverseAt A z R) (k : InverseAt T z S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ v w, Graph A v w → ∃ y, Graph T v y ∧ ‖w - y‖ ≤ δ * ‖w - z • v‖) :
    ‖S - R‖ ≤ ‖S‖ * δ := by
  refine (S - R).opNorm_le_bound (by positivity) fun x => ?_
  obtain ⟨y, hy, hb⟩ := hd _ _ (h.graph x)
  rw [add_sub_cancel_right, show x + z • R x - y = x - (y - z • R x) by abel,
    ← dist_eq_norm] at hb
  rw [sub_apply, ← dist_eq_norm, mul_assoc]
  exact (k.residual hy x).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- Explicit two-sided comparison of graph parameters for a relatively
small perturbation, also at a real coercive shift. -/
theorem parameterBounds (h : InverseAt A z R) (hd : A.domain = T.domain)
    {α : ℝ} (hb : ∀ x, ‖resolventDifference hd h x‖ ≤ α * ‖x‖)
    {v w y : H.E} (ha : Graph A v w) (ht : Graph T v y) :
    (1 - α) * ‖w - z • v‖ ≤ ‖y - z • v‖ ∧
    ‖y - z • v‖ ≤ (1 + α) * ‖w - z • v‖ := by
  have he := hb (w - z • v)
  rw [resolventDifference_apply] at he
  have hr := (h v w).mp ha
  have hg : Graph T (R (w - z • v)) y := hr.symm ▸ ht
  rw [graphValue hg _, hr, sub_add_cancel] at he
  have he' : ‖(y - z • v) - (w - z • v)‖ ≤ α * ‖w - z • v‖ := by
    rwa [sub_sub_sub_cancel_right]
  have hn := (abs_norm_sub_norm_le (y - z • v) (w - z • v)).trans he'
  constructor <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2]

variable {ι : Type*} {l : Filter ι} {Tᵢ : ι → PartialOp H} {Rᵢ : ι → Op H}

/-- Strong resolvent convergence at one shift is equivalent to recovery on
a graph core when the inverses are uniformly bounded. No common operator
domain for the approximants is required. -/
theorem strong_iff_core (h : InverseAt T z R) (hi : ∀ i, InverseAt (Tᵢ i) z (Rᵢ i))
    {M : ℝ} (hb : ∀ i, ‖Rᵢ i‖ ≤ M) {D : Set H.E} (hc : IsGraphCore T D) :
    (∀ v, Tendsto (fun i => Rᵢ i v) l (𝓝 (R v))) ↔
      ∀ x ∈ D, ∀ y, Graph T x y → ∃ u w : ι → H.E,
        (∀ᶠ i in l, Graph (Tᵢ i) (u i) (w i)) ∧ Tendsto u l (𝓝 x) ∧ Tendsto w l (𝓝 y) := by
  constructor
  · intro hl x _ y hg
    have ht := hl (y - z • x)
    rw [(h _ _).mp hg] at ht
    refine ⟨_, _, Eventually.of_forall fun i => (hi i).graph (y - z • x), ht, ?_⟩
    simpa only [sub_add_cancel] using (ht.const_smul z).const_add (y - z • x)
  · intro hl
    have hs : IsClosed {v | Tendsto (fun i => Rᵢ i v) l (𝓝 (R v))} := by
      apply Equicontinuous.isClosed_setOfPred_tendsto _ R.continuous
      exact (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal M)
        (fun i => (Rᵢ i).lipschitzWith.weaken (by
          change ‖Rᵢ i‖₊ ≤ _
          exact NNReal.coe_le_coe.mp ((hb i).trans (Real.le_coe_toNNReal M))))).equicontinuous
    intro x
    refine closure_minimal ?_ hs (((h.isGraphCore_iff_dense_preimage D).mp hc) x)
    · intro v hv
      obtain ⟨u, w, hg, hu, hw⟩ := hl _ hv _ (h.graph v)
      have hm := hw.sub (hu.const_smul z)
      rw [add_sub_cancel_right] at hm
      refine hu.congr_dist ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        (show Tendsto (fun i => M * dist v (w i - z • u i)) l (𝓝 0) from ?_)
      · filter_upwards [hg] with i hi'
        rw [dist_comm]
        exact ((hi i).residual hi' v).trans
          (mul_le_mul_of_nonneg_right (hb i) dist_nonneg)
      · simpa using ((tendsto_const_nhds (x := v)).dist hm).const_mul M

end InverseAt

/-- Push the energy PVM along addition of a scalar. -/
def addSpectrum (B : Spectrum H) (c : ℝ) : Spectrum H :=
  (marginal B (q := fun x => x + c) (measurable_id.add measurable_const)).spectral

theorem addSpectrumGraph (B : Spectrum H) (c : ℝ) (v w : H.E) :
    Graph (addSpectrum B c).operator v (w + c • v) ↔ Graph B.operator v w :=
  (marginalGraph B (q := fun x => x + c) (measurable_id.add measurable_const) freqMeas v _).trans
    (shiftGraph B c v w)

theorem addSpectrumDomain (B : Spectrum H) (c : ℝ) :
    (addSpectrum B c).operator.domain = B.operator.domain := by
  ext v
  rw [graphExists, graphExists]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w - c • v, (addSpectrumGraph B c v _).mp (by rwa [sub_add_cancel])⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (addSpectrumGraph B c v _).mpr hw⟩

theorem inverseAtI (B : Spectrum H) :
    InverseAt B.operator Complex.I (B.bounded (inverseShift id)) :=
  graphResolvent B continuous_id

theorem inverseAtI_norm (B : Spectrum H) : ‖B.bounded (inverseShift id)‖ ≤ 1 :=
  boundedNorm B (inverseBB continuous_id) zero_le_one (inverseBound id)

variable {hbar : ℝ} {g s : ℕ} (O : Oscillator H hbar g s)

theorem rawSpectrum : (addSpectrum O.dyn.energy O.bottom).operator = O.raw := by
  apply graphExt
  intro v w
  simpa only [sub_add_cancel] using
    (addSpectrumGraph O.dyn.energy O.bottom v (w - O.bottom • v)).trans
      (O.shifted v (w - O.bottom • v))

theorem rawSpectrumResolvent :
    (addSpectrum O.dyn.energy O.bottom).bounded (inverseShift id) = ScalarModel.resolvent O :=
  marginalBounded O.dyn.energy _ (inverseBB continuous_id)

theorem oscillatorInverse : InverseAt O.raw Complex.I (ScalarModel.resolvent O) := by
  rw [← rawSpectrum, ← rawSpectrumResolvent]
  exact inverseAtI _

theorem oscillatorCompact (h : InverseAt O.raw z R) (hc : IsCompactOperator R) :
    IsCompactOperator (ScalarModel.resolvent O) :=
  h.compact (oscillatorInverse O) hc

/-- Convergence of the unsubtracted inverses and of the bottom energies
gives convergence for the actual shifted dynamics. -/
theorem subtractedStrong {ι : Type*} {l : Filter ι} {Oᵢ : ι → Oscillator H hbar g s}
    (hr : ∀ v, Tendsto (fun i => ScalarModel.resolvent (Oᵢ i) v) l (𝓝 (ScalarModel.resolvent O v)))
    (hb : Tendsto (fun i => (Oᵢ i).bottom) l (𝓝 O.bottom)) (x : H.E) :
    Tendsto (fun i => (Oᵢ i).dyn.energy.bounded (inverseShift id) x) l
      (𝓝 (O.dyn.energy.bounded (inverseShift id) x)) := by
  let v := O.dyn.energy.bounded (inverseShift id) x
  let w := x + Complex.I • v + O.bottom • v
  let a := w - Complex.I • v
  let u i := ScalarModel.resolvent (Oᵢ i) a
  have hg : Graph O.raw v w := (O.shifted _ _).mp ((inverseAtI O.dyn.energy).graph x)
  have hu : Tendsto u l (𝓝 v) := ((oscillatorInverse O _ _).mp hg) ▸ hr a
  let y i := a + Complex.I • u i - (Oᵢ i).bottom • u i
  have hgy (i) : Graph (Oᵢ i).dyn.energy.operator (u i) (y i) := by
    apply ((Oᵢ i).shifted _ _).mpr
    rw [show y i + (Oᵢ i).bottom • u i = _ from sub_add_cancel _ _]
    exact (oscillatorInverse (Oᵢ i)).graph a
  have ht := (((hu.const_smul Complex.I).const_add a).sub (hb.smul hu)).sub
    (hu.const_smul Complex.I)
  rw [show a + Complex.I • v - O.bottom • v - Complex.I • v = x by simp [a, w]] at ht
  refine hu.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => dist x (y i - Complex.I • u i)) l (𝓝 0) from ?_)
  · intro i
    rw [dist_comm]
    exact ((inverseAtI _).residual (hgy i) x).trans
      (mul_le_of_le_one_left dist_nonneg (inverseAtI_norm _))
  · simpa only [dist_self] using (tendsto_const_nhds (x := x)).dist ht

end QG.Spectral
