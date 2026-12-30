import QG.ScalarModel.BlackHoles.SpatialGuard
import QG.Scalar.Fields.Occupation.SmoothMask
import QG.Recognition.Transfer
import QG.Spectral.Calculus
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The positive contraction obtained by summing the spatial windows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexOrder InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel BH Recognition QG.Spectral

variable {H : Hilbert}

theorem bounded_commutes_of_events (A : Spectrum H) (D : Op H)
    (hD : ∀ E, MeasurableSet E → Commute D (A.P E)) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute D (A.bounded f) := by
  apply ContinuousLinearMap.ext
  intro v
  change D (A.bounded f v) = A.bounded f (D v)
  let := A.finite v
  let := A.finite (D v)
  let h : Represents (fromSpectral A).action v (A.law v) := (fromSpectral A).repr v
  let k : Represents (fromSpectral A).action (D v) (A.law (D v)) := (fromSpectral A).repr (D v)
  rw [boundedEval A hf, boundedEval A hf]
  change D (h.vec f) = k.vec f
  apply (indicators ℝ).induction (A.law v + A.law (D v)) (fun g => D (h.vec g) = k.vec g)
  · intro E
    have he : D (A.bounded (ind E.val) v) = A.bounded (ind E.val) (D v) := by
      rw [boundedInd A E.property]
      exact DFunLike.congr_fun (hD E.val E.property).eq v
    rw [boundedEval A (indBB E.property), boundedEval A (indBB E.property)] at he
    exact he
  · simp [Represents.vec]
  · intro f g hf hg ef eg
    rw [h.add (bbLp _ hf) (bbLp _ hg), k.add (bbLp _ hf) (bbLp _ hg), map_add, ef, eg]
  · intro d f hf ef
    rw [h.smul d (bbLp _ hf), k.smul d (bbLp _ hf), map_smul, ef]
  intro u bu eu hu
  have h₁ := sqMulLimit (Measure.le_add_right (μ := A.law v) le_rfl) bu hf bbOne hu
  have h₂ := sqMulLimit (Measure.le_add_left (μ := A.law (D v)) le_rfl) bu hf bbOne hu
  simp only [mul_one] at h₁ h₂
  exact tendsto_nhds_unique
    (((D.continuous.comp h.iso.continuous).tendsto _ |>.comp h₁).congr eu)
    ((k.iso.continuous.tendsto _).comp h₂)

private theorem bounded_commute (A B : Spectrum H)
    (h : ∀ E, MeasurableSet E → ∀ F, MeasurableSet F → Commute (A.P E) (B.P F))
    {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    Commute (A.bounded f) (B.bounded g) :=
  bounded_commutes_of_events B _ (fun F hF =>
    (bounded_commutes_of_events A _ (fun E hE => (h E hE F hF).symm) hf).symm) hg

private theorem spectralBounded_zero (A : Spectrum H) : A.bounded 0 = 0 :=
  norm_le_zero_iff.mp (boundedNorm A (bbConst (0 : ℂ)) le_rfl (fun _ => by simp))

private theorem spectralBounded_add (A : Spectrum H) {f g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    A.bounded (f + g) = A.bounded f + A.bounded g := by
  apply ContinuousLinearMap.ext
  intro v
  exact graphUnique (graphBounded A (bbAdd hf hg) v)
    (graphAdd hf.1 hg.1 (graphBounded A hf v) (graphBounded A hg v))

private theorem spectralBounded_sum {ι : Type*} (A : Spectrum H) (u : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ j, IsBoundedBorel (f j)) :
    IsBoundedBorel (∑ j ∈ u, f j) ∧ A.bounded (∑ j ∈ u, f j) = ∑ j ∈ u, A.bounded (f j) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨bbConst 0, spectralBounded_zero A⟩
  | insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact ⟨bbAdd (hf j) ih.1, (spectralBounded_add A (hf j) ih.1).trans (congrArg _ ih.2)⟩

private theorem realSymbol_borel {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ e, f e ∈ Icc 0 1) :
    IsBoundedBorel (fun e => (f e : ℂ)) :=
  ⟨hf.complex_ofReal, 1, fun e => by simpa only [Complex.norm_real, Real.norm_of_nonneg (hb e).1]
    using (hb e).2⟩

private theorem realBounded_nonneg (A : Spectrum H) {f : ℝ → ℝ}
    (hf : IsBoundedBorel (fun e => (f e : ℂ))) (h : ∀ e, 0 ≤ f e) :
    0 ≤ A.bounded (fun e => (f e : ℂ)) := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  constructor
  · change (A.bounded (fun e => (f e : ℂ))).adjoint = A.bounded (fun e => (f e : ℂ))
    rw [boundedAdj A hf]
    congr 1
    funext e
    simp
  · intro v
    change 0 ≤ RCLike.re ⟪A.bounded (fun e => (f e : ℂ)) v, v⟫_ℂ
    rw [← inner_re_symm, boundedDiag A hf, integral_complex_ofReal]
    exact integral_nonneg h

private theorem realBounded_le_one (A : Spectrum H) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ e, f e ∈ Icc 0 1) : A.bounded (fun e => (f e : ℂ)) ≤ 1 := by
  let g (e : ℝ) := 1 - f e
  have hg : ∀ e, g e ∈ Icc 0 1 := fun e => ⟨sub_nonneg.mpr (hb e).2, sub_le_self 1 (hb e).1⟩
  have hbG : IsBoundedBorel (fun e => (g e : ℂ)) :=
    realSymbol_borel (measurable_const.sub hf) hg
  have he : (fun e => (f e : ℂ)) + (fun e => (g e : ℂ)) = 1 := by
    funext e
    simp [g]
  calc
    _ ≤ A.bounded (fun e => (f e : ℂ)) + A.bounded (fun e => (g e : ℂ)) :=
      le_add_of_nonneg_right (realBounded_nonneg A hbG (fun e => (hg e).1))
    _ = 1 := by
      rw [← spectralBounded_add A (realSymbol_borel hf hb) hbG, he]
      exact ContinuousLinearMap.ext fun v => boundedOne A v

private theorem schedule_sq_partial (s : Schedule) (u : Finset ℕ) (e : ℝ) :
    s.lowχ e ^ 2 + ∑ j ∈ u, (s.χ j e)^2 ≤ 1 := by
  by_cases he : 0 ≤ e
  · have hsum := s.inactive.2.2.2.2 e he
    have hle := hsum.summable.sum_le_tsum u (fun j _ => sq_nonneg (s.χ j e))
    rw [hsum.tsum_eq] at hle
    linarith
  · have hr (j : ℕ) : 0 < r j := by unfold r; positivity
    have hχ (j : ℕ) : s.χ j e = 0 := by
      by_contra hn
      have hm := (s.support j).2.1 (subset_closure (show e ∈ Function.support (s.χ j) from hn))
      have hlow : r j / 2 ≤ e := hm.1
      linarith [hr j]
    have hlow := s.inactive.2.2.1 e (by linarith [hr s.floor])
    simp [hχ, hlow]

private theorem reInner_mono {A B : Op H} (h : A ≤ B) (v : H.E) :
    (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  have hp := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right v
  change 0 ≤ (⟪v, (B - A) v⟫_ℂ).re at hp
  simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hp

private theorem positive_contraction_sq {A : Op H} (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (v : H.E) :
    ‖A v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := by
  have hcomm := (Commute.one_right A).sub_right (Commute.refl A)
  have hp : 0 ≤ A * (1 - A) := Commute.mul_nonneg h₀ (sub_nonneg.mpr h₁) hcomm
  rw [mul_sub, mul_one] at hp
  have h := reInner_mono (sub_nonneg.mp hp) v
  have he : ⟪v, A (A v)⟫_ℂ = ⟪A v, A v⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp h₀).inner_left_eq_inner_right v (A v)).symm
  rw [mul_apply_eq_comp, he] at h
  change RCLike.re ⟪A v, A v⟫_ℂ ≤ _ at h
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (A v)).le.trans h

private theorem positiveStrongSum (Z : Op H) (T : ℕ → Op H) (hZ : 0 ≤ Z) (hT : ∀ j, 0 ≤ T j)
    (hupper : ∀ u : Finset ℕ, Z + ∑ j ∈ u, T j ≤ 1) :
    ∃ G : Op H, IsSelfAdjoint G ∧ 0 ≤ G ∧ G ≤ 1 ∧
      ∀ v, HasSum (fun j => T j v) (G v - Z v) := by
  have hTL (u : Finset ℕ) : 0 ≤ ∑ j ∈ u, T j := Finset.sum_nonneg fun j _ => hT j
  have hTU (u : Finset ℕ) : ∑ j ∈ u, T j ≤ 1 := (le_add_of_nonneg_left hZ).trans (hupper u)
  have hsum (v : H.E) : Summable fun j => T j v := by
    let f (j : ℕ) := (⟪v, T j v⟫_ℂ).re
    have hf : Summable f := summable_of_sum_le (fun j =>
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hT j)).re_inner_nonneg_right v) fun u => by
        simpa only [sum_apply, one_apply_eq_self, inner_sum,
          Complex.re_sum, ← norm_sq_eq_re_inner] using reInner_mono (hTU u) v
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp hf (ε ^ 2) (by positivity)
    refine ⟨u, fun t ht => (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
    have h₁ : ‖∑ j ∈ t, T j v‖ ^ 2 ≤ ∑ j ∈ t, f j := by
      simpa only [sum_apply, inner_sum, Complex.re_sum] using
        positive_contraction_sq (hTL t) (hTU t) v
    exact h₁.trans_lt ((le_abs_self _).trans_lt (hu t ht))
  let U : H.E →ₗ[ℂ] H.E := {
    toFun := fun v => Z v + ∑' j, T j v
    map_add' u v := by
      simp only [map_add, (hsum u).tsum_add (hsum v)]
      abel
    map_smul' a v := by
      simp only [RingHom.id_apply, map_smul, tsum_const_smul'', smul_add] }
  have hlim (v : H.E) : Tendsto (fun u : Finset ℕ => (Z + ∑ j ∈ u, T j) v) atTop (𝓝 (U v)) :=
    (tendsto_const_nhds.add (hsum v).hasSum).congr fun _ => by
      simp only [add_apply, sum_apply]
  have hpos (u : Finset ℕ) : 0 ≤ Z + ∑ j ∈ u, T j := add_nonneg hZ (hTL u)
  have hnorm (v : H.E) : ‖U v‖ ≤ 1 * ‖v‖ := by
    apply le_of_tendsto (hlim v).norm
    exact .of_forall fun u => (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right
        ((CStarAlgebra.norm_le_norm_of_le_of_nonneg (hupper u) (hpos u)).trans
          ContinuousLinearMap.norm_id_le) (norm_nonneg _))
  let G := U.mkContinuous 1 hnorm
  have hsym : G.IsSymmetric := by
    intro v w
    apply tendsto_nhds_unique ((hlim v).inner (𝕜 := ℂ) tendsto_const_nhds)
    exact (tendsto_const_nhds.inner (𝕜 := ℂ) (hlim w)).congr fun u =>
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp (hpos u)).isSymmetric v w).symm
  have hG := hsym.isSelfAdjoint
  have hn (v : H.E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have hdiag (v : H.E) : 0 ≤ (⟪v, G v⟫_ℂ).re ∧ (⟪v, G v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
    have ht : Tendsto (fun u : Finset ℕ => (⟪v, (Z + ∑ j ∈ u, T j) v⟫_ℂ).re)
        atTop (𝓝 (⟪v, G v⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner (𝕜 := ℂ) (hlim v))
    exact ⟨ge_of_tendsto ht (.of_forall fun u =>
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (hpos u)).re_inner_nonneg_right v),
      le_of_tendsto ht (.of_forall fun u => by
        simpa only [one_apply_eq_self, hn v] using reInner_mono (hupper u) v)⟩
  refine ⟨G, hG, ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hsym, fun v => ?_⟩,
    ContinuousLinearMap.le_def.mpr (ContinuousLinearMap.isPositive_def'.mpr ⟨(IsSelfAdjoint.one (Op H)).sub hG,
      fun v => ?_⟩), fun v => ?_⟩
  · change 0 ≤ (⟪G v, v⟫_ℂ).re
    have he : ⟪G v, v⟫_ℂ = ⟪v, G v⟫_ℂ := hsym v v
    rw [he]
    exact (hdiag v).1
  · change 0 ≤ (⟪(1 - G) v, v⟫_ℂ).re
    have he : ⟪G v, v⟫_ℂ = ⟪v, G v⟫_ℂ := hsym v v
    rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, he, hn v, sub_nonneg]
    exact (hdiag v).2
  · change HasSum (fun j => T j v) (Z v + (∑' j, T j v) - Z v)
    rw [add_sub_cancel_left]
    exact (hsum v).hasSum

/-- The strong spatial sum for a specified step and family of distance spectra. -/
def guardLocalizerSeries {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    (b : Guard.Cut x s J) (L : ℕ → Spectrum x.H) (q : ℝ → ℝ) (G : Op x.H) : Prop :=
  ∀ v, HasSum (fun j =>
    let w := b.a.bounded fun e => ↑(s.χ j e ^ 2)
    w ((L j).bounded (fun t => ↑(1 - q ((r j)^(1/256:ℝ) * t))) v))
    (G v - b.a.bounded (fun e => ↑(s.lowχ e ^ 2)) v)

/-- The distance spectra and the square partition determine a positive contractive localizer
with the strong sum for the supplied family. -/
theorem exists_guardLocalizer_with_series {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    (b : Guard.Cut x s J) (L : ℕ → Spectrum x.H)
    (hL : ∀ j ≥ s.floor, Guard.distance b j (L j)) :
    ∃ G, Guard.localizer b G ∧ guardLocalizerSeries b L guardSteps.momentum G := by
  let q := guardSteps.momentum
  have hq : step q (1 / 2) 1 := guardSteps.support.2.2.1
  let low (e : ℝ) := s.lowχ e ^ 2
  let w (j : ℕ) (e : ℝ) := (s.χ j e)^2
  let m (j : ℕ) (t : ℝ) := 1 - q ((r j)^(1/256:ℝ) * t)
  let Z := b.a.bounded (fun e => (low e : ℂ))
  let W (j : ℕ) := b.a.bounded (fun e => (w j e : ℂ))
  let B (j : ℕ) := (L j).bounded (fun t => (m j t : ℂ))
  let T (j : ℕ) := W j * B j
  have hlm : Measurable low := (s.inactive.2.1 0).continuous.measurable.pow_const 2
  have hwm (j : ℕ) : Measurable (w j) := ((s.support j).1 0).continuous.measurable.pow_const 2
  have hmm (j : ℕ) : Measurable (m j) :=
    measurable_const.sub ((hq.2.1 0).continuous.measurable.comp (measurable_const.mul measurable_id))
  have hlow (e : ℝ) : low e ∈ Icc 0 1 :=
    ⟨sq_nonneg _, by simpa only [Finset.sum_empty, add_zero] using schedule_sq_partial s ∅ e⟩
  have hw (j : ℕ) (e : ℝ) : w j e ∈ Icc 0 1 :=
    ⟨sq_nonneg _, (le_add_of_nonneg_left (sq_nonneg (s.lowχ e))).trans
      (by simpa only [Finset.sum_singleton] using schedule_sq_partial s {j} e)⟩
  have hm (j : ℕ) (t : ℝ) : m j t ∈ Icc 0 1 := by
    obtain ⟨h₀, h₁⟩ := step_bounds hq ((r j)^(1/256:ℝ) * t)
    exact ⟨sub_nonneg.mpr h₁, sub_le_self 1 h₀⟩
  have hZ : 0 ≤ Z := realBounded_nonneg b.a (realSymbol_borel hlm hlow) fun e => (hlow e).1
  have hW (j : ℕ) : 0 ≤ W j := realBounded_nonneg b.a (realSymbol_borel (hwm j) (hw j)) fun e => (hw j e).1
  have hpiece (j : ℕ) : 0 ≤ T j ∧ T j ≤ W j := by
    by_cases hj : s.floor ≤ j
    · have hB : 0 ≤ B j := realBounded_nonneg (L j) (realSymbol_borel (hmm j) (hm j)) fun e => (hm j e).1
      have hB₁ : B j ≤ 1 := realBounded_le_one (L j) (hmm j) (hm j)
      have hc : Commute (W j) (B j) := bounded_commute b.a (L j) (hL j hj).2.1
        (realSymbol_borel (hwm j) (hw j)) (realSymbol_borel (hmm j) (hm j))
      refine ⟨Commute.mul_nonneg (hW j) hB hc, sub_nonneg.mp ?_⟩
      have hp := Commute.mul_nonneg (hW j) (sub_nonneg.mpr hB₁) ((Commute.one_right (W j)).sub_right hc)
      simpa only [mul_sub, mul_one] using hp
    · have hW₀ : W j = 0 := by
        change b.a.bounded (fun e => (s.χ j e ^ 2 : ℝ)) = 0
        rw [s.inactive.1 j (lt_of_not_ge hj)]
        simp only [Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero]
        exact spectralBounded_zero b.a
      simp [T, hW₀]
  have hsumUpper (u : Finset ℕ) : Z + ∑ j ∈ u, T j ≤ 1 := by
    let f (e : ℝ) := low e + ∑ j ∈ u, w j e
    have hfm : Measurable f := hlm.add (u.measurable_sum fun j _ => hwm j)
    have hfb (e : ℝ) : f e ∈ Icc 0 1 :=
      ⟨add_nonneg (hlow e).1 (Finset.sum_nonneg fun j _ => (hw j e).1), schedule_sq_partial s u e⟩
    have hS := spectralBounded_sum b.a u (fun j e => (w j e : ℂ))
      (fun j => realSymbol_borel (hwm j) (hw j))
    have hsymbol : (fun e => (f e : ℂ)) = (fun e => (low e : ℂ)) + ∑ j ∈ u, fun e => (w j e : ℂ) := by
      funext e
      simp only [f, Complex.ofReal_add, Complex.ofReal_sum, Pi.add_apply, Finset.sum_apply]
    calc
      _ ≤ Z + ∑ j ∈ u, W j := add_le_add le_rfl (Finset.sum_le_sum fun j _ => (hpiece j).2)
      _ = b.a.bounded (fun e => (f e : ℂ)) := by
        rw [hsymbol, spectralBounded_add b.a (realSymbol_borel hlm hlow) hS.1, hS.2]
      _ ≤ 1 := realBounded_le_one b.a hfm hfb
  obtain ⟨G, hSG, hG, hG₁, hsum⟩ := positiveStrongSum Z T hZ (fun j => (hpiece j).1) hsumUpper
  exact ⟨G, ⟨hSG, hG, hG₁, q, hq, L, hL, hsum⟩, hsum⟩

/-- The distance spectra and the square partition determine a positive contractive localizer. -/
theorem exists_guardLocalizer {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    (b : Guard.Cut x s J) (L : ℕ → Spectrum x.H)
    (hL : ∀ j ≥ s.floor, Guard.distance b j (L j)) : ∃ G, Guard.localizer b G := by
  obtain ⟨G, hG, _⟩ := exists_guardLocalizer_with_series b L hL
  exact ⟨G, hG⟩

/-- A common commutant of the rounded and active distance spectra commutes with the strong sum. -/
theorem guardLocalizerSeries_commute {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    {b : Guard.Cut x s J} {G : Op x.H} {L : ℕ → Spectrum x.H} {q : ℝ → ℝ}
    (hq : step q (1 / 2) 1) (hsum : guardLocalizerSeries b L q G) (P : Op x.H)
    (hA : ∀ E, MeasurableSet E → Commute P (b.a.P E))
    (hL : ∀ j ≥ s.floor, ∀ E, MeasurableSet E → Commute P ((L j).P E)) :
    Commute P G := by
  let Z := b.a.bounded (fun e => ((s.lowχ e ^ 2 : ℝ) : ℂ))
  let W (j : ℕ) := b.a.bounded (fun e => ((s.χ j e ^ 2 : ℝ) : ℂ))
  let B (j : ℕ) := (L j).bounded (fun t => (↑(1 - q ((r j)^(1/256:ℝ) * t)) : ℂ))
  have hlm : Measurable (fun e => s.lowχ e ^ 2) := (s.inactive.2.1 0).continuous.measurable.pow_const 2
  have hwm (j : ℕ) : Measurable (fun e => s.χ j e ^ 2) := ((s.support j).1 0).continuous.measurable.pow_const 2
  have hl (e : ℝ) : s.lowχ e ^ 2 ∈ Icc 0 1 :=
    ⟨sq_nonneg _, by simpa only [Finset.sum_empty, add_zero] using schedule_sq_partial s ∅ e⟩
  have hw (j : ℕ) (e : ℝ) : s.χ j e ^ 2 ∈ Icc 0 1 :=
    ⟨sq_nonneg _, (le_add_of_nonneg_left (sq_nonneg (s.lowχ e))).trans
      (by simpa only [Finset.sum_singleton] using schedule_sq_partial s {j} e)⟩
  have hcZ : Commute P Z := bounded_commutes_of_events b.a P hA (realSymbol_borel hlm hl)
  have hcT (j : ℕ) : Commute P (W j * B j) := by
    by_cases hj : s.floor ≤ j
    · have hB : IsBoundedBorel (fun t => (↑(1 - q ((r j)^(1/256:ℝ) * t)) : ℂ)) := by
        apply realSymbol_borel
        · exact measurable_const.sub ((hq.2.1 0).continuous.measurable.comp (measurable_const.mul measurable_id))
        · intro t
          obtain ⟨h₀,h₁⟩ := step_bounds hq ((r j)^(1/256:ℝ) * t)
          exact ⟨sub_nonneg.mpr h₁, sub_le_self 1 h₀⟩
      exact (bounded_commutes_of_events b.a P hA (realSymbol_borel (hwm j) (hw j))).mul_right
        (bounded_commutes_of_events (L j) P (hL j hj) hB)
    · have hW₀ : W j = 0 := by
        unfold W
        rw [s.inactive.1 j (lt_of_not_ge hj)]
        simp only [Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero]
        exact spectralBounded_zero b.a
      rw [hW₀, zero_mul]
      exact Commute.zero_right _
  apply ContinuousLinearMap.ext
  intro v
  change P (G v) = G (P v)
  have hs (u : x.H.E) : HasSum (fun j => (W j * B j) u) (G u - Z u) := hsum u
  have h₁ := (hs v).mapL P
  have h₂ := hs (P v)
  have h := h₁.unique (h₂.congr_fun fun j => DFunLike.congr_fun (hcT j).eq v)
  change P (G v - Z v) = G (P v) - Z (P v) at h
  have hz : P (Z v) = Z (P v) := DFunLike.congr_fun hcZ.eq v
  rwa [map_sub, hz, sub_left_inj] at h

/-- The strong spatial sum commutes with the rounded spectral projections. -/
theorem guardLocalizer_commute {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    {b : Guard.Cut x s J} {G : Op x.H} (hG : Guard.localizer b G)
    {D : Set ℝ} (hD : MeasurableSet D) :
    Commute (b.a.P D) G := by
  obtain ⟨_, _, _, q, hq, L, hL, hsum⟩ := hG
  exact guardLocalizerSeries_commute hq hsum (b.a.P D)
    (fun E hE => projectionsCommute b.a hD hE) (fun j hj => (hL j hj).2.1 D hD)

end QG.Scalar.Fields
