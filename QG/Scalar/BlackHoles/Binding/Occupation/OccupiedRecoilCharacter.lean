import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedActions
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Canonical.BlackHoles.ReleasedColumn
import QG.Canonical.BlackHoles.SpatialInput
import QG.Spectral.Continuous
import QG.Spectral.Translations
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The spatial character of the full momentum cut in occupied joint coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Witness
open QG.Canonical
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.OccupiedRecoilCharacter

open private boundedAdd boundedSmul from QG.Spectral.Continuous
open QG.Scalar.Records (swapLegs)

set_option maxHeartbeats 1000000

private def momentum (c : Constants) (q : Four) : Space3 := (c.length / c.hbar) • q.2

private theorem measurable_momentum (c : Constants) : Measurable (momentum c) := by
  unfold momentum
  fun_prop

private theorem measurable_shiftedMomentum (c : Constants) (P : Space3) :
    Measurable (fun q => P + momentum c q) :=
  measurable_const.add (measurable_momentum c)

private theorem momentumPreimage_cancel (c : Constants) (U : Set Space3) :
    OccupiedActions.momentumPreimage c ((fun k : Space3 => (c.length / c.hbar) • k) ⁻¹' U) = U := by
  have hL : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
  have hH : c.hbar ≠ 0 := c.quantum.ne'
  have hs : (c.length / c.hbar) * (c.hbar / c.length) = 1 := by field_simp
  ext k
  change (c.length / c.hbar) • ((c.hbar / c.length) • k) ∈ U ↔ k ∈ U
  rw [smul_smul, hs, one_smul]

variable {c : Constants} (x : Realized c) (S : Split x.H x.H x.H)
  {ν : Measure JointIndex} (A : x.H.E →L[ℂ] Lp x.H.E 2 ν)

/-- Exact spectral momentum decomposition of the installed joint analysis. -/
def MomentumLaw : Prop :=
  ∀ (U : Set Space3), MeasurableSet U → ∀ v : x.H.E, ∀ᵐ p ∂ν,
    A (x.F.charge.P (Prod.snd ⁻¹' U) v) p =
      S.right.pull (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' OccupiedActions.momentumPreimage c U))
        (A v p)

private theorem normalized_cut (h : MomentumLaw x S A) {U : Set Space3}
    (hU : MeasurableSet U) (v : x.H.E) :
    ∀ᵐ p ∂ν, A (x.F.charge.P (momentum c ⁻¹' U) v) p =
      S.right.pull (x.F.charge.P ((fun z => p.2.2.2 + momentum c z) ⁻¹' U)) (A v p) := by
  let V := (fun k : Space3 => (c.length / c.hbar) • k) ⁻¹' U
  have hV : MeasurableSet V := (measurable_const_smul (c.length / c.hbar)) hU
  have hv := h V hV v
  rw [show OccupiedActions.momentumPreimage c V = U from momentumPreimage_cancel c U] at hv
  exact hv

private theorem bounded_sum {H : Hilbert} {X : Type} {ι : Type*} [MeasurableSpace X]
    (E : Spectral H X) (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ a, IsBoundedBorel (f a))
    (z : H.E) : IsBoundedBorel (∑ a ∈ s, f a) ∧
      E.bounded (∑ a ∈ s, f a) z = ∑ a ∈ s, E.bounded (f a) z := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp only [Finset.sum_empty]
      exact ⟨measurable_const, 0, fun _ => by simp⟩
    · simpa only [Finset.sum_empty, zero_smul] using boundedSmul E 0 bbOne z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, boundedAdd E (hf a) ih.1, ih.2]
    exact ⟨bbAdd (hf a) ih.1, rfl⟩

private theorem bounded_simple_comp {H : Hilbert} {X : Type} [MeasurableSpace X]
    (E : Spectral H X) {q : X → Space3} (hq : Measurable q) (s : SimpleFunc Space3 ℂ)
    (z : H.E) : E.bounded (s ∘ q) z =
      ∑ a ∈ s.range, a • E.P (q ⁻¹' (s ⁻¹' {a})) z := by
  let f (a : ℂ) : X → ℂ := a • ind (q ⁻¹' (s ⁻¹' {a}))
  have hf (a : ℂ) : IsBoundedBorel (f a) :=
    bbSmul a (indBB (hq (s.measurableSet_fiber a)))
  have he : s ∘ q = ∑ a ∈ s.range, f a := by
    funext y
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (s (q y)) (s.mem_range_self (q y))]
    · simp [Function.comp_apply, f, ind]
    · intro a _ ha
      simp [f, ind, Ne.symm ha]
  rw [he, (bounded_sum E s.range f hf z).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show f a = a • ind (q ⁻¹' (s ⁻¹' {a})) from rfl,
    boundedSmul E a (indBB (hq (s.measurableSet_fiber a))), boundedInd E (hq (s.measurableSet_fiber a))]

private theorem simple_covariance (h : MomentumLaw x S A) (s : SimpleFunc Space3 ℂ)
    (v : x.H.E) : ∀ᵐ p ∂ν, A (x.F.charge.bounded (s ∘ momentum c) v) p =
      S.right.pull (x.F.charge.bounded (s ∘ (fun z => p.2.2.2 + momentum c z))) (A v p) := by
  let U (a : ℂ) := s ⁻¹' {a}
  let q (a : ℂ) := x.F.charge.P (momentum c ⁻¹' U a) v
  have hcut (a : ℂ) : ∀ᵐ p ∂ν, A (q a) p =
      S.right.pull (x.F.charge.P ((fun z => p.2.2.2 + momentum c z) ⁻¹' U a)) (A v p) :=
    normalized_cut x S A h (s.measurableSet_fiber a) v
  have hsum := Lp.coeFn_fun_finsetSum s.range (fun a => a • A (q a))
  have hterms : ∀ᵐ p ∂ν, ∀ a ∈ s.range, (a • A (q a)) p =
      a • S.right.pull (x.F.charge.P ((fun z => p.2.2.2 + momentum c z) ⁻¹' U a)) (A v p) := by
    apply (eventually_all_finset s.range).2
    intro a _
    filter_upwards [Lp.coeFn_smul a (A (q a)), hcut a] with p ha hp
    simpa only [Pi.smul_apply, hp] using ha
  rw [bounded_simple_comp x.F.charge (measurable_momentum c), map_sum]
  simp only [map_smul]
  filter_upwards [hsum, hterms] with p hp ht
  let pull (z : Four) := p.2.2.2 + momentum c z
  have hright : x.F.charge.bounded (s ∘ pull) =
      ∑ a ∈ s.range, a • x.F.charge.P (pull ⁻¹' U a) := by
    apply ContinuousLinearMap.ext
    intro z
    simpa only [_root_.sum_apply, smul_apply] using
      bounded_simple_comp x.F.charge (measurable_shiftedMomentum c p.2.2.2) s z
  change (∑ a ∈ s.range, a • A (q a)) p =
    S.right.pull (x.F.charge.bounded (s ∘ pull)) (A v p)
  rw [hright, map_sum, hp]
  simp only [map_smul, _root_.sum_apply, smul_apply]
  exact Finset.sum_congr rfl ht

private theorem bb_comp {X : Type} [MeasurableSpace X] {q : X → Space3}
    (hq : Measurable q) {f : Space3 → ℂ} (hf : IsBoundedBorel f) : IsBoundedBorel (f ∘ q) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.comp hq, C, fun z => hC (q z)⟩

private theorem bounded_comp_tendsto {X : Type} [MeasurableSpace X] {H : Hilbert} (E : Spectral H X)
    {q : X → Space3} (hq : Measurable q) {f : Space3 → ℂ} (hf : IsBoundedBorel f)
    {u : ℕ → Space3 → ℂ} (hu : ∀ n, IsBoundedBorel (u n)) (z : H.E) {C : ℝ}
    (hC : ∀ n k, ‖u n k‖ ≤ C) (hl : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (f k))) :
    Tendsto (fun n => E.bounded (u n ∘ q) z) atTop (𝓝 (E.bounded (f ∘ q) z)) :=
  QG.Spectral.boundedTendsto E (fun n => bb_comp hq (hu n)) (bb_comp hq hf) z (C := C)
    (Eventually.of_forall fun n => ae_of_all _ fun k => hC n (q k))
    (ae_of_all _ fun k => hl (q k))

private theorem bounded_covariance (h : MomentumLaw x S A) {f : Space3 → ℂ}
    (hf : IsBoundedBorel f) (v : x.H.E) :
    ∀ᵐ p ∂ν, A (x.F.charge.bounded (f ∘ momentum c) v) p =
      S.right.pull (x.F.charge.bounded (f ∘ (fun z => p.2.2.2 + momentum c z))) (A v p) := by
  let s := SimpleFunc.approxOn f hf.1 univ 0 (mem_univ _)
  obtain ⟨C, hC⟩ := hf.2
  have hsNorm (n : ℕ) (k : Space3) : ‖s n k‖ ≤ C + C :=
    (SimpleFunc.norm_approxOn_zero_le hf.1 (mem_univ _) (n := n) k).trans (add_le_add (hC k) (hC k))
  have hsBB (n : ℕ) : IsBoundedBorel (s n : Space3 → ℂ) :=
    ⟨(s n).measurable, C + C, hsNorm n⟩
  have hsLim (k : Space3) : Tendsto (fun n => s n k) atTop (𝓝 (f k)) :=
    SimpleFunc.tendsto_approxOn hf.1 (mem_univ _) (by simp)
  have hleft := A.continuous.continuousAt.tendsto.comp
    (bounded_comp_tendsto x.F.charge (measurable_momentum c) hf hsBB v hsNorm hsLim)
  obtain ⟨r, hr, hleftAE⟩ := (tendstoInMeasure_of_tendsto_Lp hleft).exists_seq_tendsto_ae
  filter_upwards [hleftAE, ae_all_iff.mpr (fun n => simple_covariance x S A h (s n) v)] with p hp he
  apply eqByTotal (pairTotal S)
  rintro ⟨a, b⟩
  let q (z : Four) := p.2.2.2 + momentum c z
  have hq : Measurable q := measurable_shiftedMomentum c p.2.2.2
  have hright := bounded_comp_tendsto x.F.charge hq (bbStar hf)
    (u := fun n => star (s n : Space3 → ℂ)) (fun n => bbStar (hsBB n)) b
    (by simpa only [Pi.star_apply, norm_star] using hsNorm)
    (by intro k; exact (hsLim k).star)
  have hpair := ((pairWith (swapLegs S) a).continuous.continuousAt.tendsto.comp
    (hright.comp hr.tendsto_atTop)).inner (𝕜 := ℂ) (tendsto_const_nhds (x := A v p))
  have hentry (g : Space3 → ℂ) (hg : IsBoundedBorel g) :
      ⟪S.pair a b, S.right.pull (x.F.charge.bounded (g ∘ q)) (A v p)⟫_ℂ =
        ⟪S.pair a (x.F.charge.bounded (star g ∘ q) b), A v p⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← pullAdjoint S.right.toOperation,
      S.second, boundedAdj x.F.charge (bb_comp hq hg)]
    rfl
  have hentryAE (n : ℕ) :
      ⟪S.pair a b, A (x.F.charge.bounded (s (r n) ∘ momentum c) v) p⟫_ℂ =
        ⟪S.pair a (x.F.charge.bounded (star (s (r n) : Space3 → ℂ) ∘ q) b), A v p⟫_ℂ := by
    rw [he (r n)]
    exact hentry _ (hsBB (r n))
  rw [hentry f hf]
  exact tendsto_nhds_unique
    ((tendsto_const_nhds.inner (𝕜 := ℂ) hp).congr hentryAE) hpair

private theorem phase_comp (Y : Space3) :
    (fun k : Space3 => cis (-⟪Y, k⟫_ℝ)) ∘ momentum c = character c.hbar (0, c.length • Y) := by
  funext z
  have h : -⟪Y, momentum c z⟫_ℝ = (0 * z.1 - ⟪c.length • Y, z.2⟫_ℝ) / c.hbar := by
    simp only [momentum, real_inner_smul_right, real_inner_smul_left, zero_mul, zero_sub]
    ring
  rw [Function.comp_apply, cis, character, h]

/-- On the full joint coefficient measure, the ambient translation
has the recoil character times the travelling leg translation. -/
theorem covariance (h : MomentumLaw x S A) (Y : Space3) (v : x.H.E) :
    ∀ᵐ p ∂ν, A (SpatialInput.translate x Y v) p =
      cis (-⟪Y, p.2.2.2⟫_ℝ) • S.right.pull (SpatialInput.translate x Y) (A v p) := by
  let f (k : Space3) := cis (-⟪Y, k⟫_ℝ)
  have hf : IsBoundedBorel f := by
    refine ⟨?_, 1, fun k => (Complex.norm_exp_I_mul_ofReal _).le⟩
    unfold f cis
    fun_prop
  have hcomp : f ∘ momentum c = character c.hbar (0, c.length • Y) := phase_comp Y
  filter_upwards [bounded_covariance x S A h hf v] with p hp
  have hphase : f ∘ (fun z => p.2.2.2 + momentum c z) = f p.2.2.2 • (f ∘ momentum c) := by
    funext z
    simp only [Function.comp_apply, f, Pi.smul_apply, smul_eq_mul, inner_add_right, neg_add_rev,
      cis, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
  rw [hphase, hcomp] at hp
  have hsmul : x.F.charge.bounded (f p.2.2.2 • character c.hbar (0, c.length • Y)) =
      f p.2.2.2 • SpatialInput.translate x Y := by
    ext u
    exact boundedSmul x.F.charge _ (charBB _ _) u
  rw [hsmul, map_smul, smul_apply] at hp
  exact hp

end QG.Scalar.Binding.OccupiedRecoilCharacter
