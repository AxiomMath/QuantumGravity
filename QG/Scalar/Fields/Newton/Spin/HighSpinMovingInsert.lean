import QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert
import QG.Scalar.Fields.Newton.Spin.NewtonSpinContinuity

/-! Operator-norm continuity of insertion with a moving coherent amplitude. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private spinLeg spin_prod_split extend_scaled_gram from QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert
open private spin_product_tendsto from QG.Scalar.Fields.Newton.Spin.NewtonSpinContinuity

set_option autoImplicit false

private theorem spinMixed_inner_moving {k : ℕ} (s : Finset (Fin k)) {f f' g g' : Amp}
    (hf : Amplitude f) (hf' : Amplitude f') (hg : Amplitude g) (hg' : Amplitude g') :
    ⟪newtonSpinMixed s hf hg, newtonSpinMixed s hf' hg'⟫_ℂ =
      ⟪newtonSpinProduct (k - s.card) hf, newtonSpinProduct (k - s.card) hf'⟫_ℂ *
        ⟪newtonSpinProduct s.card hg, newtonSpinProduct s.card hg'⟫_ℂ := by
  calc
    _ = sectorInner (productSector (spinLeg s f g)) (productSector (spinLeg s f' g')) := by
      rw [L2.inner_def, sectorInner]
      apply integral_congr_ae
      filter_upwards [newtonSpinMixed_ae_eq s hf hg, newtonSpinMixed_ae_eq s hf' hg'] with q hq hq'
      simp only [PiLp.inner_apply, RCLike.inner_apply', hq, hq', productSector, spinLeg, ite_apply]
    _ = ∏ j, if j ∈ s then pairAmp g g' else pairAmp f f' := by
      rw [product_inner]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ s <;> simp [spinLeg, hj]
    _ = _ := by
      rw [spin_prod_split, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
        newtonSpinProduct_inner, newtonSpinProduct_inner, mul_comm]

/-- The fixed-slot insertion on the full input sector can be chosen continuously in operator
norm as the inserted amplitude varies continuously in the one-body L² norm. -/
theorem high_spin_moving_insert {k : ℕ} (s : Finset (Fin k)) {l : ℕ} (hs : s.card = l)
    {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (f t))) :
    ∃ U : ℝ → NewtonSpin l →L[ℂ] NewtonSpin k, Continuous U ∧
      (∀ t, ‖U t‖ ≤ normAmp (f t) ^ (k - l)) ∧
      ∀ t {g : Amp} (hg : Amplitude g),
        U t (newtonSpinProduct l hg) = newtonSpinMixed s (hf t) hg := by
  subst l
  choose I hI hApply using fun t => newton_spin_insert s rfl (hf t)
  let x (g : ValidAmp) := newtonSpinProduct s.card g.property
  let z (t : ℝ) := newtonSpinProduct (k - s.card) (hf t)
  let V := (Submodule.span ℂ (Set.range x)).topologicalClosure
  let _ : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let U (t : ℝ) := (I t).comp V.starProjection
  have hFix (g : ValidAmp) : V.starProjection (x g) = x g :=
    V.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩))
  have hDiff (t u : ℝ) : ‖U t - U u‖ ≤ ‖z t - z u‖ := by
    let y (g : ValidAmp) := newtonSpinMixed s (hf t) g.property -
      newtonSpinMixed s (hf u) g.property
    have hGram (g g' : ValidAmp) :
        ⟪y g, y g'⟫_ℂ = (‖z t - z u‖ : ℂ)^2 * ⟪x g, x g'⟫_ℂ := by
      calc
        _ = ⟪z t - z u, z t - z u⟫_ℂ * ⟪x g, x g'⟫_ℂ := by
          simp only [y, z, x, inner_sub_left, inner_sub_right, spinMixed_inner_moving]
          ring
        _ = _ := by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    obtain ⟨D, hD, hDApply⟩ := extend_scaled_gram x y (norm_nonneg (z t - z u)) hGram
    have hAgree : Set.EqOn (I t - I u) D (Set.range x) := by
      rintro _ ⟨g, rfl⟩
      calc
        (I t - I u) (x g) = y g := by
          simp only [_root_.sub_apply, x, y, hApply]
        _ = D (x g) := (hDApply g).symm
    have hOn : Set.EqOn (I t - I u) D (V : Set (NewtonSpin s.card)) := by
      change Set.EqOn (I t - I u) D (((Submodule.span ℂ (Set.range x)).topologicalClosure) : Set _)
      rw [Submodule.topologicalClosure_coe]
      exact ContinuousLinearMap.eqOn_closure_span hAgree
    apply (U t - U u).opNorm_le_bound (norm_nonneg _)
    intro v
    have hv : V.starProjection v ∈ V := (V.orthogonalProjectionOnto v).property
    change ‖(I t - I u) (V.starProjection v)‖ ≤ _
    rw [hOn hv]
    exact (D.le_of_opNorm_le hD _).trans
      (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le v) (norm_nonneg _))
  refine ⟨U, ?_, ?_, ?_⟩
  · have hz : Continuous z := by
      rw [continuous_iff_seqContinuous]
      intro ts t ht
      exact spin_product_tendsto (k - s.card) (fun i => ⟨f (ts i), hf (ts i)⟩)
        ⟨f t, hf t⟩ (hc.continuousAt.tendsto.comp ht)
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun u => hDiff u t)
    have hLimit : Tendsto (fun u => ‖z u - z t‖) (𝓝 t) (𝓝 ‖z t - z t‖) :=
      ((hz.continuousAt (x := t)).sub continuousAt_const).norm.tendsto
    simpa only [sub_self, norm_zero] using hLimit
  · intro t
    have hNonneg : 0 ≤ normAmp (f t) ^ (k - s.card) :=
      pow_nonneg (Real.sqrt_nonneg _) _
    apply (U t).opNorm_le_bound hNonneg
    intro v
    change ‖I t (V.starProjection v)‖ ≤ _
    exact ((I t).le_of_opNorm_le (hI t) _).trans
      (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le v) hNonneg)
  · intro t g hg
    change I t (V.starProjection (x ⟨g, hg⟩)) = _
    rw [hFix]
    exact hApply t hg

end QG.Scalar.Fields
