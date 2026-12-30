import QG.Scalar.Geometry.Radial.Regularity.RadialRatePhysicalContinuity
import QG.Scalar.Geometry.Radial.Regularity.RadialRatePhysicalProducts
import QG.Scalar.Geometry.Radial.Evolution.RadialWeakFourier

/-! Strong L² continuity of spatial words from a locally bounded extra word. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Approximation QG.Scalar.Fields
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel
open private real_inverse_pair from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection
open private sub_spatial from QG.Scalar.Geometry.Dirichlet.SpatialLpJets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem spatial_adjacent_norm {f : Function3} (H : SpatialLpJets 2 2 f) (a : Axis) :
    ‖(H.diff a).value.toLp (partialD f a)‖ ^ 2 ≤
      ‖H.value.toLp f‖ * ‖((H.diff a).diff a).value.toLp (partialD (partialD f a) a)‖ := by
  let U := H.value.toLp f
  let V := (H.diff a).value.toLp (partialD f a)
  let W := ((H.diff a).diff a).value.toLp (partialD (partialD f a) a)
  have hInner (X Y : RealL2) :
      ⟪X,Y⟫_ℝ = (⟪angularFourierL2 X,angularFourierL2 Y⟫_ℂ).re := by
    rw [← real_inverse_pair,radial_angularFourier_inverse]
  have h1 : ⇑(angularFourierL2 V) =ᵐ[volume] derivWeight a (angularFourierL2 U) :=
    by
      filter_upwards [angularFourierL2_partialD (H.lower (by decide : 1 ≤ 2)) a] with k hk
      exact hk.trans (by simp only [derivWeight, mul_comm Complex.I, U])
  have h2 : ⇑(angularFourierL2 W) =ᵐ[volume] derivWeight a (angularFourierL2 V) :=
    by
      filter_upwards [angularFourierL2_partialD (H.diff a) a] with k hk
      exact hk.trans (by simp only [derivWeight, mul_comm Complex.I, V])
  have he : ⟪V,V⟫_ℝ = -⟪U,W⟫_ℝ := by
    rw [hInner V V,hInner U W,← Complex.neg_re,L2.inner_def,L2.inner_def,← integral_neg]
    congr 1
    apply integral_congr_ae
    filter_upwards [h1,h2] with k hv hw
    simp only [RCLike.inner_apply',hw,hv,derivWeight,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  rw [real_inner_self_eq_norm_sq] at he
  change ‖V‖ ^ 2 ≤ ‖U‖ * ‖W‖
  calc
    _ = -⟪U,W⟫_ℝ := he
    _ ≤ ‖⟪U,W⟫_ℝ‖ := neg_le_abs _
    _ ≤ _ := norm_inner_le_norm U W

private theorem shifted_jets {f : Function3} {m : ℕ} (H : SpatialLpJets 2 m f)
    (l : List Axis) (hl : l.length + 2 ≤ m) :
    SpatialLpJets 2 2 (spatialDerivative f l) := by
  refine ⟨spatial_smooth H.smooth l,fun k hk => ?_⟩
  simpa only [spatialDerivative,List.foldr_append] using
    H.mem (k ++ l) (by simp only [List.length_append]; omega)

private theorem toLp_sub_word {m : ℕ} {f g : Function3}
    (H : SpatialLpJets 2 m f) (G : SpatialLpJets 2 m g) (l : List Axis) (hl : l.length ≤ m) :
    ((H.sub G).mem l hl).toLp (spatialDerivative (fun x => f x - g x) l) =
      (H.mem l hl).toLp (spatialDerivative f l) - (G.mem l hl).toLp (spatialDerivative g l) := by
  apply Lp.ext
  filter_upwards [((H.sub G).mem l hl).coeFn_toLp,(H.mem l hl).coeFn_toLp,
    (G.mem l hl).coeFn_toLp,Lp.coeFn_sub ((H.mem l hl).toLp (spatialDerivative f l))
      ((G.mem l hl).toLp (spatialDerivative g l))] with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃,sub_spatial H.smooth G.smooth]

/-- A strong zeroth-order readout and one uniformly bounded additional
word imply strong continuity of all the indicated intermediate words. -/
theorem physical_word_continuousAt_of_one_more {t : ℝ} {m : ℕ} {f : ℝ → Function3}
    (H : ∀ s, SpatialLpJets 2 (m+1) (f s))
    (h0 : ContinuousLpRepresentativeAt 2 f t)
    (hBound : ∃ B ≥ (0 : ℝ), ∀ᶠ s in 𝓝 t, ∀ l hl,
      ‖((H s).mem l hl).toLp (spatialDerivative (f s) l)‖ ≤ B)
    (l : List Axis) (hl : l.length ≤ m) :
    ContinuousAt (fun s => ((H s).mem l (hl.trans m.le_succ)).toLp (spatialDerivative (f s) l)) t := by
  let U (s : ℝ) (k : List Axis) (hk : k.length ≤ m+1) :=
    ((H s).mem k hk).toLp (spatialDerivative (f s) k)
  obtain ⟨B,hB,hBound⟩ := hBound
  change ContinuousAt (fun s => U s l (hl.trans m.le_succ)) t
  induction l with
  | nil =>
    obtain ⟨Y,hY,hEq⟩ := h0
    exact hY.congr_of_eventuallyEq (hEq.mono fun s hs => Lp.ext
      (((H s).value.coeFn_toLp).trans hs.symm))
  | cons i l ih =>
    have hl₀ : l.length ≤ m := by simp only [List.length_cons] at hl; omega
    have hl₂ : (i :: i :: l).length ≤ m+1 := by
      simp only [List.length_cons] at *; omega
    have hPrev := ih hl₀
    have hPrev' := tendsto_iff_norm_sub_tendsto_zero.mp hPrev
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hS : Tendsto (fun s => ‖U s l (hl₀.trans m.le_succ) - U t l (hl₀.trans m.le_succ)‖ * (2*B))
        (𝓝 t) (𝓝 0) := by simpa only [zero_mul] using hPrev'.mul_const (2*B)
    have hEst : ∀ᶠ s in 𝓝 t,
        ‖U s (i::l) (hl.trans m.le_succ) - U t (i::l) (hl.trans m.le_succ)‖ ^ 2 ≤
          ‖U s l (hl₀.trans m.le_succ) - U t l (hl₀.trans m.le_succ)‖ * (2*B) := by
      filter_upwards [hBound] with s hs
      have HM := shifted_jets ((H s).sub (H t)) l (by simp only [List.length_cons] at hl; omega)
      have h := spatial_adjacent_norm HM i
      have h₁ := toLp_sub_word (H s) (H t) (i::l) (hl.trans m.le_succ)
      have h₂ := toLp_sub_word (H s) (H t) l (hl₀.trans m.le_succ)
      have h₃ := toLp_sub_word (H s) (H t) (i::i::l) hl₂
      have h' : ‖U s (i::l) (hl.trans m.le_succ) - U t (i::l) (hl.trans m.le_succ)‖ ^ 2 ≤
          ‖U s l (hl₀.trans m.le_succ) - U t l (hl₀.trans m.le_succ)‖ *
            ‖U s (i::i::l) hl₂ - U t (i::i::l) hl₂‖ := by
        dsimp only [U]
        rw [← h₁,← h₂,← h₃]
        exact h
      refine h'.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖U s (i::i::l) hl₂ - U t (i::i::l) hl₂‖ ≤ _
      exact (norm_sub_le _ _).trans (by linarith [hs (i::i::l) hl₂,
        (Filter.Eventually.self_of_nhds hBound) (i::i::l) hl₂])
    have hSq : Tendsto (fun s =>
        ‖U s (i::l) (hl.trans m.le_succ) - U t (i::l) (hl.trans m.le_succ)‖ ^ 2)
        (𝓝 t) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
        (.of_forall fun _ => sq_nonneg _) hEst
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hSq.sqrt

end QG.Scalar.Geometry.Dirichlet
