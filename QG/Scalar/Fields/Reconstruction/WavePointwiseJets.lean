import QG.Scalar.Fields.Reconstruction.WaveSmoothFourier
import QG.Scalar.Fields.Reconstruction.WaveSmoothTimeJet
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Pointwise spatial and time jets of the uncut L² evolution. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology LineDeriv SchwartzMap ContDiff

namespace QG.Scalar.Fields
open ScalarModel

/-- Inverse Fourier evaluation on a time-dependent spatial jet. -/
def wavePointJet (V : List Axis → ℝ → WaveFourierL2) (w : List Axis)
    (p : ℝ × Space3) : ℂ :=
  waveSmoothRepresentative (V w p.1) p.2

theorem wavePointJet_continuousOn {K : Set ℝ} (V : List Axis → ℝ → WaveFourierL2)
    (hc : ∀ w, ContinuousOn (V w) K)
    (hs : ∀ t ∈ K, ∀ w j,
      (V (w ++ [j]) t : 𝓢'(Space3, ℂ)) = ∂_{axis j} (V w t : 𝓢'(Space3, ℂ)))
    (w : List Axis) : ContinuousOn (wavePointJet V w) (K ×ˢ univ) := by
  have hB : ContinuousOn (fun t => waveBracketStep (fun z => V z t) w) K := by
    unfold waveBracketStep
    let c : ℂ := (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹
    have hs' : ContinuousOn (fun t => ∑ j : Axis, V (w ++ [j,j]) t) K :=
      continuousOn_finsetSum Finset.univ fun j _ => hc (w ++ [j,j])
    exact (hc w).sub (hs'.const_smul c)
  have hT : MapsTo Prod.fst (K ×ˢ (univ : Set Space3)) K := fun _ hp => hp.1
  refine (waveEvaluation_continuous.comp_continuousOn
    ((hB.comp continuous_fst.continuousOn hT).prodMk continuous_snd.continuousOn)).congr ?_
  intro p hp
  exact (waveEvaluation_bracket (fun z => V z p.1) (hs p.1 hp.1) w p.2).symm

theorem wavePointJet_hasDerivAt {K : Set ℝ} (hK : IsOpen K)
    (V R : List Axis → ℝ → WaveFourierL2)
    (hV : ∀ t ∈ K, ∀ w j, (V (w ++ [j]) t : 𝓢'(Space3, ℂ)) = ∂_{axis j} (V w t : 𝓢'(Space3, ℂ)))
    (hR : ∀ t ∈ K, ∀ w j, (R (w ++ [j]) t : 𝓢'(Space3, ℂ)) = ∂_{axis j} (R w t : 𝓢'(Space3, ℂ)))
    (hd : ∀ t ∈ K, ∀ w, HasDerivAt (V w) (R w t) t)
    (w : List Axis) (t : ℝ) (ht : t ∈ K) (x : Space3) :
    HasDerivAt (fun r => wavePointJet V w (r,x)) (wavePointJet R w (t,x)) t := by
  have hB : HasDerivAt (fun r => waveBracketStep (fun z => V z r) w)
      (waveBracketStep (fun z => R z t) w) t := by
    unfold waveBracketStep
    let c : ℂ := (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹
    have hs' : HasDerivAt (fun r => ∑ j : Axis, V (w ++ [j,j]) r)
        (∑ j : Axis, R (w ++ [j,j]) t) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd t ht (w ++ [j,j])
    exact (hd t ht w).sub (hs'.const_smul c)
  have he (r : ℝ) (hr : r ∈ K) :
      waveEvaluation x (waveBracketStep (fun z => V z r) w) = wavePointJet V w (r,x) :=
    waveEvaluation_bracket (fun z => V z r) (hV r hr) w x
  have h' := ((waveEvaluation x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hB
  exact (h'.congr_deriv (waveEvaluation_bracket (fun z => R z t) (hR t ht) w x)).congr_of_eventuallyEq
    (eventually_of_mem (hK.mem_nhds ht) fun r hr => (he r hr).symm)

private def waveSpatialPointLinear (g : Axis → ℂ) : Space3 →L[ℝ] ℂ :=
  ∑ j : Axis, (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) j).smulRight (g j)

private theorem waveSpatialPointLinear_apply (g : Axis → ℂ) (j : Axis) :
    waveSpatialPointLinear g (axis j) = g j := by
  classical
  simp [waveSpatialPointLinear, axis, PiLp.proj_apply]

private theorem waveSpatialPointLinear_continuous :
    Continuous waveSpatialPointLinear := by
  unfold waveSpatialPointLinear
  exact continuous_finsetSum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.comp
    (continuous_apply j)

theorem wavePointJet_hasFDerivAt_space (V : List Axis → ℝ → WaveFourierL2)
    (t : ℝ) (hV : ∀ w j, (V (w ++ [j]) t : 𝓢'(Space3, ℂ)) = ∂_{axis j} (V w t : 𝓢'(Space3, ℂ)))
    (w : List Axis) (x : Space3) :
    HasFDerivAt (fun y => wavePointJet V w (t,y))
      (waveSpatialPointLinear fun j => wavePointJet V (w ++ [j]) (t,x)) x := by
  have h := ((waveSmoothRepresentative_smooth (fun z => V z t) hV w).differentiable
    (by simp) x).hasFDerivAt
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun Axis ℝ).toBasis.ext
  intro j
  change fderiv ℝ (waveSmoothRepresentative (V w t)) x
      (EuclideanSpace.basisFun Axis ℝ j) = waveSpatialPointLinear _ (EuclideanSpace.basisFun Axis ℝ j)
  rw [EuclideanSpace.basisFun_apply]
  change fderiv ℝ (waveSmoothRepresentative (V w t)) x (axis j) = waveSpatialPointLinear _ (axis j)
  rw [waveSmoothRepresentative_partial (fun z => V z t) hV, waveSpatialPointLinear_apply]
  rfl

theorem wavePointJet_contDiffOn_one {K : Set ℝ} (hK : IsOpen K)
    (V R : List Axis → ℝ → WaveFourierL2)
    (hcV : ∀ w, ContinuousOn (V w) K) (hcR : ∀ w, ContinuousOn (R w) K)
    (hV : ∀ t ∈ K, ∀ w j, (V (w ++ [j]) t : 𝓢'(Space3, ℂ)) = ∂_{axis j} (V w t : 𝓢'(Space3, ℂ)))
    (hR : ∀ t ∈ K, ∀ w j, (R (w ++ [j]) t : 𝓢'(Space3, ℂ)) = ∂_{axis j} (R w t : 𝓢'(Space3, ℂ)))
    (hd : ∀ t ∈ K, ∀ w, HasDerivAt (V w) (R w t) t)
    (w : List Axis) : ContDiffOn ℝ 1 (wavePointJet V w) (K ×ˢ univ) := by
  let D₁ (p : ℝ × Space3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (wavePointJet R w p)
  let D₂ (p : ℝ × Space3) := waveSpatialPointLinear fun j => wavePointJet V (w ++ [j]) p
  have hc₁ : ContinuousOn D₁ (K ×ˢ univ) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
      (wavePointJet_continuousOn R hcR hR w)
  have hc₂ : ContinuousOn D₂ (K ×ˢ univ) := waveSpatialPointLinear_continuous.comp_continuousOn
    (continuousOn_pi.mpr fun j => wavePointJet_continuousOn V hcV hV (w ++ [j]))
  have hKo : IsOpen (K ×ˢ (univ : Set Space3)) := hK.prod isOpen_univ
  have hD (p : ℝ × Space3) (hp : p ∈ K ×ˢ univ) : HasFDerivAt (wavePointJet V w)
      ((D₁ p).coprod (D₂ p)) p := by
    have hh := hKo.mem_nhds hp
    apply (hasStrictFDerivAt_uncurry_coprod (f := fun t x => wavePointJet V w (t,x))
      (f₁ := fun t x => D₁ (t,x)) (f₂ := fun t x => D₂ (t,x)) (u := p)
      (eventually_of_mem hh fun z hz => (wavePointJet_hasDerivAt hK V R hV hR hd w z.1 hz.1 z.2).hasFDerivAt)
      (eventually_of_mem hh fun z hz => wavePointJet_hasFDerivAt_space V z.1 (hV z.1 hz.1) w z.2)
      ((hc₁ p hp).continuousAt hh) ((hc₂ p hp).continuousAt hh)).hasFDerivAt
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hKo).2
  refine ⟨fun p hp => (hD p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  have hC : ContinuousOn (fun p => (D₁ p).coprod (D₂ p)) (K ×ˢ univ) := by
    have hC₁ := ((ContinuousLinearMap.compL ℝ (ℝ × Space3) ℝ ℂ).continuous.comp_continuousOn
      hc₁).clm_apply (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ Space3))
    have hC₂ := ((ContinuousLinearMap.compL ℝ (ℝ × Space3) Space3 ℂ).continuous.comp_continuousOn
      hc₂).clm_apply (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ Space3))
    have he (p : ℝ × Space3) : (D₁ p).coprod (D₂ p) =
        (D₁ p).comp (ContinuousLinearMap.fst ℝ ℝ Space3) +
          (D₂ p).comp (ContinuousLinearMap.snd ℝ ℝ Space3) := by ext z <;> rfl
    exact (hC₁.add hC₂).congr fun p _ => (he p).symm
  exact hC.congr fun p hp => (hD p hp).fderiv

end QG.Scalar.Fields
