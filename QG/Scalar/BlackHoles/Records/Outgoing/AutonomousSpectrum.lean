import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum
import QG.Scalar.Scattering.Collision.Occupation.CollisionBoundedPerturbation
import QG.Spectral.Compact
import QG.Spectral.Gap
import QG.Spectral.Forms

/-! The spectral resolution on the full domain of a bounded perturbation
of the nonnegative bare engine. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel Recognition Spectral
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open QG.Scalar.Scattering (addBoundedCollision addBoundedCollision_graph
  addBoundedCollision_selfAdjoint)

variable {H : Hilbert}

/-- A real resolvent of a self-adjoint graph gives the unbounded resolution
by pushing its bounded spectral law along reciprocal plus shift. We use
injectivity of the full-range resolvent to remove its zero spectral atom. -/
theorem spectrumOfRealResolvent {T : PartialOp H} (hT : IsSelfAdjoint T)
    {a : ℝ} {U : Op H} (hU : InverseAt T (a : ℂ) U) :
    ∃ E : Spectrum H, E.operator = T := by
  have hUa : U.adjoint = U := by
    have hadj := hU.adjoint hT
    rw [show star (a : ℂ) = (a : ℂ) from Complex.conj_ofReal a] at hadj
    exact hadj.unique hU
  have hsa : IsSelfAdjoint U := by rwa [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  let B := boundedSpectrum U hsa
  have hB : B.operator = everywhere U := boundedSpectrum_operator U hsa
  have hfreq (v : H.E) : Graph (B.mult freq) v (U v) := by
    change Graph B.operator v (U v)
    rw [hB, everywhereGraph]
  have hsingle : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hzero (v : H.E) : B.P {0} v = 0 := by
    apply hU.injective
    have hi := boundedAfterGraph freqMeas (indBB hsingle) (hfreq v)
    have hz : ind ({0} : Set ℝ) * freq = (fun _ => 0 : ℝ → ℂ) := by
      ext r
      by_cases hr : r ∈ ({0} : Set ℝ)
      · rw [Set.mem_singleton_iff] at hr
        simp [hr, freq]
      · have hr₀ : r ≠ 0 := by simpa using hr
        simp [ind, Pi.single_eq_of_ne hr₀]
    rw [hz, boundedInd B hsingle] at hi
    have hnull := graphUnique hi (graphConst B v 0)
    rw [zero_smul] at hnull
    have hcomm := boundedPreserves freqMeas (indBB hsingle) (hfreq v)
    rw [boundedInd B hsingle, show B.mult freq = B.operator from rfl,
      hB, everywhereGraph, hnull] at hcomm
    simpa only [map_zero] using hcomm
  have hAE (v : H.E) : ∀ᵐ r ∂B.law v, r ≠ 0 := by
    apply ae_iff.mpr
    simpa using (lawZero B hsingle v).mpr (hzero v)
  let inv : ℝ → ℂ := fun r => ((r⁻¹ : ℝ) : ℂ)
  have hinv : Measurable inv := measurable_id.inv.complex_ofReal
  have hprod (v w : H.E) : Graph (B.mult (inv * freq)) v w ↔ w = v := by
    have he : inv * freq =ᵐ[B.law v] (1 : ℝ → ℂ) := by
      filter_upwards [hAE v] with r hr
      change ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one]
    rw [graphCongr B (hinv.mul freqMeas) bbOne.1 he]
    exact ⟨fun h => graphUnique h (graphOne B v), fun h => h.symm ▸ graphOne B v⟩
  have hrecip (v w : H.E) : Graph (B.mult inv) v w ↔ U w = v := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · apply (hprod v _).mp
      rw [mul_comm]
      exact (graphProduct hinv freqMeas h).mp (hfreq w)
    · rw [← h]
      apply (graphProduct freqMeas hinv (hfreq w)).mpr
      exact (hprod w w).mpr rfl
  let q (r : ℝ) := r⁻¹ + a
  have hq : Measurable q := measurable_id.inv.add measurable_const
  let E := (marginal B hq).spectral
  refine ⟨E, graphExt fun v w => ?_⟩
  change Graph (E.mult freq) v w ↔ Graph T v w
  rw [marginalGraph B hq freqMeas, hU v w]
  have hsym : freq ∘ q = inv + (fun _ => (a : ℂ)) := by ext r; simp [q, inv, freq]
  rw [hsym]
  have hshift := graphAddIff (f := inv) (w := w - (a : ℂ) • v)
    hinv measurable_const (graphConst B v (a : ℂ))
  rw [sub_add_cancel] at hshift
  exact hshift.trans (hrecip _ _)

/-- The nonnegative bare spectrum and a positive bounded control determine
an actual nonnegative total spectrum with the full bare domain. -/
theorem autonomousSpectrum_of_nonnegative (B : Spectrum H) (hB : B.nonnegative)
    (V : Op H) (hV : 0 ≤ V) :
    ∃ E : Spectrum H, E.nonnegative ∧
      ∀ v w, Graph E.operator v w ↔ Graph B.operator v (w - V v) := by
  let a := ‖V‖ + 1
  have ha : 0 < a := by dsimp only [a]; positivity
  have hgap (v : H.E) : ∀ᵐ (e : ℝ) ∂B.law v, a ≤ ‖(e : ℂ) - -(a : ℂ)‖ := by
    filter_upwards [positiveAE hB v] with e he
    rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg he ha.le)]
    exact le_add_of_nonneg_left he
  obtain ⟨U, hU, hUn, _⟩ := inverseAtOfSpectralGap B (-(a : ℂ)) ha hgap
  let T := addBoundedCollision B.operator V
  have hdom : B.operator.domain = T.domain := rfl
  have hD : (V * U).toLinearMap = resolventDifference hdom hU := by
    ext x
    rw [resolventDifference_apply]
    change V (U x) = B.operator ⟨U x, (hU.graph x).choose⟩ + V (U x) -
      (x + (-(a : ℂ)) • U x)
    rw [graphValue (hU.graph x) (hU.graph x).choose]
    abel
  have hsmall : ‖V * U‖ < 1 :=
    (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hUn (norm_nonneg _)).trans_lt (by
      rw [← div_eq_mul_inv, div_lt_iff₀ ha, one_mul]
      dsimp only [a]
      linarith))
  obtain ⟨_, _, hs⟩ := inverseAt_perturbation hdom hU hD hsmall
  have hT : IsSelfAdjoint T := addBoundedCollision_selfAdjoint (B.real id measurable_id)
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hV).isSelfAdjoint
  obtain ⟨E, hE⟩ := spectrumOfRealResolvent hT
    (show InverseAt T ((-a : ℝ) : ℂ) _ by simpa only [Complex.ofReal_neg] using hs)
  have hg (v w : H.E) : Graph E.operator v w ↔ Graph B.operator v (w - V v) := by
    rw [hE]
    exact addBoundedCollision_graph _ _ _ _
  refine ⟨E, (nonnegative_iff E).mpr ?_, hg⟩
  intro v w hw
  have hb := (nonnegative_iff B).mp hB _ _ ((hg v w).mp hw)
  have hv := (ContinuousLinearMap.nonneg_iff_isPositive.mp hV).re_inner_nonneg_right v
  rw [inner_sub_right, Complex.sub_re] at hb
  exact hv.trans (sub_nonneg.mp hb)

end QG.Scalar.Records
