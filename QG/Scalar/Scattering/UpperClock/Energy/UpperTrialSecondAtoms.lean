import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialAtoms
import QG.Spectral.Atoms
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Positive-boundary non-atoms for the physical second block. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {H : Hilbert}

private abbrev ColumnPair (H : Hilbert) : Hilbert := .mk (WithLp 2 (H.E × H.E))

private def secondTrialColumns (U E C : Op H) : H.E →L[ℂ] (ColumnPair H).E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H.E H.E).symm.toContinuousLinearMap.comp
    ((C * U).prod ((1 - U) * E * U))

private theorem secondTrialGram_apply (U E C : Op H) (v : H.E) :
    (secondTrialColumns U E C).adjoint (secondTrialColumns U E C v) = secondTrialGram U E C v := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  change ⟪(C * U) u, (C * U) v⟫_ℂ + ⟪((1 - U) * E * U) u, ((1 - U) * E * U) v⟫_ℂ =
    ⟪u, (C * U).adjoint ((C * U) v) + ((1 - U) * E * U).adjoint (((1 - U) * E * U) v)⟫_ℂ
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

variable {c : Constants} (x : Realized c)
variable {r ζ : ℝ} {C : ℕ → Op x.H} (S : TrialShellBounds x.F.energy C r ζ)

/-- A single positive coefficient of size at most the prescribed
exponential budget avoids all specified positive boundaries on the
physical second block. The input support is the support of the actual
rounded row supplied by `exists_roundedPhysicalCoarseRows`. -/
theorem exists_shellSecondRow_noAtoms (D : FixedRowHilbertSum x.H) (i : ℕ) {d : ℝ} (hd : 0 < d)
    (hSupport : x.F.energy.P (Iio (2*d)) * D.row i = D.row i)
    {ι : Type*} [Countable ι] (b : ι → ℝ) (hb : ∀ j, 0 < b j) :
    let E := coarseFreeEnergy x d
    let C₀ := S.compression (32*d)
    ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) • secondTrialGram (D.row i) E C₀‖ ≤ Real.exp (-d) ∧
      ∀ j, (boundedSpectrum
        (secondTrialRowOperator D (some i) E C₀ (coarseFreeEnergy_selfAdjoint x hd)
          (S.compression_selfAdjoint _) s)
        (secondTrialRowOperator_selfAdjoint D (some i) E C₀ (coarseFreeEnergy_selfAdjoint x hd)
          (S.compression_selfAdjoint _) s)).P {b j} = 0 := by
  intro E C₀
  let U := D.row i
  let A := U * (E + C₀) * U
  let K := secondTrialColumns U E C₀
  let G := secondTrialGram U E C₀
  have hA : IsSelfAdjoint A := by
    have h := secondTrialBlock_selfAdjoint (D.rowProjection i)
      (coarseFreeEnergy_selfAdjoint x hd) (S.compression_selfAdjoint (32*d)) 0
    simpa only [secondTrialBlock, Complex.ofReal_zero, zero_smul, add_zero] using h
  have hker (j : ι) (v : x.H.E) (hKv : K v = 0) (hAv : A v = (b j : ℂ) • v) : v = 0 := by
    have hUA : U * A = A := by
      dsimp only [A]
      rw [← mul_assoc U (U * (E + C₀)) U, ← mul_assoc U U, (D.rowProjection i).isIdempotentElem.eq]
    have hUv : U v = v := by
      have h := DFunLike.congr_fun hUA v
      change U (A v) = A v at h
      rw [hAv, map_smul] at h
      exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (hb j).ne') h
    have hC : C₀ v = 0 := by
      have h := congrArg (fun p : (ColumnPair x.H).E => (WithLp.ofLp p).1) hKv
      change C₀ (U v) = 0 at h
      simpa only [hUv] using h
    have hLeak : E v = U (E v) := by
      have h := congrArg (fun p : (ColumnPair x.H).E => (WithLp.ofLp p).2) hKv
      change E (U v) - U (E (U v)) = 0 at h
      rw [hUv] at h
      exact sub_eq_zero.mp h
    have hv : x.F.energy.P (Iio (2*d)) v = v := by
      have h := DFunLike.congr_fun hSupport v
      change x.F.energy.P (Iio (2*d)) (U v) = U v at h
      simpa only [hUv] using h
    obtain ⟨hGraph, _⟩ := shellSecondTrialColumns x S hd v hv
    have hEA : E v = A v := by
      change E v = U (E (U v) + C₀ (U v))
      rw [hUv, hC, add_zero]
      exact hLeak
    have he : Graph x.F.energy.operator v (b j • v) := by
      rw [hEA, hAv] at hGraph
      exact hGraph
    have hFree := (eigenProjection x.F.energy (b j) v).mp he
    rw [freeEnergy_positive_point_projection c x (hb j), zero_apply] at hFree
    exact hFree.symm
  let ε := Real.exp (-d) / (‖G‖ + 1)
  have hden : 0 < ‖G‖ + 1 := by positivity
  have hε : 0 < ε := div_pos (Real.exp_pos _) hden
  obtain ⟨s, hs, hEigen⟩ := exists_trialPerturbation_noEigen
    (fun _ => A) (fun _ => hA) (fun _ => K) b hker hε
  have hCost : ‖(s : ℂ) • G‖ ≤ Real.exp (-d) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    calc
      s * ‖G‖ ≤ ε * ‖G‖ := mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _)
      _ ≤ ε * (‖G‖ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
      _ = Real.exp (-d) := div_mul_cancel₀ _ hden.ne'
  refine ⟨s, hs.1, hCost, fun j => ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  let T := secondTrialRowOperator D (some i) E C₀ (coarseFreeEnergy_selfAdjoint x hd)
    (S.compression_selfAdjoint _) s
  let R := boundedSpectrum T (secondTrialRowOperator_selfAdjoint D (some i) E C₀
    (coarseFreeEnergy_selfAdjoint x hd) (S.compression_selfAdjoint _) s)
  let v := R.P {b j} u
  change v.val = 0
  have hFix : R.P {b j} v = v := by
    have hB : MeasurableSet ({b j} : Set ℝ) := measurableSet_singleton _
    have h := R.inter {b j} {b j} hB hB
    rw [inter_self] at h
    exact DFunLike.congr_fun h.symm u
  have hGraph := (eigenProjection R (b j) v).mpr hFix
  rw [boundedSpectrum_operator T _, everywhereGraph] at hGraph
  have he := congrArg Subtype.val hGraph
  change A v.val + (s : ℂ) • G v.val = (b j : ℂ) • v.val at he
  apply hEigen j v.val
  change A v.val + (s : ℂ) • K.adjoint (K v.val) = (b j : ℂ) • v.val
  have hGram : K.adjoint (K v.val) = G v.val := secondTrialGram_apply U E C₀ v.val
  rwa [hGram]

end QG.Scalar.Scattering
