import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBasis
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Uniqueness of fixed-momentum operators representing a bounded action
on the Cartesian momentum bundle. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Scalar.Binding
open TopologicalSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)

local instance momentumFibreSeparable : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable

/-- Countably many finite-measure tests identify the fibre action on a common
conull set. The fields need only represent the supplied bundle actions in the
almost-everywhere sense for each given square-integrable section. -/
theorem ae_eq_of_momentumBundle_action
    (A B : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (h : ∀ u : MomentumBundle, (fun P => A P (u P)) =ᵐ[volume] fun P => B P (u P)) :
    ∀ᵐ P : Space3 ∂volume, A P = B P := by
  let μ : Measure Space3 := volume
  let E := spanningSets μ
  let v := denseSeq InternalFibre
  let f (n k : ℕ) := (E n).indicator (fun _ => v k)
  have hm (n k : ℕ) : MemLp (f n k) 2 μ := memLp_indicator_const _
    (measurableSet_spanningSets μ n).nullMeasurableSet _ (.inr (measure_spanningSets_lt_top μ n).ne)
  let u (n k : ℕ) : MomentumBundle := (hm n k).toLp (f n k)
  have ht (n k : ℕ) : ∀ᵐ P ∂μ, A P (f n k P) = B P (f n k P) := by
    filter_upwards [h (u n k), (hm n k).coeFn_toLp] with P ha hf
    change u n k P = f n k P at hf
    change A P (u n k P) = B P (u n k P) at ha
    rwa [hf] at ha
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (ht n)] with P hp
  have hPU : P ∈ ⋃ n, E n := by
    rw [show (⋃ n, E n) = univ from iUnion_spanningSets μ]
    exact mem_univ P
  obtain ⟨n, hn⟩ := mem_iUnion.mp hPU
  apply ContinuousLinearMap.ext
  intro w
  refine (denseRange_denseSeq InternalFibre).induction_on w
    (isClosed_eq (A P).continuous (B P).continuous) ?_
  intro k
  specialize hp n k
  rwa [show f n k P = v k from indicator_of_mem hn _] at hp

/-- A global equality of two field actions after a third bundled action
passes to equality after its pointwise fibre action. -/
theorem ae_momentumBundle_mul_eq
    (A B C : MomentumBundle →L[ℂ] MomentumBundle)
    (a b c : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (hA : ∀ u : MomentumBundle, A u =ᵐ[volume] fun P => a P (u P))
    (hB : ∀ u : MomentumBundle, B u =ᵐ[volume] fun P => b P (u P))
    (hC : ∀ u : MomentumBundle, C u =ᵐ[volume] fun P => c P (u P))
    (hEq : A * C = B * C) :
    ∀ᵐ P : Space3 ∂volume, a P * c P = b P * c P := by
  apply ae_eq_of_momentumBundle_action
  intro u
  have hu : A (C u) = B (C u) := DFunLike.congr_fun hEq u
  filter_upwards [hA (C u), hB (C u), hC u] with P ha hb hc
  change a P (c P (u P)) = b P (c P (u P))
  rw [← hc, ← ha, ← hb, hu]


end QG.Scalar.Scattering
