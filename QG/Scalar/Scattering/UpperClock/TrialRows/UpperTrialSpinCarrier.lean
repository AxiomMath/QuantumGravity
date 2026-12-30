import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinRows
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The active spin row acts on the usual vector-valued Cartesian L²
carrier by an onto norm-preserving change of coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X)

private def spinComponentCLM :
    Lp (EuclideanSpace ℂ I) 2 μ →L[ℂ] PiLp 2 (fun _ : I => Lp ℂ 2 μ) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ((EuclideanSpace.proj i : EuclideanSpace ℂ I →L[ℂ] ℂ).compLpL 2 μ))

private theorem spinComponentCLM_ae_eq (u : Lp (EuclideanSpace ℂ I) 2 μ) (i : I) :
    (fun x => spinComponentCLM μ u i x) =ᵐ[μ] fun x => u x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℂ I →L[ℂ] ℂ).coeFn_compLpL u

private theorem spinComponentCLM_inner (u v : Lp (EuclideanSpace ℂ I) 2 μ) :
    ⟪spinComponentCLM μ u, spinComponentCLM μ v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have h (i : I) : Integrable (fun x => ⟪u x i, v x i⟫_ℂ) μ := by
    have h := L2.integrable_inner (𝕜 := ℂ) (spinComponentCLM μ u i) (spinComponentCLM μ v i)
    apply h.congr
    filter_upwards [spinComponentCLM_ae_eq μ u i, spinComponentCLM_ae_eq μ v i] with x hx hy
    rw [hx, hy]
  rw [PiLp.inner_apply, L2.inner_def]
  have hi (i : I) : ⟪spinComponentCLM μ u i, spinComponentCLM μ v i⟫_ℂ =
      ∫ x, ⟪u x i,v x i⟫_ℂ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spinComponentCLM_ae_eq μ u i, spinComponentCLM_ae_eq μ v i] with x hx hy
    rw [hx, hy]
  simp_rw [hi]
  rw [← integral_finsetSum _ (fun i _ => h i)]
  simp only [PiLp.inner_apply]

private theorem spinComponentCLM_surjective : Function.Surjective (spinComponentCLM μ (I := I)) := by
  intro u
  let f (x : X) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => u i x)
  have hf : MemLp f 2 μ :=
    (EuclideanSpace.equiv I ℂ).symm.toContinuousLinearMap.comp_memLp'
      (MemLp.of_eval fun i => Lp.memLp (u i))
  refine ⟨hf.toLp f, ?_⟩
  apply (PiLp.continuousLinearEquiv 2 ℂ _).injective
  funext i
  change spinComponentCLM μ (hf.toLp f) i = u i
  apply Lp.ext
  filter_upwards [spinComponentCLM_ae_eq μ (hf.toLp f) i, hf.coeFn_toLp] with x hx hx'
  rw [hx, hx']

set_option maxHeartbeats 650000 in
/-- Coordinate decomposition of a finite Cartesian polarization fibre,
using the identical measure on every spin coordinate. -/
def trialSpinComponentEquiv :
    Lp (EuclideanSpace ℂ I) 2 μ ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => Lp ℂ 2 μ) :=
  LinearIsometryEquiv.ofSurjective
    ((spinComponentCLM μ (I := I)).toLinearMap.isometryOfInner (spinComponentCLM_inner μ))
    (show Function.Surjective (spinComponentCLM μ (I := I)) from spinComponentCLM_surjective μ)

theorem trialSpinComponentEquiv_ae_eq (u : Lp (EuclideanSpace ℂ I) 2 μ) (i : I) :
    (fun x => trialSpinComponentEquiv μ u i x) =ᵐ[μ] fun x => u x i :=
  spinComponentCLM_ae_eq μ u i

theorem trialSpinComponentEquiv_symm_ae_eq (u : PiLp 2 (fun _ : I => Lp ℂ 2 μ)) (i : I) :
    (fun x => (trialSpinComponentEquiv μ).symm u x i) =ᵐ[μ] fun x => u i x := by
  have h := trialSpinComponentEquiv_ae_eq μ ((trialSpinComponentEquiv μ).symm u) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

end QG.Scalar.Scattering
