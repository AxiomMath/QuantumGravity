import QG.Scalar.Measurements.Stations.Pulses.StationCentralFrame
import QG.Boson.RealFrame

/-! A valid amplitude orthogonal to every member of a finite list. -/

noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson
open private stationCentralFrame_valid from QG.Scalar.Measurements.Stations.Pulses.StationCentralFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem stationPlane_spare {α : Type} [Fintype α] (g : α → Amp)
    (hg : ∀ j, Amplitude (g j)) (b : WhiteBasis) :
    ∃ f : Amp, Amplitude f ∧ pairAmp f f = 1 ∧ ∀ j, pairAmp (g j) f = 0 := by
  let S := Submodule.span ℂ (Set.range fun j => ampLp (g j))
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let B (n : ℕ) := ampLp (QG.Boson.frame b n)
  have hb (n : ℕ) : Amplitude (QG.Boson.frame b n) := ((frame_real b).1 n).1
  have bon : Orthonormal ℂ B := orthonormal_iff_ite.mpr fun i j =>
    (ampLp_inner (hb i) (hb j)).trans ((frame_real b).2.1 i j)
  have hout : ∃ i, B i ∉ S := by
    by_contra! h
    let u (i : ℕ) : S := ⟨B i, h i⟩
    have hon : Orthonormal ℂ u := orthonormal_iff_ite.mpr fun i j =>
      orthonormal_iff_ite.mp bon i j
    exact Module.Finite.not_linearIndependent_of_infinite u hon.linearIndependent
  obtain ⟨i, hi⟩ := hout
  let v := B i - S.starProjection (B i)
  have hv : v ∈ Sᗮ := S.sub_starProjection_mem_orthogonal _
  have hv0 : v ≠ 0 := fun h =>
    hi ((sub_eq_zero.mp h).symm ▸ (S.orthogonalProjectionOnto (B i)).property)
  let gs := Sum.elim g (fun _ : Unit => QG.Boson.frame b i)
  let M := Submodule.span ℂ (Set.range fun j => ampLp (gs j))
  have hle : S ≤ M := Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨.inl j,rfl⟩)
  have hbM : B i ∈ M := Submodule.subset_span ⟨.inr (),rfl⟩
  have hvM : v ∈ M := M.sub_mem hbM (hle (S.orthogonalProjectionOnto (B i)).property)
  let u : RealFrameAmbient := (↑‖v‖⁻¹ : ℂ) • v
  let f := frameRep u
  have hf : Amplitude f :=
    stationCentralFrame_valid gs (fun j => by cases j with | inl j => exact hg j | inr _ => exact hb i)
      (M.smul_mem _ hvM)
  have hLp : ampLp f = u := frameRep_ext (frameRep_ampLp hf)
  have hnorm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hv0
  refine ⟨f, hf, ?_, fun j => ?_⟩
  · rw [← ampLp_inner hf hf, hLp, inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow]
  · rw [← ampLp_inner (hg j) hf, hLp]
    exact (S.mem_orthogonal u).mp (Sᗮ.smul_mem _ hv) _ (Submodule.subset_span ⟨j,rfl⟩)

end QG.Scalar.Measurements.Stations
