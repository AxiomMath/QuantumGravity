import QG.Scalar.Measurements.Stations.Waves.StationWaveAnnular
import QG.Scalar.Measurements.Stations.Waves.StationWaveConj
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import Mathlib.Analysis.Normed.Operator.Extend

/-! The smooth annular radial core is dense and preserved by conjugation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

def flightRadialCore : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {x | StationWaveAnnular x}
  zero_mem' :=
    ⟨0, contDiff_const, HasCompactSupport.zero, by simp, Lp.coeFn_zero ℂ 2 volume⟩
  add_mem' := by
    rintro x y ⟨f, hf, hfCompact, hf₀, hx⟩ ⟨g, hg, hgCompact, hg₀, hy⟩
    refine ⟨f + g, hf.add hg, hfCompact.add hgCompact, ?_, (Lp.coeFn_add x y).trans (hx.add hy)⟩
    exact fun hz => (tsupport_add f g hz).elim hf₀ hg₀
  smul_mem' := by
    rintro a x ⟨f, hf, hfCompact, hf₀, hx⟩
    refine ⟨a • f, hf.const_smul a, hfCompact.mono (Function.support_smul_subset_right _ f),
      ?_, (Lp.coeFn_smul a x).trans (hx.fun_comp (a • ·))⟩
    exact fun hz => hf₀ (tsupport_smul_subset_right (fun _ => a) f hz)

theorem flight_radial_conj {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : x ∈ flightRadialCore) :
    stationWaveConj x ∈ flightRadialCore := by
  obtain ⟨f, hf, hfCompact, hf₀, hxf⟩ := hx
  refine ⟨Complex.conjCLE ∘ f, Complex.conjCLE.contDiff.comp hf,
    hfCompact.comp_left (map_zero Complex.conjCLE), ?_,
    (stationWaveConj_apply x).trans (hxf.fun_comp Complex.conjCLE)⟩
  exact fun hz => hf₀ (tsupport_comp_subset (map_zero Complex.conjCLE) f hz)

theorem flight_radial_extend (A : flightRadialCore →ₗ[ℂ] QG.Scalar.Laboratory.FaceOneBody)
    {M : ℝ} (h : ∀ x, ‖A x‖ ≤ M * ‖x‖) :
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] QG.Scalar.Laboratory.FaceOneBody, ∀ x : flightRadialCore, U x = A x := by
  have hDense : DenseRange flightRadialCore.subtype := by
    refine stationWaveAnnular_dense.mono ?_
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨A.extendOfNorm flightRadialCore.subtype, fun x => LinearMap.extendOfNorm_eq hDense ⟨M, h⟩ x⟩

end QG.Scalar.Fields
