import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMiddleEvolution

/-! The exact screened Wick cutoff operators in the common rest representation. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private cut cut_apply from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private cut_as_fixedTotalOccupationCut fixedTotalOccupationCoreElement_cut
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

private theorem occupationCut_idem {P : Four} {hP : P ∈ futureCone}
    (N : ℕ) (u : FixedTotalOccupationSum P hP) :
    fixedTotalOccupationCut N (fixedTotalOccupationCut N u) = fixedTotalOccupationCut N u := by
  ext n
  change fixedTotalOccupationCut N (fixedTotalOccupationCut N u) n = fixedTotalOccupationCut N u n
  rw [fixedTotalOccupationCut_apply, fixedTotalOccupationCut_apply]
  split_ifs <;> rfl

/-- The literal Wick matrix elements uniquely determine a physical
cutoff operator, and its range is supported in that cutoff. -/
theorem fixedTotalWickCut_supported {P : Four} {hP : P ∈ futureCone}
    (M : BlockLaw) (N : ℕ) (T : Op (fixedTotalOccupationSumHilbert P hP))
    (hT : ∀ (u v : FixedTotalOccupationSum P hP),
      ⟪v,T u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v))
    (u : FixedTotalOccupationSum P hP) :
    fixedTotalOccupationCut N (T u) = T u := by
  apply ext_inner_left ℂ
  intro v
  have hC : ⟪v, fixedTotalOccupationCut N (T u)⟫_ℂ =
      ⟪fixedTotalOccupationCut N v, T u⟫_ℂ := inner_fixedTotalWeightCut_swap 0 le_rfl N v (T u)
  rw [hC, hT, hT, ← fixedTotalOccupationCoreElement_cut,
    ← fixedTotalOccupationCoreElement_cut]
  have hc : (cut N (fixedTotalOccupationCut N v) : FixedTotalOccupationSum P hP) = cut N v := by
    simpa only [cut_as_fixedTotalOccupationCut] using occupationCut_idem N v
  rw [Subtype.ext hc]

theorem fixedTotalWickCut_unique {P : Four} {hP : P ∈ futureCone}
    (M : BlockLaw) (N : ℕ) (T V : Op (fixedTotalOccupationSumHilbert P hP))
    (hT : ∀ (u v : FixedTotalOccupationSum P hP),
      ⟪v,T u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v))
    (hV : ∀ (u v : FixedTotalOccupationSum P hP),
      ⟪v,V u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v)) : T = V := by
  apply ContinuousLinearMap.ext
  intro u
  exact ext_inner_left ℂ fun v => (hT u v).trans (hV u v).symm

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

/-- Transport a finite physical Wick matrix to the same rest occupation
spaces as the exact dressed exit. -/
def fixedTotalWickCutToRest (P : Four) (hP : P ∈ futureCone)
    (T : Op (fixedTotalOccupationSumHilbert P hP)) : Op H₀ :=
  let e := fixedTotalOccupationSumUnitary P hP
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap)

theorem fixedTotalWickCutToRest_pairing {P : Four} {hP : P ∈ futureCone}
    (M : BlockLaw) (N : ℕ) (T : Op (fixedTotalOccupationSumHilbert P hP))
    (hT : ∀ (u v : FixedTotalOccupationSum P hP),
      ⟪v,T u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v))
    (u v : RestSum) :
    ⟪v,fixedTotalWickCutToRest P hP T u⟫_ℂ = fixedTotalLiftElement M P N
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  let e := fixedTotalOccupationSumUnitary P hP
  change ⟪v,e.symm (T (e u))⟫_ℂ = _
  rw [← e.inner_map_map v _, e.apply_symm_apply]
  exact hT (e u) (e v)

theorem fixedTotalWickCutToRest_supported {P : Four} {hP : P ∈ futureCone}
    (M : BlockLaw) (N : ℕ) (T : Op (fixedTotalOccupationSumHilbert P hP))
    (hT : ∀ (u v : FixedTotalOccupationSum P hP),
      ⟪v,T u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v))
    (u : RestSum) :
    fixedTotalOccupationCut N (fixedTotalWickCutToRest P hP T u) = fixedTotalWickCutToRest P hP T u := by
  let e := fixedTotalOccupationSumUnitary P hP
  apply e.injective
  change e (fixedTotalWeightCut 0 le_rfl N (e.symm (T (e u)))) = e (e.symm (T (e u)))
  rw [← fixedTotalWeightCut_sumUnitary P hP, e.apply_symm_apply]
  exact fixedTotalWickCut_supported M N T hT (e u)

end QG.Scalar.Scattering
