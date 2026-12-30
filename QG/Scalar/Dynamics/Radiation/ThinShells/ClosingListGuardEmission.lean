import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily
import QG.Scalar.Integration.Emission.RegisteredPolygonSlots
import QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure

/-! The marked emission and inverse clock rotation fix the soft guard vectors. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Scalar.Fields
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevels physicalLevel_reads)

namespace QG.Scalar.Dynamics.Radiation

open private occupied_high from QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

theorem sharp_guard_emission {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (L : QG.Scalar.Integration.Marked.Opening O) (H : L.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    {C : ℝ} (hTuples : QG.Scalar.Integration.RegisteredEmission.PhysicalTuples (elementaryInputs c).witness
      C n L.generators.generators)
    {v : completedHilbert.E}
    (hCount : ∀ m, ∀ᵐ k ∂volume, ∀ σ,
      (elementaryInputs c).witness.F.wave m v k σ ≠ 0 → 6 < m)
    (hSmall : ∀ m, ∀ᵐ k ∂volume, ∀ σ,
      (elementaryInputs c).witness.F.wave m v k σ ≠ 0 → ∀ j, frequency c (k j) ≤ 1)
    (hQ : ∀ j, O.Q j v = 0) :
    (L.family H P).emission.map v = v ∧ (L.family H P).clockRotation.map.symm v = v := by
  let x := (elementaryInputs c).witness
  have hRadial (out : Bool) (d j : ℕ) : (physicalLevels L.sources out).level d j v = 0 := by
    apply projection_annihilates_of_inner ((physicalLevels L.sources out).projection d j)
    exact inner_eq_zero_of_vacancy_count (x := x) hCount (physicalLevel_reads L.sources out d j v)
  have hAdmitted (d j : ℕ) : L.bank.source.level d (j, true) v = 0 := by
    let pairing := innerSL ℂ (v : x.H.E)
    have hGen : Submodule.span ℂ (L.generators.generators d j) ≤ pairing.toLinearMap.ker := by
      apply Submodule.span_le.mpr
      intro u hu
      change ⟪v, u⟫_ℂ = 0
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, placed⟩ := hTuples d j u hu
      apply inner_eq_zero_of_wave_disjoint (x := x)
      intro m
      filter_upwards [hSmall m, placed.1 m] with k hk hu σ hσ
      by_contra hne
      obtain ⟨i, hi⟩ := occupied_high (hu σ hne)
      exact hi.not_ge (hk σ hσ i)
    have hProj := L.bank.source.projection d (j, true)
    apply projection_annihilates_of_inner hProj
    apply closure_minimal hGen pairing.isClosed_ker
    apply (L.generators.enclosure d j _).mp
    exact DFunLike.congr_fun hProj.2 v
  change QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary L.bank v = v ∧
    (QG.Scalar.Microscopic.PhysicalClockFactor.unitary (L.clock P)).symm v = v
  constructor
  · refine (QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary_fixes_complement L.bank v ?_ (hRadial true)).1
    rintro d ⟨j, side⟩
    cases side
    · rw [L.bank.defectLevel]
      exact hRadial false d j
    · exact hAdmitted d j
  · refine (QG.Scalar.Microscopic.PhysicalClockFactor.fixes_complement (L.clock P) v ?_).2
    intro j
    refine ⟨hQ j, ?_⟩
    let z : (elementaryInputs c).witness.H.E := v
    change (QG.Scalar.Microscopic.PhysicalClockFactor.image (L.clock P) j).adjoint z = 0
    have hZero : (physicalLevels L.sources true).level 0 j z = 0 := hRadial true 0 j
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right, inner_zero_right, QG.Scalar.Microscopic.PhysicalClockFactor.image_apply,
      ← (L.clock P).targetHead j w, ← adjoint_inner_right,
      ((physicalLevels L.sources true).projection 0 j).1.adjoint_eq, hZero, inner_zero_right]

end QG.Scalar.Dynamics.Radiation
