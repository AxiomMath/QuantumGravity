import QG.Scalar.Scattering.UpperClock.TrialRows.FieldRealization
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldIntertwines
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldInducedFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseAtoms
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCommonAtoms

/-! A common coarse coefficient for the physical spectrum and both field ends. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private coarseFreeResolution coarseFreeResolution_operator coarseFreeResolution_point
  coarseFreeEnergy_selfAdjoint coarseTrialEnergy_selfAdjoint coarseSpatialCut_measurable
  trialEnergyClamp trialEnergyClamp_bounded from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The bounded coarse free energy acts diagonally on the field families. -/
theorem fieldCoarseFreeEnergy (x : Realized c) {d : ℝ} (hd : 0 < d) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseFreeEnergy x d) := by
  apply fieldFamilies_diagonal
  intro n
  exact ⟨fun q => (trialEnergyClamp d (freeTotal c.hbar q).1 : ℂ),
    fun v => fock_energy_bounded_wave x.F (trialEnergyClamp_bounded hd) n v⟩

/-- The spatial part of the coarse decision also acts diagonally. -/
theorem fieldCoarseSpatialCut (x : Realized c) (b : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseSpatialCut x b) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  let D : Set Four := {p | ‖p.2‖ < b}
  refine ⟨fun q => if freeTotal c.hbar q ∈ D then 1 else 0, fun v => ?_⟩
  filter_upwards [x.F.particles D (coarseSpatialCut_measurable b) n v] with q hq
  change x.F.wave n (x.F.charge.P D v) q = _
  rw [hq]
  split_ifs <;> simp

namespace FieldRealization

/-- An operator on the physical space acts on a signed field closure
exactly when it has an intertwining operator on the realizing space. -/
theorem fieldAction_iff_intertwines (R : FieldRealization x) (out : Bool) (A : Op x.H) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) A ↔
      ∃ B : Op R.G, (R.signed out).Intertwines (R.signed out) A B :=
  (R.signed out).fieldAction_iff (fieldFamilies x) (R.close_iff out) A

/-- A self-adjoint operator preserving the field closure induces a
self-adjoint operator on its signed realization. -/
theorem exists_selfAdjoint_intertwines (R : FieldRealization x) (out : Bool) {A : Op x.H}
    (hA : IsSelfAdjoint A) (hAct : FieldAction out (fieldFamilies x) (fieldFamilies x) A) :
    ∃ B : Op R.G, IsSelfAdjoint B ∧ (R.signed out).Intertwines (R.signed out) A B := by
  let := times_neBot out
  obtain ⟨B, hB⟩ := (R.fieldAction_iff_intertwines out A).mp hAct
  exact ⟨B, hB.selfAdjoint hA, hB⟩

end FieldRealization

/-- A trivial eigenspace gives zero point projection in the canonical bounded spectrum. -/
theorem boundedSpectrum_point_eq_zero_of_noEigen {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T)
    (b : ℝ) (hNoEigen : ∀ v, T v = (b : ℂ) • v → v = 0) :
    (boundedSpectrum T hT).P {b} = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  let S := boundedSpectrum T hT
  let v := S.P {b} u
  have hm : MeasurableSet ({b} : Set ℝ) := measurableSet_singleton _
  have h := S.inter {b} {b} hm hm
  rw [inter_self] at h
  have hv := (eigenProjection S b v).mpr (DFunLike.congr_fun h.symm u)
  rw [boundedSpectrum_operator T hT, everywhereGraph] at hv
  exact hNoEigen v hv

private theorem fieldCoarseFreeEnergy_noEigen (x : Realized c) {b : ℝ} (hb : 0 < b)
    (v : x.H.E) (hv : coarseFreeEnergy x b v = (b : ℂ) • v) : v = 0 := by
  let S := coarseFreeResolution x b
  have h : Graph S.operator v (b • v) := by
    rw [coarseFreeResolution_operator x hb, everywhereGraph]
    exact hv
  exact ((eigenProjection S b v).mp h).symm.trans
    ((lawZero S (measurableSet_singleton b) v).mp (coarseFreeResolution_point x hb v))

/-- One positive coefficient meets the physical square budget, removes
the physical atom, and makes the joint coarse cut act on both field closures. -/
theorem exists_fieldCoarseDecision (x : Realized c) {b : ℝ} (hb : 0 < b) {C : Op x.H}
    (hC : IsSelfAdjoint C) (hact : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) C) :
    ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) • (C * C)‖ ≤ Real.exp (-b) ∧
      (boundedSpectrum (coarseTrialEnergy x b C s) (coarseTrialEnergy_selfAdjoint x hb hC s)).P {b} = 0 ∧
      ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseTrialJointCut x hb hC s) := by
  classical
  obtain ⟨R⟩ := exists_fieldRealization x
  choose E hE hEint using fun out => R.exists_selfAdjoint_intertwines out
    (coarseFreeEnergy_selfAdjoint x hb) (fieldCoarseFreeEnergy x hb out)
  choose K hK hKint using fun out => R.exists_selfAdjoint_intertwines out hC (hact out)
  let L : Option Bool → Hilbert
    | none => x.H
    | some _ => R.G
  let A : (i : Option Bool) → Op (L i)
    | none => coarseFreeEnergy x b
    | some out => E out
  let B : (i : Option Bool) → Op (L i)
    | none => C
    | some out => K out
  have hA : ∀ i, IsSelfAdjoint (A i) := fun
    | none => coarseFreeEnergy_selfAdjoint x hb
    | some out => hE out
  have hB : ∀ i, IsSelfAdjoint (B i) := fun
    | none => hC
    | some out => hK out
  let F (i : Option Bool) := boundedSpectrum (A i) (hA i)
  have hGraph (i : Option Bool) (v : (L i).E) : Graph (F i).operator v (A i v) := by
    change Graph (boundedSpectrum (A i) (hA i)).operator v (A i v)
    rw [boundedSpectrum_operator, everywhereGraph]
  have hFree (i : Option Bool) (_ : Unit) : (F i).P {b} = 0 := by
    apply boundedSpectrum_point_eq_zero_of_noEigen
    cases i with
    | none => exact fieldCoarseFreeEnergy_noEigen x hb
    | some out =>
      exact fieldInducedFree_noEigen x out R.G R.D R.dense (R.signed out) (R.signed_core out)
        hb (E out) (hE out) (hEint out)
  obtain ⟨s, hs, hCost, hAtom⟩ := exists_commonCoarseTrialCoefficient_noAtoms
    (H := L) (fun _ => inferInstance) F A B hA hB hGraph (fun _ (_ : Unit) => b) hFree
    (fun _ => Real.exp (-b)) (fun _ => Real.exp_pos _)
  refine ⟨s, hs, hCost none, hAtom none (), fun out => ?_⟩
  let := times_neBot out
  have hInt : (R.signed out).Intertwines (R.signed out) (coarseTrialEnergy x b C s)
      (E out + K out + (s : ℂ) • (K out * K out)) :=
    ((hEint out).add (hKint out)).add (((hKint out).mul (hKint out)).smul (s : ℂ))
  have hPhysical := coarseTrialEnergy_selfAdjoint x hb hC s
  have hCut := hInt.boundedSpectrum_Iio hPhysical (hInt.selfAdjoint hPhysical) b (hAtom (some out) ())
  have hEnergy : FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseTrialEnergyCut x hb hC s) :=
    (R.fieldAction_iff_intertwines out _).mpr ⟨_, hCut⟩
  exact hEnergy.comp (fieldCoarseSpatialCut x b out)

end QG.Scalar.Scattering
