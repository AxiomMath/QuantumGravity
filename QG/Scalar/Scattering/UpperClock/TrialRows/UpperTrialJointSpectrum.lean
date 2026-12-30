import QG.Scalar.Scattering.UpperClock.Operators.UpperJointTrialSpectrum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFineReserve

/-! The bounded shell trial supplies the joint four-charge on the active
region, with the full free four-charge on its orthogonal complement. -/

noncomputable section
open Set MeasureTheory Polynomial QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum_operator)
open private coarseTrialEnergy_selfAdjoint trialEnergyClamp trialEnergyClamp_preimage from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private trialSoft_active_sandwich from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

/-- Splice spectral resolutions along a common reducing projection. -/
private theorem exists_splicedSpectrum {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S F : Spectral H X) (A : Op H) (hA : IsStarProjection A)
    (hS : ∀ D, MeasurableSet D → Commute A (S.P D))
    (hF : ∀ D, MeasurableSet D → Commute A (F.P D)) :
    ∃ J : Spectral H X, ∀ D, J.P D = S.P D * A + F.P D * (1 - A) := by
  let Q := 1 - A
  have hQ := hA.one_sub
  have hAA := hA.isIdempotentElem.eq
  have hQQ := hQ.isIdempotentElem.eq
  have hAQ : A * Q = 0 := by rw [show Q = 1 - A from rfl, mul_sub, mul_one, hAA, sub_self]
  have hQA : Q * A = 0 := by rw [show Q = 1 - A from rfl, sub_mul, one_mul, hAA, sub_self]
  have hQS (D : Set X) (hD : MeasurableSet D) : Commute Q (S.P D) :=
    (Commute.one_left _).sub_left (hS D hD)
  have hQF (D : Set X) (hD : MeasurableSet D) : Commute Q (F.P D) :=
    (Commute.one_left _).sub_left (hF D hD)
  have factor {V W B C : Op H} (h : Commute B W) :
      (V * B) * (W * C) = (V * W) * (B * C) := by
    rw [mul_assoc, ← mul_assoc B W C, h.eq, mul_assoc, mul_assoc V W]
  let E : Events H X :=
    { P := fun D => S.P D * A + F.P D * Q
      unit := by rw [S.unit, F.unit, one_mul, one_mul, add_sub_cancel]
      symm := fun D hD => by
        change star (S.P D * A + F.P D * Q) = _
        rw [star_add, star_mul, star_mul, hA.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
          (S.symm _ hD).star_eq, (F.symm _ hD).star_eq, (hS _ hD).eq, (hQF _ hD).eq]
      inter := fun D B hD hB => by
        rw [S.inter _ _ hD hB, F.inter _ _ hD hB, add_mul, mul_add, mul_add,
          factor (hS _ hB), factor (hF _ hB), factor (hQS _ hB), factor (hQF _ hB),
          hAA, hQQ, hAQ, hQA, mul_zero, mul_zero, add_zero, zero_add] }
  have hEmpty (T : Spectral H X) : T.P ∅ = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (lawZero T MeasurableSet.empty v).mp measure_empty
  have h0 : E.P ∅ = 0 := by
    change S.P ∅ * A + F.P ∅ * Q = 0
    rw [hEmpty S, hEmpty F, zero_mul, zero_mul, add_zero]
  have hAdd (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n))
      (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (v : H.E) :
      HasSum (fun n => E.P (D n) v) (E.P (⋃ n, D n) v) :=
    (S.add D hD hd (A v)).add (F.add D hD hd (Q v))
  choose law hfin hmass using scalarLaw E h0 hAdd
  exact ⟨PVM.spectral ⟨E, hAdd, law, hfin, hmass⟩, fun _ => rfl⟩

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

set_option maxHeartbeats 900000 in
/-- The finite shell compression determines an active joint trial resolution.
All spatial events are the canonical ones. On the inactive summand, every
joint event is computed with the full canonical free four-charge. -/
theorem exists_shellTrialJointSpectrum {r ζ b : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C r ζ) (hb : 0 < b) (s : ℝ)
    (hActive : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    ∃ J : Spectral x.H Four,
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ U : Set ℝ, MeasurableSet U → J.P (Prod.fst ⁻¹' U) * A.active =
        (boundedShellTrialResolution x D hb s).P U * A.active) ∧
      (∀ B, MeasurableSet B → Commute A.active (J.P B)) ∧
      (∀ B, MeasurableSet B → J.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)) ∧
      J.P {p | max p.1 ‖p.2‖ < b} =
        coarseTrialJointCut x hb (D.compression_selfAdjoint (32*b)) s := by
  let E := boundedShellTrialResolution x D hb s
  let T := coarseTrialEnergy x b (D.compression (32 * b)) s
  let M := (marginal x.F.charge measurable_snd).spectral
  have hT : IsSelfAdjoint T :=
    coarseTrialEnergy_selfAdjoint x hb (D.compression_selfAdjoint (32 * b)) s
  have hE : E.operator = everywhere T := boundedSpectrum_operator T hT
  have hEP (U : Set ℝ) (V : Set Space3) (hU : MeasurableSet U) (hV : MeasurableSet V) :
      Commute (E.P U) (M.P V) :=
    boundedShellTrialResolution_spatial x D hb s hSpatial hU hV
  obtain ⟨S, hSE, hSM, hReduce⟩ := exists_boundedEnergy_spatialJoint E T hT hE M hEP
  let P := A.active
  let Q := 1 - P
  have hP : IsStarProjection P := ⟨A.projection.2, A.projection.1⟩
  have hQ := hP.one_sub
  have hPQ : P * Q = 0 := by
    change P * (1 - P) = 0
    rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]
  have hQP : Q * P = 0 := by
    change (1 - P) * P = 0
    rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]
  have hFree (B : Set Four) (hB : MeasurableSet B) : Commute P (x.F.charge.P B) :=
    active_commutes_charge x A hB
  have hTrial (U : Set ℝ) (hU : MeasurableSet U) : Commute P (E.P U) := by
    have h := (boundedShellTrialResolution_inactive x A D hb s hActive hU).1
    have h' := (Commute.one_left (E.P U)).sub_left h
    simpa only [sub_sub_cancel] using h'
  have hSR (B : Set Four) (hB : MeasurableSet B) : Commute P (S.P B) :=
    hReduce P hP hTrial (fun B hB => hFree _ (measurable_snd hB)) B hB
  obtain ⟨J, hJ⟩ := exists_splicedSpectrum S x.F.charge P hP hSR hFree
  have hJM (B : Set Space3) (hB : MeasurableSet B) :
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B) := by
    rw [hJ, hSM B hB]
    change M.P B * P + M.P B * (1 - P) = M.P B
    rw [← mul_add, add_sub_cancel, mul_one]
  have hJE (U : Set ℝ) (hU : MeasurableSet U) :
      J.P (Prod.fst ⁻¹' U) * P = E.P U * P := by
    rw [hJ, add_mul, mul_assoc, mul_assoc, hP.isIdempotentElem.eq, hQP, mul_zero, add_zero, hSE U hU]
  have hOutside (B : Set Four) :
      J.P B * Q = x.F.charge.P B * Q := by
    rw [hJ, add_mul, mul_assoc, mul_assoc, hPQ, hQ.isIdempotentElem.eq, mul_zero, zero_add]
  refine ⟨J, hJM, hJE, ?_, fun B _ => hOutside B, ?_⟩
  · intro B hB
    rw [hJ]
    exact ((hSR B hB).mul_right (Commute.refl P)).add_right
      ((hFree B hB).mul_right ((Commute.one_right P).sub_right (Commute.refl P)))
  · let U : Set ℝ := Iio b
    let B : Set Space3 := {p | ‖p‖ < b}
    have hU : MeasurableSet U := measurableSet_Iio
    have hB : MeasurableSet B := measurableSet_lt continuous_norm.measurable measurable_const
    have hCut : J.P (Prod.fst ⁻¹' U) = E.P U := by
      have hEq : J.P (Prod.fst ⁻¹' U) * Q = E.P U * Q := by
        rw [hOutside, ← x.F.totalEnergy U hU]
        symm
        have h := (boundedShellTrialResolution_inactive x A D hb s hActive hU).2
        rwa [trialEnergyClamp_preimage hb] at h
      calc
        J.P (Prod.fst ⁻¹' U) = J.P (Prod.fst ⁻¹' U) * (P + Q) := by
          rw [show P + Q = 1 from add_sub_cancel _ _, mul_one]
        _ = E.P U := by
          rw [mul_add, hJE U hU, hEq, ← mul_add,
            show P + Q = 1 from add_sub_cancel _ _, mul_one]
    have hEvent : {p : Four | max p.1 ‖p.2‖ < b} = (Prod.fst ⁻¹' U) ∩ (Prod.snd ⁻¹' B) := by
      ext p
      change (max p.1 ‖p.2‖ < b) ↔ (p.1 < b ∧ ‖p.2‖ < b)
      exact max_lt_iff
    rw [hEvent, J.inter _ _ (measurable_fst hU) (measurable_snd hB), hCut, hJM B hB]
    rfl

/-- The concrete joint trial supplied by the finite shell data retains the
four-occupation cell decisions and the installed four-particle reserve. -/
theorem exists_shellTrialJointSpectrum_fourReserve {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} (V : CellReserve.Data x M ϑ)
    {r ζ b : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C r ζ) (hb : 0 < b) (s : ℝ)
    (hActive : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    ∃ J : Spectral x.H Four,
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ U : Set ℝ, MeasurableSet U → J.P (Prod.fst ⁻¹' U) * A.active =
        (boundedShellTrialResolution x D hb s).P U * A.active) ∧
      (∀ j, UpperClock.fittedCell J M j * x.F.number.P {(4 : ℝ)} =
        RadialDelay.cellProjection x M j * x.F.number.P {(4 : ℝ)}) ∧
      (∀ j, UpperClock.fittedCell J M j * V.R4 j = V.R4 j) := by
  obtain ⟨J, hs, he, _, hOutside, _⟩ := exists_shellTrialJointSpectrum x A D hb s hActive hSpatial
  exact ⟨J, hs, he, fittedCell_fourOccupation_of_outside A J hOutside,
    fittedCell_fourReserve_of_outside A V J hOutside⟩

/-- The literal saturated soft shells supply the same joint resolution
once their bounded Wick rows preserve the exact spatial cuts. -/
theorem exists_softShellTrialJointSpectrum_fourReserve {M : RadialDelay.UpperMesh}
    (d : RadialDelay.Design c M) {a : ℝ} {m : ℕ} (A : CellRegion.Data x d.windows a m)
    {ϑ : LogMass.Cutoff} (V : CellReserve.Data x M ϑ)
    (p : ℕ → ℝ[X]) (N : ℕ → Op x.H) {ζ b : ℝ}
    (D : TrialShellBounds x.F.energy
      (fun i => if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0) (c.mass * a) ζ)
    (hb : 0 < b) (s : ℝ) (hN : ∀ i, IsSelfAdjoint (N i))
    (hSpatial : ∀ i B, MeasurableSet B → Commute (N i) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    ∃ J : Spectral x.H Four,
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ U : Set ℝ, MeasurableSet U → J.P (Prod.fst ⁻¹' U) * A.active =
        (boundedShellTrialResolution x D hb s).P U * A.active) ∧
      (∀ j, UpperClock.fittedCell J M j * x.F.number.P {(4 : ℝ)} =
        RadialDelay.cellProjection x M j * x.F.number.P {(4 : ℝ)}) ∧
      (∀ j, UpperClock.fittedCell J M j * V.R4 j = V.R4 j) := by
  apply exists_shellTrialJointSpectrum_fourReserve x A V D hb s
  · intro i
    split_ifs with hi
    · let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
      have hL := trialSoftMultiplier_selfAdjoint x d A.profiles A.a_pos A.carrierStart i
      have hAL : A.active * L = L := trialSoftMultiplier_active_support x d A hi
      exact (trialSaturatedSoftShell_support (p i) _ _ hAL
        (trialSoft_active_sandwich A.projection.1 hL hAL)).2
    · exact zero_mul _
  · intro i B hB
    split_ifs
    · exact trialSoftShell_charge x d A i (p i) (hN i) (measurable_snd hB) (hSpatial i B hB)
    · exact Commute.zero_left _

end QG.Scalar.Scattering
