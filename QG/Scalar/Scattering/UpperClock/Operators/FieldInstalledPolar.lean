import QG.Scalar.Scattering.Reserves.FieldPhysicalPolar
import QG.Scalar.Scattering.Transport.FieldFittedTarget
import QG.Scalar.Scattering.Transport.FieldReserveData
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

/-! The installed polar on each active count cell has just split and
radial outputs, up to a norm error vanishing at the specified end. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical
open scoped Topology
namespace QG.Scalar.Scattering
open RadialDelay UpperClock LogMass
open QG.Scalar.Integration (upperCountClass)
open private mul_initial_of_projection projection_norm_le_one
  from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion
open private CellReserve.Data.fourClosed CellReserve.Data.largeClosed
  from QG.Canonical.CellReserve
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}

private theorem discard_commutes {H : Hilbert} {T U W P : Op H}
    (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U)
    (hi : W.adjoint * W = T) (hf : W * W.adjoint = U) {a : ℝ} (ha : 0 < a)
    (hP : IsStarProjection P) (h : Commute W P) :
    Commute (W * (T - goodOverlap T U hT hU a)) P := by
  have hw : Commute W.adjoint P := by
    change star W * P = P * star W
    simpa only [star_mul, hP.isSelfAdjoint.star_eq] using congrArg star h.symm.eq
  have ht : Commute T P := hi ▸ hw.mul_left h
  have hu : Commute U P := hf ▸ h.mul_left hw
  exact h.mul_left (ht.sub_left (fittedPartial_commutes_class T U hT hU P hP ht hu ha).1)

private theorem discard_bound {H : Hilbert} {T W Q : Op H}
    (hT : CellFrame.IsProjection T) (hQ : CellFrame.IsProjection Q)
    (hi : W.adjoint * W = T) : ‖W * (T - Q)‖ ≤ 1 := by
  have hc : CellFrame.IsProjection (1 - Q) := by
    refine ⟨show star (1 - Q) = 1 - Q by rw [star_sub, star_one, hQ.1.star_eq], ?_⟩
    rw [sub_mul, one_mul, mul_sub, mul_one, hQ.2, sub_self, sub_zero]
  have hw : ‖W‖ ≤ 1 := by
    have he : ‖W‖ * ‖W‖ = ‖T‖ := by
      rw [← ContinuousLinearMap.norm_adjoint_comp_self, ← hi]
      rfl
    have hb := projection_norm_le_one hT
    by_contra! h
    nlinarith
  have he : W * (T-Q) = W * (1-Q) := by
    rw [mul_sub, mul_initial_of_projection hT hi, mul_sub, mul_one]
  rw [he]
  exact (norm_mul_le _ _).trans ((mul_le_mul hw (projection_norm_le_one hc)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem discard_lane {V : CellReserve.Data x M ϑ} {j : ℕ} (m : Option ℕ)
    (hm : m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ))) {D : Op x.H}
    (h : m.elim (V.R4 j) (V.Rlarge j) * D = D) :
    (∀ v, D v ∈ V.fourSpace j) ∨
      ∃ n : ℕ, (V.blocks.d j)^8 < (n : ℝ) ∧ ∀ v, D v ∈ V.largeSpace j n := by
  cases m with
  | none =>
    let := (CellReserve.Data.fourClosed V j).completeSpace_coe
    exact .inl fun v => Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun h v)
  | some n =>
    let := (CellReserve.Data.largeClosed V j n).completeSpace_coe
    exact .inr ⟨n,hm,fun v => Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun h v)⟩

set_option maxHeartbeats 800000 in
/-- It suffices to transport the full polar, with the common non-atomic
threshold. The actual splice introduces a radial output and a vanishing
input correction. -/
theorem fieldInstalledPolar (x : Realized c) (d : Design c M)
    (C : CellReserve.Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres)
    (A : CellRegion.Data x d.windows C.a C.trialPower) (J : Spectral x.H Four)
    (j : ℕ) (m : Option ℕ) (hj : C.active j)
    (hm : m.elim True (fun n => (C.d j)^8 < (n : ℝ))) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (W : Op x.H) (hW : InstalledFittedPolar d (physicalReserveData x C ϑ hres) A J j m a W) :
    let V := physicalReserveData x C ϑ hres
    let T := fittedProjection d V A * upperCountClass x C j m * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x C j m * cellProjection x M j
    ∀ (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U) (out : Bool),
      FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedPartial T U hT hU a) →
      FieldAction out (fieldFamilies x) (fieldFittedTarget V) W := by
  intro V T U hT hU out hB
  let Q := goodOverlap T U hT hU a
  let B := fittedPartial T U hT hU a
  let D := W * (T - Q)
  let R := W * Q - B
  obtain ⟨hLane, hError⟩ := fieldPhysicalPolar x d C ϑ hres A J j m hj hm ha W hW hT hU
  obtain ⟨_,_,_,_,_,_,hi,hf,he,_,_,_,_,_,hVac,_⟩ := hW
  change W.adjoint * W = T at hi
  change W * W.adjoint = U at hf
  change m.elim (V.R4 j) (V.Rlarge j) * D = D at hLane
  change R * V.R j = R at hError
  have hD : FieldReserveMap V j D := by
    refine ⟨discard_bound hT (goodOverlap_projection T U hT hU a) hi, ?_, ?_, hj,
      discard_lane (V := V) (j := j) (D := D) m hm hLane⟩
    · intro Z hZ
      have hmZ : MeasurableSet (Prod.snd ⁻¹' Z : Set Four) := measurable_snd hZ
      refine discard_commutes hT hU hi hf ha.1 ?_ (he.1 Z hZ)
      refine ⟨?_, x.F.charge.symm _ hmZ⟩
      change x.F.charge.P _ * x.F.charge.P _ = _
      rw [← x.F.charge.inter _ _ hmZ hmZ, inter_self]
    · refine discard_commutes hT hU hi hf ha.1 ?_ hVac
      have hN := measurableSet_singleton (0 : ℝ)
      refine ⟨?_, x.F.number.symm _ hN⟩
      change x.F.number.P _ * x.F.number.P _ = _
      rw [← x.F.number.inter _ _ hN hN, inter_self]
  have hSplit : W = B + D + R := by
    dsimp only [R,D]
    rw [mul_sub, mul_initial_of_projection hT hi]
    abel
  have hR : FieldAction out (fieldFamilies x) (fieldFittedTarget V) R := by
    apply FieldAction.families
    intro k e v
    apply fieldClose_zero
    have hl := (R.continuous.tendsto 0).comp ((fieldReserveData V j e v).mono_left (times_le_cocompact out))
    rw [map_zero] at hl
    exact hl.congr fun t => DFunLike.congr_fun hError (e.family x v t)
  have hB' : FieldAction out (fieldFamilies x) (fieldFittedTarget V) B :=
    fun u hu => fieldFamilies_to_fitted V (hB u hu)
  have hD' : FieldAction out (fieldFamilies x) (fieldFittedTarget V) D :=
    fun _ hu => fieldClose_base out (FieldFitted.radial hD hu)
  rw [hSplit]
  exact (hB'.add hD').add hR

end QG.Scalar.Scattering
