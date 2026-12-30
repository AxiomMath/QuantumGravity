import QG.Scalar.Integration.Operations.PreparationLimits
import QG.Scalar.Integration.Operations.Reach

/-! Express a supplied prepared instrument on its registered oscillator input. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.OperatedLimits

variable {H K L : Hilbert} {S Y : Type}
  [MeasurableSpace S] [MeasurableSpace Y] [StandardBorelSpace S] [StandardBorelSpace Y]

private theorem inclusion_pull (J : Iso H K) (B : Op K) :
    (inclusionChannel J).pull B = isometry J B := by
  change (sandwich J.toContinuousLinearMap + sandwich (0 : Between H K)) B = _
  rw [add_apply, sandwichZero, add_zero]
  rfl

private def preparedInstrument (J : Iso H K) (I : Instrument K L S Y) : Instrument H L S Y where
  event s D := feed (inclusionChannel J) (I.event s D)
  total s := by
    change (inclusionChannel J).pull ((I.event s Set.univ).pull 1) = 1
    rw [I.total, (inclusionChannel J).total]
  countable s D hD hPair ρ B := by
    obtain ⟨σ, hσ⟩ := channelState (inclusionChannel J) ρ
    simp only [feed, ContinuousLinearMap.comp_apply, hσ]
    exact I.countable s D hD hPair σ B
  settings D hD ρ B := by
    obtain ⟨σ, hσ⟩ := channelState (inclusionChannel J) ρ
    simp only [feed, ContinuousLinearMap.comp_apply, hσ]
    exact I.settings D hD σ B

variable {c : Constants} {x : Realized c} {r : Request x.H}

/-- For a factored actual run, use the same entrance and whole instrument
on the oscillator input, with the registered placement between them. -/
theorem finiteUse_of_preparation {whole : Native.Family x r} {i : Native.Index x}
    {I : Instrument K r.port OperatedLimits.History r.outcome} {J : Iso x.H K}
    (h : PreparedAt (whole i) I J) : Nonempty (FiniteUse x r whole i) := by
  let E := x.Q.embed i.site
  obtain ⟨σ, hσ⟩ := channelState (inclusionChannel E.symm.toLinearIsometry) r.stock
  refine ⟨⟨σ, fun B => ?_, preparedInstrument (J.comp E.toLinearIsometry) I, ?_⟩⟩
  · rw [← inclusion_pull]
    exact (hσ B).symm
  intro D hD B
  rw [h D hD B]
  change isometry J ((I.event r.history D).pull B) =
    isometry E.symm.toLinearIsometry
      ((inclusionChannel (J.comp E.toLinearIsometry)).pull ((I.event r.history D).pull B))
  rw [inclusion_pull]
  apply operatorDiag
  intro v
  change ⟪v, sandwich J.toContinuousLinearMap ((I.event r.history D).pull B) v⟫_ℂ =
    ⟪v, sandwich E.symm.toLinearIsometry.toContinuousLinearMap
      (sandwich (J.comp E.toLinearIsometry).toContinuousLinearMap ((I.event r.history D).pull B)) v⟫_ℂ
  have hcancel : (J.comp E.toLinearIsometry) (E.symm v) = J v :=
    congrArg J (E.apply_symm_apply v)
  simp only [sandwichEntry, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hcancel]

/-- An actual factored family with strong entrance convergence realizes
the native request, including its oscillator registration. -/
theorem realizesPrepared {whole : Native.Family x r}
    {I : Instrument K r.port OperatedLimits.History r.outcome} {J : Native.Index x → Iso x.H K}
    {J₀ : Iso x.H K} (hP : ∀ i, PreparedAt (whole i) I (J i))
    (h₀ : PreparedAt r.proposed I J₀)
    (hJ : ∀ (v : x.H.E) (ε : ℝ), 0 < ε → Native.EventuallyBoth fun i =>
      dist (J i v) (J₀ v) < ε) : Realizes whole :=
  realizesFromWholeLimit (fun i => finiteUse_of_preparation (hP i))
    (wholeLimit_of_preparations hP h₀ hJ)

end QG.Scalar.Integration
