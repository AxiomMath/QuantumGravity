import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCountApproximation

/-! The terminal band and temporal-slot projections preserve the native
count ceiling of the original new wave, including the unresolved outcome. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Witness QG.Boson QG.Scalar.Microscopic
open QG.Recognition hiding damp
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Evaporation.ClockJoinTerminalCount

open ClockJoinReachedCount ClockJoinCountTransport ClockJoinCountApproximation
open ClockJoinCountWindow ClockJoinPlacedCountWindow
open QG.Scalar.Records (swapLegs)
open private free_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private projection_norm_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private damp dampSymbol dampSymbol_bb damp_exp ρ from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCountWindow
open private indicator_amplitude from QG.Canonical.BlackHoles.PartnerSplit

local notation "ratio" => (ρ : ℂ)

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

private theorem damp_selfAdjoint : IsSelfAdjoint (damp x) := by
  change (damp x).adjoint = damp x
  unfold damp
  rw [boundedAdj _ dampSymbol_bb]
  congr 1
  ext u
  simp [dampSymbol]

private theorem bandPart_valid (lines : Finset ℕ) {f : Amp} (hf : Amplitude f) :
    Amplitude (ExitBands.bandPart c d lines f) := by
  apply indicator_amplitude _ hf
  apply MeasurableSet.preimage _ (continuous_const.mul continuous_norm).measurable
  apply Finset.measurableSet_biUnion
  intro l _
  exact measurableSet_Ioo.preimage ((continuous_id.sub continuous_const).div_const _).measurable

private theorem slotPart_valid (E : ExitBands.Data g P) (a : ℕ) (f : Amp) :
    Amplitude (ExitBands.slotPart c H d E.lines a f) := by
  unfold ExitBands.slotPart
  suffices ∀ J : Finset ℕ, J ⊆ E.lines → Amplitude
      (∑ l ∈ J, pairAmp (ExitBands.monopoleAt c H d a l) f • ExitBands.monopoleAt c H d a l) from
    this E.lines (Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using (zero_amplitude : Amplitude (0 : Amp))
  | @insert l J hl ih =>
    intro h
    rw [Finset.sum_insert hl]
    exact amplitude_add (amplitude_smul _ (E.amplitude a l (h (Finset.mem_insert_self _ _))))
      (ih fun j hj => h (Finset.mem_insert_of_mem hj))

private theorem bandPart_smul (lines : Finset ℕ) (f : Amp) :
    ExitBands.bandPart c d lines (ratio • f) = ratio • ExitBands.bandPart c d lines f := by
  funext k a
  by_cases hk : k ∈ frequency c ⁻¹' ExitBands.bands d lines <;>
    simp [ExitBands.bandPart, hk]

private theorem slotPart_smul (lines : Finset ℕ) (a : ℕ) (f : Amp) :
    ExitBands.slotPart c H d lines a (ratio • f) = ratio • ExitBands.slotPart c H d lines a f := by
  simp only [ExitBands.slotPart, pair_smul_right, Finset.smul_sum, smul_smul]

private theorem phase_damp_inner (part : Amp → Amp)
    (hValid : ∀ f, Amplitude f → Amplitude (part f))
    (hScale : ∀ f, part (ratio • f) = ratio • part f)
    (t : ℝ) {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    ⟪damp x v, x.F.expVec (ExitBands.phase part t f)⟫_ℂ =
      ⟪v, x.F.expVec (ExitBands.phase part t (ratio • f))⟫_ℂ := by
  have hAdj : (damp x).adjoint = damp x := damp_selfAdjoint
  have hf' : Amplitude (ExitBands.phase part t f) :=
    amplitude_add hf (amplitude_smul _ (hValid f hf))
  rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, damp_exp x hf']
  congr 2
  rw [ExitBands.phase, ExitBands.phase, hScale, smul_add, smul_comm ratio]

private theorem terminalSector_damp (E : ExitBands.Data g P) {a : ℕ} {v : x.H.E}
    (h : ExitBands.Sector E a v) : ExitBands.Sector E a (damp x v) := by
  intro t f hf
  have hAdj : (damp x).adjoint = damp x := damp_selfAdjoint
  have hRaw : ⟪damp x v, x.F.expVec f⟫_ℂ = ⟪v, x.F.expVec (ratio • f)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, damp_exp x hf]
  rw [hRaw]
  exact ⟨(phase_damp_inner (ExitBands.bandPart c d E.lines) (fun _ => bandPart_valid E.lines)
      (bandPart_smul E.lines) t hf v).trans (h t _ (amplitude_smul ratio hf)).1,
    (phase_damp_inner (ExitBands.slotPart c H d E.lines a) (fun w _ => slotPart_valid E a w)
      (slotPart_smul E.lines a) t hf v).trans (h t _ (amplitude_smul ratio hf)).2⟩

private theorem commute_of_fixed_range {U T : Op x.H} (hU : Body.project U) (hT : IsSelfAdjoint T)
    (h : ∀ v, U v = v → U (T v) = T v) : Commute U T := by
  have hUT : U * (T * U) = T * U := by
    ext v
    exact h (U v) (DFunLike.congr_fun hU.2 v)
  have hTU : U * (T * U) = U * T := by
    simpa only [star_mul, hU.1.star_eq, hT.star_eq, mul_assoc] using congrArg star hUT
  exact hTU.symm.trans hUT

section Exit

variable {w : Field x} {f : Factors x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {O : QG.Canonical.BH.IdleLaw.Opening B s}

open QG.Canonical.BH.IdleLaw (Exit)

private theorem exitSome_commute (E : Exit O) (a : ℕ) : Commute (E.Z (some a)) (damp x) := by
  by_cases ha : (a : ℝ) ≤ (r s.1) ^ 3
  · apply commute_of_fixed_range (E.resolve.1 _) damp_selfAdjoint
    intro z hz
    exact (E.decode a ha _).mpr (terminalSector_damp E.bands ((E.decode a ha _).mp hz))
  · rw [E.dates a (lt_of_not_ge ha)]
    exact Commute.zero_left _

/-- All terminal outcomes retain the exact native number window. The
unresolved outcome is handled with the full projection resolution. -/
theorem finiteCount_exit (E : Exit O) (l : Option ℕ) {N : ℕ} {v : x.H.E}
    (hv : finiteCount x N v) : finiteCount x N (E.Z l v) := by
  apply finiteCount_of_commute_damp (U := E.Z l) _ hv
  intro u
  cases l with
  | some a => exact DFunLike.congr_fun (exitSome_commute E a).eq u
  | none =>
    have hLeft := E.resolve.2.2 (damp x u)
    have hRight := (damp x).hasSum (E.resolve.2.2 u)
    let diff := fun l => E.Z l (damp x u) - damp x (E.Z l u)
    have hDiff : HasSum diff 0 := by
      simpa only [diff, sub_self] using hLeft.sub hRight
    have hZero (l : Option ℕ) (hl : l ∉ ({none} : Finset (Option ℕ))) : diff l = 0 := by
      cases l with
      | none => simp at hl
      | some a => exact sub_eq_zero.mpr (DFunLike.congr_fun (exitSome_commute E a).eq u)
    exact sub_eq_zero.mp (by simpa using (tsum_eq_sum hZero).symm.trans hDiff.tsum_eq)

/-- The departed before-merge row preserves a reached count window
through the literal exit measurement, free date and controlled axes. -/
theorem finiteCount_departedMoving (E : Exit O) (outcome : Option ℕ) (i : Fin 3) (b : ℝ)
    (v : O.transport.K.E) {N : ℕ}
    (hv : finiteCount x N (O.transport.lastSector O.turn b i v))
    {g : Mat3} (hg : spinFrame g) (a : PartnerFrame.Signs) :
    finiteCount x N (O.axes.rotate g a
      (QG.Canonical.BH.IdleLaw.moving O E (.departed i outcome) b none v)) := by
  apply finiteCount_controlledRotation O.axes hg a
  exact finiteCount_free (finiteCount_exit E outcome hv) (c.length * b)

private def departedFlight (E : Exit O) (outcome : Option ℕ) (b : ℝ)
    (g : Mat3) (a : PartnerFrame.Signs) : Op x.H :=
  (unitaryOp (O.axes.rotate g a)).comp ((x.F.free (c.length * b)).comp (E.Z outcome))

private theorem departedFlight_le (E : Exit O) (outcome : Option ℕ) (b : ℝ)
    (g : Mat3) (a : PartnerFrame.Signs) (v : x.H.E) : ‖departedFlight E outcome b g a v‖ ≤ ‖v‖ := by
  change ‖O.axes.rotate g a (x.F.free (c.length * b) (E.Z outcome v))‖ ≤ ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  exact (free_le _ _).trans (projection_norm_le _ (E.resolve.1 outcome) _)

/-- On the native joined input the actual departed column pays at most
the real-age last-sector discrepancy times the norm of the old row.
The reference may be any original strong exit in the certified count window. -/
theorem departedPair_cutoff_error (E : Exit O) (outcome : Option ℕ) (i : Fin 3) (b : ℝ)
    (v : O.transport.K.E) {g : Mat3} (hg : spinFrame g) (a : PartnerFrame.Signs)
    {Nold Nnew cap : ℕ} (hcap : Nold + Nnew ≤ cap)
    {old ref : x.H.E} (hold : finiteCount x Nold old) (href : finiteCount x Nnew ref) :
    let J := openingWaveCombine x B.H s
    let u := J.joint.pair old (O.axes.rotate g a
      (QG.Canonical.BH.IdleLaw.moving O E (.departed i outcome) b none v))
    ‖u - nativeJointCutoff x B.H s cap u‖ ≤
      ‖old‖ * ‖O.transport.lastSector O.turn b i v - ref‖ := by
  let J := openingWaveCombine x B.H s
  let L := departedFlight E outcome b g a
  let u := J.joint.pair old (L (O.transport.lastSector O.turn b i v))
  let w := J.joint.pair old (L ref)
  have hw : nativeJointCutoff x B.H s cap w = w :=
    nativeJointCutoff_pair_of_finiteCount x B.H s hcap hold
      (finiteCount_controlledRotation O.axes hg a (finiteCount_free (finiteCount_exit E outcome href) _))
  refine (nativeJointCutoff_error_le x B.H s cap (v := u) hw).trans ?_
  have hDiff : u - w = J.joint.pair old (L (O.transport.lastSector O.turn b i v - ref)) := by
    change pairWith (swapLegs J.joint) old (L (O.transport.lastSector O.turn b i v)) -
      pairWith (swapLegs J.joint) old (L ref) =
        pairWith (swapLegs J.joint) old (L (O.transport.lastSector O.turn b i v - ref))
    simp only [map_sub]
  rw [hDiff, pairNorm]
  exact mul_le_mul_of_nonneg_left (departedFlight_le E outcome b g a _) (norm_nonneg _)

end Exit

end QG.Scalar.Evaporation.ClockJoinTerminalCount
