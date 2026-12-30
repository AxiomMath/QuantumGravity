import QG.Canonical.NativeNetwork

/-! Exact chronological native pilot factorization at each retained record. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotBranches

open QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

private theorem oneKraus_comp_mul (A B : Op x.H) :
    oneKraus A ∘ oneKraus B = oneKraus (B * A) := by
  funext O
  change A.adjoint.comp ((B.adjoint.comp (O.comp B)).comp A) =
    (B.comp A).adjoint.comp (O.comp (B.comp A))
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

private theorem pullOp_eq_oneKraus (U : Unitary x.H x.H) :
    pullOp U = oneKraus (unitaryOp U) := by
  funext O
  have h : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  change ((unitaryOp U.symm).comp O).comp (unitaryOp U) = _
  rw [← h, ContinuousLinearMap.comp_assoc]
  rfl

/-- Every retained outcome lies inside the exact range for its history,
including the sole outcome zero after a veto. -/
theorem outcome_mem_range (r : ↥T.records) (i : Fin 6) :
    r.val i ∈ Finset.range (PilotAdmission.resultCount T i (prefixRecord r.val i)) := by
  have hr := (T.all r.val).mp r.property i
  apply Finset.mem_range.mpr
  unfold PilotAdmission.resultCount
  rw [T.authorized_prefix]
  by_cases h : T.authorized i r.val
  · rw [ite_eq_left h, ← T.adaptive]
    rwa [ite_eq_left (show T.permit i r.val = true ∧ ∀ j < i, T.permit j r.val = true from h)] at hr
  · rw [ite_eq_right h]
    rw [ite_eq_right (show ¬ (T.permit i r.val = true ∧ ∀ j < i, T.permit j r.val = true) from h)] at hr
    omega

/-- The native instrument uses one coherent sum within a phase outcome and
keeps different outcomes as distinct branches. -/
theorem retained_singleton {F : NativePilot.Flights T} {I : NativePilot.Instruments x}
    (h : NativePilot.InstrumentLaw T F I) (κ : Native.Index x)
    (r : ↥T.records) (i : Fin 6) :
    ((I κ i).event (PilotAdmission.history i r.val) {r.val i}).pull.toFun =
      oneKraus (NativePilot.branch T F κ i
        ⟨prefixRecord r.val i, Finset.mem_image_of_mem _ r.property⟩ (r.val i)) := by
  funext B
  change ((I κ i).event (PilotAdmission.history i r.val) {r.val i}).pull B = _
  rw [NativePilot.retainedEvent T h κ i r _ (MeasurableSet.singleton _) B]
  dsimp only
  rw [Finset.sum_eq_single_of_mem (r.val i) (outcome_mem_range r i)]
  · simp
  · intro m _ hm
    simp [hm]

def stage (F : NativePilot.Flights T) (κ : Native.Index x)
    (r : ↥T.records) (i : Fin 6) : Op x.H :=
  let previous := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r.val).stop
  NativePilot.branch T F κ i
    ⟨prefixRecord r.val i, Finset.mem_image_of_mem _ r.property⟩ (r.val i) *
    unitaryOp (κ.wait (L * ((T.arms i r.val).start - previous)))

def outcome (F : NativePilot.Flights T) (κ : Native.Index x)
    (r : ↥T.records) : Op x.H :=
  (List.ofFn (stage F κ r)).foldr (fun A B => B * A)
    (unitaryOp (κ.wait (L * (T.finish - (T.arms 5 r.val).stop))))

private theorem fold_pulls (l : List (Op x.H)) (A : Op x.H) :
    (l.map oneKraus).foldr Function.comp (oneKraus A) =
      oneKraus (l.foldr (fun R S => S * R) A) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons, List.foldr_cons, ih, oneKraus_comp_mul]

/-- The exact record action combines the interstage waits, singleton
branches and the final signed wait in chronological order. -/
theorem completePull_eq_oneKraus {F : NativePilot.Flights T} {I : NativePilot.Instruments x}
    (h : NativePilot.InstrumentLaw T F I) (κ : Native.Index x)
    (r : ↥T.records) :
    NativePilot.completePull T I κ r.val = oneKraus (outcome F κ r) := by
  have hstage (i : Fin 6) : NativePilot.eventPull T I κ r.val i = oneKraus (stage F κ r i) := by
    unfold NativePilot.eventPull NativePilot.interstageWait stage
    rw [pullOp_eq_oneKraus]
    change _ ∘ ((I κ i).event (PilotAdmission.history i r.val) {r.val i}).pull.toFun = _
    rw [retained_singleton h κ r i, oneKraus_comp_mul]
  unfold NativePilot.completePull outcome
  rw [show NativePilot.eventPull T I κ r.val = oneKraus ∘ stage F κ r from funext hstage]
  rw [← List.map_ofFn, pullOp_eq_oneKraus]
  exact fold_pulls _ _

/-- A single history retains all its outcomes with total squared column
norm equal to the squared norm entering that history. -/
theorem stage_normalized {F : NativePilot.Flights T} {I : NativePilot.Instruments x}
    (h : NativePilot.InstrumentLaw T F I) (κ : Native.Index x) (i : Fin 6)
    (r : NativePilot.Prefix T i) (v : x.H.E) :
    ∑ m ∈ Finset.range (PilotAdmission.resultCount T i r.val),
      ‖NativePilot.branch T F κ i r m v‖ ^ 2 = ‖v‖ ^ 2 := by
  have htotal := h κ i r Set.univ MeasurableSet.univ (1 : Op x.H)
  rw [(I κ i).total] at htotal
  simp only [Set.mem_univ, ite_true] at htotal
  have hread := congrArg (fun A : Op x.H => ⟪v, A v⟫_ℂ) htotal
  simp only [one_apply_eq_self, sum_apply, inner_sum, oneKraus,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hread
  simpa only [Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_pow] using (congrArg Complex.re hread).symm

/-- The native final reading with the original record-dependent receiver
is exactly the sum of its unnormalized complete pilot branches. -/
theorem nativeCollect_eq {S : History → Tangent} {k : QG.ScalarModel.Shares.Scale N}
    {A : Slots P k}
    (D : Reader w S A T) {F : NativePilot.Flights T} {I : NativePilot.Instruments x}
    (h : NativePilot.InstrumentLaw T F I) (drive : NativeStation.Reader.Drive D)
    (κ : Native.Index x) (M : Mask) :
    NativeNetwork.nativeCollect D I drive κ M =
      NativeNetwork.finalRead D (fun r =>
        if hr : r ∈ T.records then oneKraus (outcome F κ ⟨r, hr⟩) else 0)
        (fun r => (drive κ M r).U (L * P.time)) := by
  funext B
  unfold NativeNetwork.nativeCollect NativeNetwork.finalRead
  apply Finset.sum_congr rfl
  intro r _
  simp only [dite_eq_left r.property, completePull_eq_oneKraus h]

end QG.Scalar.Laboratory.NativePilotBranches
