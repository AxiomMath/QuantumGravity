import QG.Canonical.Stations
import QG.Recognition.Readings

/-! Quantitative placement loss on the original occupied pilot record law. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition
open ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {k : Scale N}
  {A : Slots P k} {T : PilotPlan w P N L C}

private theorem pilotPlacement_probability_nonneg (σ : State x.H) (r : Record) :
    0 ≤ T.probability σ r := by
  apply HasSum.nonneg _ (Complex.hasSum_re (readSum σ ((T.outcome r).adjoint * T.outcome r)))
  intro j
  exact (T.outcome r).isPositive_adjoint_comp_self.re_inner_nonneg_right (σ.vec j)

/-- On a record for which the final estimate and each powered prediction
are within half of the same tolerance, a common robust flight and row
test at that tolerance suffices for geometric placement. -/
theorem reader_goodPlacement_of_robustPrograms (D : Reader w S A T)
    (β : P.box) (M : Mask) (r : Record) {η : ℝ} (hη : 0 ≤ η)
    (hClose : ‖(T.estimate r).val - β.val‖ ≤ η/2)
    (hPrefix : ∀ i, T.authorized i r →
      ‖(T.predict i r).val - (T.estimate r).val‖ ≤ η/2)
    (hFlight : ∀ i, T.authorized i r → ∀ γ : P.box,
      ‖(T.predict i r).val - γ.val‖ ≤ η →
        Flight P T.disk (T.arms i r) N C γ (T.sites i r))
    (hRows : ∀ i, rowEnabled T D.date D.allow M r i → ∀ γ : P.box,
      ‖(T.estimate r).val - γ.val‖ ≤ η → D.rowSupported γ r i) :
    T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i := by
  refine ⟨fun i hi => hFlight i hi β ?_,fun i hi => hRows i hi β ?_⟩
  · calc
      ‖(T.predict i r).val - β.val‖ =
          ‖((T.predict i r).val - (T.estimate r).val) + ((T.estimate r).val - β.val)‖ :=
        congrArg norm (by abel)
      _ ≤ ‖(T.predict i r).val - (T.estimate r).val‖ + ‖(T.estimate r).val - β.val‖ :=
        norm_add_le _ _
      _ ≤ η/2 + η/2 := add_le_add (hPrefix i hi) hClose
      _ = η := by ring
  · exact hClose.trans (by linarith)

/-- The union of vetoed and exceptional records is charged on the native
law. The estimator tail is charged only on the complement of that union. -/
theorem reader_placementLoss_le_recordTail (D : Reader w S A T)
    (β : P.box) (M : Mask) (σ : State x.H) (exceptional : Record → Prop) (τ : ℝ)
    (hGood : ∀ r ∈ T.records, 0 < T.probability σ r → ¬D.vetoed M r → ¬exceptional r →
      ‖(T.estimate r).val - β.val‖ ≤ τ →
        T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i) :
    D.placementLoss β M σ ≤
      (∑ r ∈ T.records, if D.vetoed M r ∨ exceptional r then T.probability σ r else 0) +
      ∑ r ∈ T.records,
        if ¬(D.vetoed M r ∨ exceptional r) ∧ τ < ‖(T.estimate r).val - β.val‖
        then T.probability σ r else 0 := by
  rw [Reader.placementLoss, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hp := pilotPlacement_probability_nonneg (T := T) σ r
  have hMax : (if D.badPlacement β M r then T.probability σ r else 0) ≤ T.probability σ r := by
    split
    · exact le_rfl
    · exact hp
  by_cases hE : D.vetoed M r ∨ exceptional r
  · simpa [hE] using hMax
  by_cases hTail : τ < ‖(T.estimate r).val - β.val‖
  · simpa [hE,hTail] using hMax
  have hNoTail : ¬ (¬(D.vetoed M r ∨ exceptional r) ∧ τ < ‖(T.estimate r).val - β.val‖) :=
    fun h => hTail h.2
  simp only [ite_eq_right hE,ite_eq_right hNoTail,add_zero]
  rcases hp.eq_or_lt with hp₀ | hpPos
  · simp [← hp₀]
  have hFit := hGood r hr hpPos (fun h => hE (Or.inl h)) (fun h => hE (Or.inr h))
    (le_of_not_gt hTail)
  have hPlaced : ¬ D.badPlacement β M r := by
    rintro (hv | hF | ⟨i,henabled,hRow⟩)
    · exact hE (Or.inl hv)
    · exact hF hFit.1
    · exact hRow (hFit.2 i henabled)
  simp [hPlaced]

/-- Weighted Markov on the original finite record law, with an arbitrary
event that requires at least the stated parameter error. This also accepts
higher moments of the same occupied record. -/
theorem pilotPlacement_recordMass_le_moment (β : P.box) (σ : State x.H)
    {τ : ℝ} (hτ : 0 < τ) (order : ℕ) (event : Record → Prop) [DecidablePred event]
    (hEvent : ∀ r ∈ T.records, event r → τ ≤ ‖(T.estimate r).val - β.val‖) :
    (∑ r ∈ T.records, if event r then T.probability σ r else 0) ≤
      (∑ r ∈ T.records, T.probability σ r * ‖(T.estimate r).val - β.val‖^order) / τ^order := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro r hr
  have hp := pilotPlacement_probability_nonneg (T := T) σ r
  by_cases he : event r
  · rw [ite_eq_left he,le_div_iff₀ (pow_pos hτ order)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le (hEvent r hr he) order) hp
  · rw [ite_eq_right he]
    exact div_nonneg (mul_nonneg hp (pow_nonneg (norm_nonneg _) _)) (pow_nonneg hτ.le _)

/-- Using the native RMS gives a squared error-to-tolerance contribution
to the original placement loss. Veto and exceptional mass use the same
conditional pilot state as the RMS. -/
theorem reader_placementLoss_le_rms (D : Reader w S A T)
    (β : P.box) (M : Mask) (σ : State x.H) (exceptional : Record → Prop)
    {τ : ℝ} (hτ : 0 < τ)
    (hGood : ∀ r ∈ T.records, 0 < T.probability σ r → ¬D.vetoed M r → ¬exceptional r →
      ‖(T.estimate r).val - β.val‖ ≤ τ →
        T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i) :
    D.placementLoss β M σ ≤
      (∑ r ∈ T.records, if D.vetoed M r ∨ exceptional r then T.probability σ r else 0) +
      (T.rms σ (fun y => ‖y.val - β.val‖) / τ)^2 := by
  refine (reader_placementLoss_le_recordTail D β M σ exceptional τ hGood).trans
    (add_le_add le_rfl ?_)
  rw [div_pow, PilotPlan.rms, Real.sq_sqrt
    (Finset.sum_nonneg fun r _ =>
      mul_nonneg (pilotPlacement_probability_nonneg (T := T) σ r) (sq_nonneg _))]
  exact pilotPlacement_recordMass_le_moment (T := T) β σ hτ 2
    (fun r => ¬(D.vetoed M r ∨ exceptional r) ∧ τ < ‖(T.estimate r).val - β.val‖)
    (fun _ _ h => h.2.le)

/-- The position component of the original Survey accuracy bound
supplies the native RMS contribution to the placement loss. -/
theorem reader_placementLoss_le_of_accuracy (D : Reader w S A T)
    (β : P.box) (M : Mask) (σ : State x.H) (exceptional : Record → Prop)
    {τ : ℝ} (hτ : 0 < τ) (hAccuracy : Accuracy T β σ)
    (hGood : ∀ r ∈ T.records, 0 < T.probability σ r → ¬D.vetoed M r → ¬exceptional r →
      ‖(T.estimate r).val - β.val‖ ≤ τ →
        T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i) :
    D.placementLoss β M σ ≤
      (∑ r ∈ T.records, if D.vetoed M r ∨ exceptional r then T.probability σ r else 0) +
      ((C * (N:ℝ)^(-4:ℤ)) / τ)^2 := by
  refine (reader_placementLoss_le_rms D β M σ exceptional hτ hGood).trans
    (add_le_add le_rfl ?_)
  exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hτ.le)
    (div_le_div_of_nonneg_right hAccuracy.1 hτ.le) 2

/-- The state existential and all-mask placement conclusion of the
original Survey, with a budget on its conditional native record tails. -/
theorem survey_placement_of_recordTails {C₅ : Encoder} {E : Code k C₅}
    (I : Installation w S P k E L C) (d : Fin 5) (β : P.box) (ρ : State k.Message)
    (σ : State x.H) (hReduced : Reduced (atPilot (I.pilot d) (I.write β)) ρ σ)
    (hAccuracy : Accuracy (I.pilot d) β σ) (exceptional : Mask → Record → Prop)
    {τ δ : ℝ}
    (hGood : let T := I.pilot d
      let D := I.get d
      ∀ M, T.disk ∈ M → ∀ r ∈ T.records,
        0 < T.probability σ r → ¬D.vetoed M r → ¬exceptional M r →
        ‖(T.estimate r).val - β.val‖ ≤ τ →
          T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i)
    (hBudget : let T := I.pilot d
      let D := I.get d
      ∀ M, T.disk ∈ M →
        (∑ r ∈ T.records, if D.vetoed M r ∨ exceptional M r then T.probability σ r else 0) +
        (∑ r ∈ T.records,
          if ¬(D.vetoed M r ∨ exceptional M r) ∧ τ < ‖(T.estimate r).val - β.val‖
          then T.probability σ r else 0) ≤ δ) :
    ∃ σ', Reduced (atPilot (I.pilot d) (I.write β)) ρ σ' ∧ Accuracy (I.pilot d) β σ' ∧
      ∀ M, (I.pilot d).disk ∈ M → (I.get d).placementLoss β M σ' ≤ δ := by
  exact ⟨σ,hReduced,hAccuracy,fun M hM =>
    (reader_placementLoss_le_recordTail (I.get d) β M σ (exceptional M) τ
      (hGood M hM)).trans (hBudget M hM)⟩

end QG.Scalar.Laboratory
