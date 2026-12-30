import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredColumns
import QG.Canonical.LabTrials
import QG.Scalar.Laboratory.Controls.LabCloseColumns
import QG.Scalar.Laboratory.Dials.LabCircleComparedOpening

/-! Main and supplementary follows conditions from discrepancies on the
actual columns at the installed laboratory centres. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open ScalarModel.Lab (Compared Dials Forty Means Opening Pilot Program Step centres packet pilotShift terminal window)
open Canonical.Timing (Check Circle ComparedTrial StockBand Trajectory closeColumns follows liftPacket
  lowColumn lowWait trialFollows)
open QG.Scalar.Laboratory.LabTriangle.PositionPacket (momentBound)
open private labCloseColumns_of_weighted from QG.Scalar.Laboratory.Controls.LabCloseColumns

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- The unweighted squared discrepancy of a complete list of centre columns. -/
def centreColumnError (u v : ℕ → x.H.E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖u i - v i‖ ^ 2)

/-- The actual pre-opening comparison with any fixed target list. -/
theorem centred_close_pre (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a L₀ : ℝ} (ha : |a + physicalS j| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (τ : State x.H) (v : ℕ → x.H.E) {B : ℝ≥0∞}
    (hBudget : 2 * B + ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤
      ENNReal.ofReal (ε ^ 2))
    (hCentre : centreColumnError (fun i => lowWait U centres (a + physicalS j) (τ.vec i)) v ≤ B) :
    closeColumns U (lowColumn U τ a) v := by
  refine labCloseColumns_of_weighted U v (fun i X => lowWait U X (a + physicalS j) (τ.vec i))
    (fun _ => QG.Scalar.Laboratory.LabTriangle.labLowWait_continuous_of_triangle U hB _ continuous_const)
    (fun i => ⟨‖τ.vec i‖, norm_nonneg _, fun X => (QG.Scalar.Laboratory.labLowWait_norm U X _ _).le⟩) ?_
  refine (centred_pre_columns_le U hB ha hL τ v).trans (le_trans ?_ hBudget)
  change 2 * centreColumnError _ _ + _ ≤ _
  gcongr

/-- The post-opening comparison applies to each tested contraction and
keeps the inserted row between the actual two waits. -/
theorem centred_close_post (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a t L₀ : ℝ} (ht : |t + physicalS j| ≤ 5 * physicalS j) (ha : |a - t| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (Q : Op x.H) (hQ : ‖Q‖ ≤ 1) (τ : State x.H) (v : ℕ → x.H.E) {B : ℝ≥0∞}
    (hBudget : 2 * B + ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤
      ENNReal.ofReal (ε ^ 2))
    (hCentre : centreColumnError (fun i => lowWait U centres (a - t)
      (Q (lowWait U centres (t + physicalS j) (τ.vec i)))) v ≤ B) :
    closeColumns U (fun i X => lowWait U X (a - t) (Q (lowColumn U τ t i X))) v := by
  let f (i : ℕ) (X : Forty) := lowWait U X (a - t) (Q (lowWait U X (t + physicalS j) (τ.vec i)))
  have hf (i : ℕ) : Continuous (f i) :=
    QG.Scalar.Laboratory.LabTriangle.labLowWait_continuous_of_triangle U hB _
      (Q.continuous.comp (QG.Scalar.Laboratory.LabTriangle.labLowWait_continuous_of_triangle U hB _ continuous_const))
  have hBound (i : ℕ) (X : Forty) : ‖f i X‖ ≤ ‖τ.vec i‖ := by
    dsimp only [f]
    rw [QG.Scalar.Laboratory.labLowWait_norm]
    exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans_eq
      (QG.Scalar.Laboratory.labLowWait_norm U X _ _))
  have hWeighted : (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 * ‖f i X - v i‖ ^ 2)) ≤
      ENNReal.ofReal (ε ^ 2) := by
    refine (centred_opened_columns_le U hB ht ha hL Q hQ τ v).trans ?_
    refine le_trans ?_ hBudget
    change 2 * centreColumnError _ _ + _ ≤ _
    gcongr
  have h := labCloseColumns_of_weighted U v f hf
    (fun i => ⟨‖τ.vec i‖, norm_nonneg _, hBound i⟩) hWeighted
  simpa only [f, lowColumn, map_smul] using h

private theorem pre_length {S t a stop : ℝ} (hS : 0 ≤ S) (ht : t ≤ stop)
    (hstop : stop ≤ 4 * S) (ha : a ∈ Icc (-S) t) :
    |a + S| ≤ 5 * S :=
  abs_le.mpr ⟨by linarith only [hS, ha.1], by linarith only [ht, hstop, ha.2]⟩

private theorem post_length {S t a stop : ℝ} (hS : 0 ≤ S) (ht : -S ≤ t)
    (hstop : stop ≤ 4 * S) (ha : a ∈ Icc t stop) :
    |a - t| ≤ 5 * S :=
  abs_le.mpr ⟨by linarith only [hS, ha.1], by linarith only [ht, hstop, ha.2]⟩

variable [Fintype ι] {y : Means ι} {g : List (Step ι)} {dates : List (ℝ × ℝ)}
  {L : Pilot ι} {W : Dials A L} {n : ℕ} {tag : ℤ} {t : ℝ}

/-- Uniform centre-column comparisons imply the full main-program
follows relation on the same trajectory and opening. -/
theorem follows_of_centred_columns (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {C : Circle U.D (physicalS j) ε y g dates} (P : Trajectory C)
    (s : Program) (τ σ : State x.H) {o : Opening A} (E : Compared U.D o W n (physicalS j) tag t)
    (ht : t ∈ Icc (-(physicalS j)) (terminal s (physicalS j) n .second + window (physicalS j) n))
    (hStop : terminal s (physicalS j) n .second + window (physicalS j) n ≤ 4 * physicalS j)
    {L₀ : ℝ} (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    {B : ℝ≥0∞}
    (hBudget : 2 * B + ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤
      ENNReal.ofReal (ε ^ 2))
    (hPre : ∀ a ∈ Icc (-(physicalS j)) t,
      centreColumnError (fun i => lowWait U centres (a + physicalS j) (τ.vec i))
        (fun i => liftPacket U.modes C (.inl s) a (fun θ => P.U θ a (pilotShift A y (σ.vec i)))) ≤ B)
    (hPost : ∀ l f, ∀ a ∈ Icc t (terminal s (physicalS j) n .second + window (physicalS j) n),
      centreColumnError
        (fun i => lowWait U centres (a - t) (E.row l f (lowWait U centres (t + physicalS j) (τ.vec i))))
        (fun i => liftPacket U.modes C (.inl s) a (fun θ =>
          P.U θ a ((P.U θ t).symm (E.row l f (P.U θ t (pilotShift A y (σ.vec i))))))) ≤ B) :
    follows U P s τ σ E := by
  have hS : 0 ≤ physicalS j := by unfold physicalS; positivity
  constructor
  · intro a ha
    exact centred_close_pre U hB (pre_length hS ht.2 hStop ha) hL τ _ hBudget (hPre a ha)
  · intro l f a ha
    exact centred_close_post U hB (pre_length hS ht.2 hStop ⟨ht.1, le_rfl⟩)
      (post_length hS ht.1 hStop ha) hL (E.row l f) (QG.Scalar.Laboratory.labCompared_row_norm_le E l f)
      τ _ hBudget (hPost l f a ha)

variable {β : Type} [Fintype β] {press : β → (ι → ℕ) → ι → ℕ}
  {o : Canonical.Timing.Fresh A press}

omit [Fintype ι] in
private theorem trial_row_norm (U : StockBand A j ε)
    (E : ComparedTrial U.D o W n (physicalS j) tag t) (l : β) (f : Option β) :
    ‖E.row l f‖ ≤ 1 := by
  apply (opNorm_le_iff zero_le_one).mpr
  intro v
  rw [one_mul]
  have hsq := QG.Scalar.Laboratory.labOpening_sin_cos_norm_sq E.meter E.angle
    ((E.smooth 0).continuous.measurable) v
  cases f with
  | none =>
    change ‖E.write l (E.meter.bounded (fun z => (Real.sin (E.angle z) : ℂ)) v)‖ ≤ ‖v‖
    rw [(E.write l).norm_map, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith only [hsq, sq_nonneg ‖E.meter.bounded (fun z => (Real.cos (E.angle z) : ℂ)) v‖]
  | some k =>
    by_cases hk : k = l
    · rw [ComparedTrial.row, ite_eq_left hk, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      linarith only [hsq, sq_nonneg ‖E.meter.bounded (fun z => (Real.sin (E.angle z) : ℂ)) v‖]
    · rw [ComparedTrial.row, ite_eq_right hk, zero_apply, norm_zero]
      exact norm_nonneg _

/-- The same width budget transfers the supplementary branch
comparisons up to their own terminal date. -/
theorem trialFollows_of_centred_columns (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {C : Circle U.D (physicalS j) ε y g dates} (P : Trajectory C)
    (z : Check) (stop : ℝ) (τ σ : State x.H) (E : ComparedTrial U.D o W n (physicalS j) tag t)
    (ht : t ∈ Icc (-(physicalS j)) stop) (hStop : stop ≤ 4 * physicalS j)
    {L₀ : ℝ} (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    {B : ℝ≥0∞}
    (hBudget : 2 * B + ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤
      ENNReal.ofReal (ε ^ 2))
    (hPre : ∀ a ∈ Icc (-(physicalS j)) t,
      centreColumnError (fun i => lowWait U centres (a + physicalS j) (τ.vec i))
        (fun i => liftPacket U.modes C (.inr z) a (fun θ => P.U θ a (pilotShift A y (σ.vec i)))) ≤ B)
    (hPost : ∀ l f, ∀ a ∈ Icc t stop,
      centreColumnError
        (fun i => lowWait U centres (a - t) (E.row l f (lowWait U centres (t + physicalS j) (τ.vec i))))
        (fun i => liftPacket U.modes C (.inr z) a (fun θ =>
          P.U θ a ((P.U θ t).symm (E.row l f (P.U θ t (pilotShift A y (σ.vec i))))))) ≤ B) :
    trialFollows U P z stop τ σ E := by
  have hS : 0 ≤ physicalS j := by unfold physicalS; positivity
  constructor
  · intro a ha
    exact centred_close_pre U hB (pre_length hS ht.2 hStop ha) hL τ _ hBudget (hPre a ha)
  · intro l f a ha
    exact centred_close_post U hB (pre_length hS ht.2 hStop ⟨ht.1, le_rfl⟩)
      (post_length hS ht.1 hStop ha) hL (E.row l f) (trial_row_norm U E l f)
      τ _ hBudget (hPost l f a ha)

end QG.Scalar.Measurements.Laboratory
