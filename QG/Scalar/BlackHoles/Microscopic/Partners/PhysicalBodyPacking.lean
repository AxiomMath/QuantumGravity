import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryData
import QG.Canonical.BlackHoles.ClockChart

/-! Pack a fixed body axis against the actual travelling projection.
The normalized product is taken only in disjoint momentum bands. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalBodyPacking

set_option maxHeartbeats 800000

open QG.Canonical.BH.IdleLaw (Bodies Opening)
open private indicator_amplitude from QG.Canonical.BlackHoles.PartnerSplit
open private historyTensor from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryData

variable {c : Constants} (x : Realized c)

private def travelProjection (I : Set ℝ) (hI : MeasurableSet I) : WaveProjection where
  keep := (frequency c ⁻¹' I)ᶜ.indicator
  valid _ hf := indicator_amplitude (hI.preimage (continuous_const.mul continuous_norm).measurable).compl hf
  symmetric f g _ _ := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [] with k
    by_cases h : k ∈ frequency c ⁻¹' I <;> simp [h]
  idempotent f g _ _ := by
    congr 1
    rw [Set.indicator_indicator, Set.inter_self]

private theorem travelProjection_reject (I : Set ℝ) (hI : MeasurableSet I) (f : Amp) :
    (travelProjection (c := c) I hI).reject f = (frequency c ⁻¹' I).indicator f := by
  funext k σ
  by_cases hk : k ∈ frequency c ⁻¹' I
  · simp [WaveProjection.reject, travelProjection, hk]
  · simp [WaveProjection.reject, travelProjection, hk]

private theorem indicator_preserves_read {U : Set Space3} (hU : MeasurableSet U)
    {v : x.H.E} (hv : BodyPlacement.Supported x v (fun _ k _ => ∀ i, k i ∈ U))
    {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec (U.indicator f), v⟫_ℂ = ⟪x.F.expVec f, v⟫_ℂ := by
  apply (x.F.inner _ v).unique
  refine (x.F.inner _ v).congr_fun fun n => ?_
  unfold sectorInner
  apply integral_congr_ae
  filter_upwards [hv n, x.F.exponential _ hf n,
    x.F.exponential _ (indicator_amplitude hU hf) n] with k hk hfull hcut
  rw [hfull, hcut]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : x.F.wave n v k a = 0
  · simp [h]
  · congr 2
    unfold exponentialSector
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hk a h i)]

/-- Add the body in its original occupied bands. The remaining factor
uses the complement, including its full original polarization. -/
def withBody (I : Set ℝ) (hI : MeasurableSet I) (b : x.H.E) : Op x.H :=
  (mergeLift x.F (historyTensor x.H) (travelProjection (c := c) I hI)).comp
    (pairWith (historyTensor x.H) b)

theorem withBody_norm_le (I : Set ℝ) (hI : MeasurableSet I) (b : x.H.E) (hb : ‖b‖ ≤ 1) :
    ‖withBody x I hI b‖ ≤ 1 := by
  apply (withBody x I hI b).opNorm_le_bound zero_le_one
  intro v
  have h := (mergeLift x.F (historyTensor x.H) (travelProjection (c := c) I hI)).le_of_opNorm_le
    (mergeLift_contraction x.F (historyTensor x.H) (travelProjection (c := c) I hI))
    ((historyTensor x.H).pair v b)
  rw [one_mul, pairNorm] at h
  rw [one_mul]
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem withBody_coherent (I : Set ℝ) (hI : MeasurableSet I) {b v : x.H.E}
    (hb : BodyPlacement.Supported x b (fun _ k _ => ∀ i, frequency c (k i) ∈ I))
    (hv : BodyPlacement.Vacant x v I) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, withBody x I hI b v⟫_ℂ = ⟪x.F.expVec f, b⟫_ℂ * ⟪x.F.expVec f, v⟫_ℂ := by
  let Q := travelProjection (c := c) I hI
  change ⟪x.F.expVec f, (mergeLift x.F (historyTensor x.H) Q) ((historyTensor x.H).pair v b)⟫_ℂ = _
  rw [mergeLift, ContinuousLinearMap.adjoint_inner_right]
  change ⟪splitLift x.F (historyTensor x.H) Q (x.F.expVec f), (historyTensor x.H).pair v b⟫_ℂ = _
  rw [splitLift_expVec _ _ _ hf, (historyTensor x.H).inner, travelProjection_reject]
  have hfreq : MeasurableSet (frequency c ⁻¹' I) :=
    hI.preimage (continuous_const.mul continuous_norm).measurable
  change ⟪x.F.expVec ((frequency c ⁻¹' I)ᶜ.indicator f), v⟫_ℂ *
    ⟪x.F.expVec ((frequency c ⁻¹' I).indicator f), b⟫_ℂ = _
  rw [indicator_preserves_read x hfreq.compl hv hf, indicator_preserves_read x hfreq hb hf, mul_comm]

private theorem vacuum_coherent {f : Amp} (hf : Amplitude f) : ⟪x.F.expVec f, x.o⟫_ℂ = 1 := by
  rw [show x.o = x.F.o from x.Q.vacuum, inner_empty x.F _ _ (fun _ => vacuum_positive x.F), vacuum_empty]
  have h := x.F.exponential _ hf 0
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at h
  rw [h]
  simp [exponentialSector]

variable {x} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {b : Radius} {p : Body.Calibration b} {P : Opening B s} (W : Bodies p P)

private abbrev occupied (m : ℕ) := BodyPlacement.occupiedBands s (mass s m) W.C

private theorem low_occupied {n : ℕ} {k : Shell n} {σ : Spins n} {m : ℕ}
    (hm : ¬ threshold s < mass s m) (h : smallBody (c := c) s n k σ) :
    ∀ i, frequency c (k i) ∈ occupied W m := by
  obtain ⟨hn, _, h⟩ := h
  subst n
  obtain ⟨i₀, hi₀⟩ := h 1 (by simp)
  obtain ⟨i₁, hi₁⟩ := h 2 (by simp)
  have hne : i₀ ≠ i₁ := by
    intro he
    subst i₁
    linarith only [hi₀.2, hi₁.1]
  intro i
  have hi : i = i₀ ∨ i = i₁ := by
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i <;> simp_all
  unfold occupied BodyPlacement.occupiedBands
  rw [ite_eq_right hm]
  rcases hi with rfl | rfl
  · exact Or.inl (by norm_num at hi₀ ⊢; exact hi₀)
  · exact Or.inr (by norm_num at hi₁ ⊢; exact hi₁)

private theorem whole_occupied {m : ℕ} (hm : threshold s < mass s m) {u : x.H.E}
    (hu : BodyPlacement.Whole x s P.d.partner (mass s m) W.τ W.C u) :
    BodyPlacement.Supported x u (fun _ k _ => ∀ i, frequency c (k i) ∈ occupied W m) := by
  intro n
  filter_upwards [hu n] with k hk σ h i
  have hi := (hk σ h).1 i
  simp only [occupied, BodyPlacement.occupiedBands, ite_eq_left hm, Set.mem_union] at hi ⊢
  tauto

private theorem axis_occupied {m : ℕ} (hm : 0 < m) (j : Fin (dimension P.d m)) :
    BodyPlacement.Supported x (W.axis m j) (fun _ k _ => ∀ i, frequency c (k i) ∈ occupied W m) := by
  by_cases h : threshold s < mass s m
  · exact whole_occupied W h ((W.large m hm h).whole j)
  · intro n
    filter_upwards [(W.low m hm (not_lt.mp h) j).2.2 n] with k hk σ hne
    exact low_occupied W h (hk σ hne)

private theorem norm_eq_one {v : x.H.E} (h : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  have he := congrArg Complex.re h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    simpa only [Complex.ofReal_re, Complex.one_re, one_pow] using he)

private theorem axis_norm {m : ℕ} (j : Fin (dimension P.d m)) : ‖W.axis m j‖ = 1 :=
  norm_eq_one (by simpa using W.basis m m j j)

private theorem drop_norm (A E : Op x.H) (hA : ‖A‖ ≤ 1) (hE : ‖E‖ ≤ 1) :
    ‖A.comp E‖ ≤ 1 := by
  apply (A.comp E).opNorm_le_bound zero_le_one
  intro v
  simpa only [ContinuousLinearMap.comp_apply, one_mul] using
    (A.le_of_opNorm_le hA (E v)).trans (mul_le_mul_of_nonneg_left
      (E.le_of_opNorm_le hE v) zero_le_one |>.trans_eq (one_mul _))

/-- The original travelling cut precedes every body or terminal pack. -/
def permitted (z : QG.ScalarModel.BH.IdleLaw.Slot) : Op x.H := PhysicalPostCut.beforeCut x s W.C z.amount

private def packAxis (m : ℕ) (u : x.H.E) : Op x.H :=
  (withBody x (occupied W m) (PhysicalPostCut.occupiedBands_measurable _ _ _) u).comp
    (PhysicalPostCut.beforeCut x s W.C m)

private theorem packAxis_norm {m : ℕ} {u : x.H.E} (hu : ‖u‖ ≤ 1) :
    ‖packAxis W m u‖ ≤ 1 :=
  drop_norm _ _ (withBody_norm_le x _ _ u hu) (PhysicalPostCut.beforeCut_norm x _ _ _)

private theorem packAxis_coherent {m : ℕ} (hm : 0 < m) {u : x.H.E}
    (hu : BodyPlacement.Supported x u (fun _ k _ => ∀ i, frequency c (k i) ∈ occupied W m))
    (v : x.H.E) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, packAxis W m u v⟫_ℂ =
      ⟪x.F.expVec f, u⟫_ℂ * ⟪x.F.expVec f, PhysicalPostCut.beforeCut x s W.C m v⟫_ℂ :=
  withBody_coherent x _ _ hu (PhysicalPostCut.beforeCut_vacant x _ _ hm v) hf

private def raw (z : QG.ScalarModel.BH.IdleLaw.Slot) : Op x.H :=
  match z with
  | .resident _ m k =>
    if h : k < dimension P.d m then
      if 0 < m then packAxis W m (W.axis m ⟨k, h⟩) else permitted W z
    else 0
  | .departed _ _ => permitted W z

private theorem raw_norm (z : QG.ScalarModel.BH.IdleLaw.Slot) : ‖raw W z‖ ≤ 1 := by
  cases z with
  | resident a m k =>
    by_cases hk : k < dimension P.d m
    · by_cases hm : 0 < m
      · simpa only [raw, dite_eq_left hk, ite_eq_left hm] using
          packAxis_norm W (axis_norm W ⟨k, hk⟩).le
      · simpa only [raw, dite_eq_left hk, ite_eq_right hm, permitted] using
          PhysicalPostCut.beforeCut_norm x s W.C (QG.ScalarModel.BH.IdleLaw.Slot.resident a m k).amount
    · simp [raw, hk]
  | departed a outcome => exact PhysicalPostCut.beforeCut_norm x _ _ _

/-- Coherently insert the body on a legal resident row, then use the
canonical whole-wave low cut. A departed row keeps its travelling field. -/
def pack (z : QG.ScalarModel.BH.IdleLaw.Slot) : Op x.H :=
  (PhysicalPostCut.afterCut x s z.amount).comp (raw W z)

theorem pack_level (z : QG.ScalarModel.BH.IdleLaw.Slot) :
    Body.project (permitted W z) ∧ ‖pack W z‖ ≤ 1 ∧
      ∀ v, ∃ y, QG.Canonical.BH.IdleLaw.joinBody P W z (permitted W z v) y ∧
        PostCut.After x s z.amount y (pack W z v) := by
  refine ⟨PhysicalPostCut.beforeCut_project x _ _ _,
    drop_norm _ _ (PhysicalPostCut.afterCut_norm x _ _) (raw_norm W z), ?_⟩
  intro v
  refine ⟨raw W z v, ?_, PhysicalPostCut.afterCut_spec x _ _ _⟩
  cases z with
  | resident a m k =>
    by_cases hk : k < dimension P.d m
    · simp only [QG.Canonical.BH.IdleLaw.joinBody, raw, dite_eq_left hk]
      intro f hf
      by_cases hm : 0 < m
      · rw [ite_eq_left hm]
        exact packAxis_coherent W hm (axis_occupied W hm ⟨k, hk⟩) v hf
      · rw [ite_eq_right hm]
        have he : m = 0 := Nat.eq_zero_of_not_pos hm
        subst m
        rw [W.empty, vacuum_coherent x hf, one_mul]
    · simp [QG.Canonical.BH.IdleLaw.joinBody, raw, hk]
  | departed _ _ => rfl

variable (Partner : PartnerBody.Data x p P.d P.partnerFrame W.τ W.C W.axis W.large)

/-- The high resident rows keep the actual partner index in the body
axis. Each such packing uses the same travelling cut as the fixed slice. -/
def stored (z : QG.ScalarModel.BH.IdleLaw.Slot) (a : P.partnerFrame.Index) : Op x.H :=
  match z with
  | .resident _ m k =>
    if h : 0 < m ∧ threshold s < mass s m ∧ k < dimension P.d m then
      packAxis W m (Partner.axis m ⟨k, h.2.2⟩ a)
    else 0
  | .departed _ _ => 0

theorem stored_high (i : Fin 2) (m : ℕ) (j : Fin (dimension P.d m)) (hm : 0 < m)
    (high : threshold s < mass s m) :
    let z := QG.ScalarModel.BH.IdleLaw.Slot.resident i m j.val
    stored W Partner z Partner.slice = pack W z ∧
      ∀ a : P.partnerFrame.Index, ‖stored W Partner z a‖ ≤ 1 ∧ ∀ v f, Amplitude f →
        ⟪x.F.expVec f, stored W Partner z a v⟫_ℂ =
          ⟪x.F.expVec f, Partner.axis m j a⟫_ℂ * ⟪x.F.expVec f, permitted W z v⟫_ℂ := by
  have h : 0 < m ∧ threshold s < mass s m ∧ j.val < dimension P.d m := ⟨hm, high, j.isLt⟩
  constructor
  · have hcut : PhysicalPostCut.afterCut x s
        (QG.ScalarModel.BH.IdleLaw.Slot.resident i m j.val).amount = ContinuousLinearMap.id ℂ x.H.E := by
      change PhysicalPostCut.afterCut x s m = _
      simp [PhysicalPostCut.afterCut, high, ContinuousLinearMap.one_def]
    simp only [stored, pack, raw, dite_eq_left h, dite_eq_left j.isLt, ite_eq_left hm,
      hcut, ContinuousLinearMap.id_comp, Partner.fixedSlice]
  · intro a
    have hn : ‖Partner.axis m j a‖ = 1 :=
      norm_eq_one (by simpa using Partner.basis m hm high m hm high j j a a)
    refine ⟨?_, ?_⟩
    · simp only [stored, dite_eq_left h]
      exact packAxis_norm W hn.le
    · intro v f hf
      simp only [stored, dite_eq_left h]
      exact packAxis_coherent W hm (whole_occupied W high (Partner.whole m hm high j a)) v hf

theorem pack_cuts (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) :
    if threshold s < mass s z.amount then
      BodyPlacement.HighTravel x s W.C (permitted W z v)
    else BodyPlacement.LowRest x s (pack W z v) := by
  split
  next h => exact PhysicalPostCut.beforeCut_highTravel x _ _ h v
  next h => exact PhysicalPostCut.afterCut_lowRest x s h _

end QG.Scalar.Microscopic.PhysicalBodyPacking
