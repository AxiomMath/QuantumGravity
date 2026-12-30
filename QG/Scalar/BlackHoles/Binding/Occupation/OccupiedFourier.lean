import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
import QG.Canonical.BlackHoles.ResidualSlots
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWindow
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

/-! The two signed Fourier columns and the finite budget of their joint masks. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (CompletedInput JointIndex)
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.OccupiedFourier

open MovingOldAnalysis (lineProjection)
open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput lineInput_norm_le)
open private positive_norm_le from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
open private positiveStoreNorm from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private retain retain_coe from QG.Canonical.BlackHoles.ResidualSlots
open private norm_sq_eq_mass mass_ne_top from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWindow

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)

abbrev JointMeasure : Measure JointIndex :=
  (I.released.placement (r j)).labelMeasure.prod volume

abbrev Carrier := Lp x.H.E 2 (JointMeasure I j)

/-- Parity and the mesh index play no role in the signed time interval. -/
def signedProjection (side : Bool) : Op (B.clock.H j) :=
  lineProjection B.clock ⟨j, side, false, 0⟩

private theorem signedProjection_project (side : Bool) :
    IsStarProjection (signedProjection (B := B) j side) :=
  OccupiedRead.lineProjection_project B.clock _

private theorem signedProjection_sq_budget (v : (B.clock.H j).E) :
    ‖signedProjection (B := B) j true v‖ ^ 2 + ‖signedProjection (B := B) j false v‖ ^ 2 ≤
      ‖v‖ ^ 2 := by
  let P := signedProjection (B := B) j true
  let Q := signedProjection (B := B) j false
  have hP : IsStarProjection P := signedProjection_project j true
  have hQ : IsStarProjection Q := signedProjection_project j false
  have hPQ : P * Q = 0 := by
    simpa only [P, Q, signedProjection, cast_eq] using
      (OccupiedRead.lineProjection_apart B.clock
        (a := ⟨j, true, false, 0⟩) (z := ⟨j, false, false, 0⟩) rfl (by change true ≠ false; decide))
  have hSum : IsStarProjection (P + Q) := hP.add hQ hPQ
  have hcontract : ‖(P + Q) v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (P + Q).le_of_opNorm_le (hSum.norm_le _) v
  have hz : P (Q v) = 0 := DFunLike.congr_fun hPQ v
  have hinner : ⟪P v, Q v⟫_ℂ = 0 := by
    simpa only [hP.isSelfAdjoint.adjoint_eq, hz, inner_zero_right] using P.adjoint_inner_left (Q v) v
  have hs : ‖(P + Q) v‖ ^ 2 = ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 := by
    simpa only [add_apply, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (P v) (Q v) hinner
  change ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 ≤ ‖v‖ ^ 2
  exact hs ▸ pow_le_pow_left₀ (norm_nonneg _) hcontract 2

variable (rows : StoppedRows I) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hmeas : ∀ side, CoefficientsMeasurable I rows j hj hr side)

/-- The installed Fourier isometry follows the stopped line and the signed
time restriction, on the actual clock block. -/
def signedTransform (side : Bool) : (B.clock.H j).E →L[ℂ] Carrier I j :=
  (I.released.fourier (r j) side).toContinuousLinearMap.comp
    ((lineInput I rows j hj hr side (hmeas side)).comp (signedProjection (B := B) j side))

theorem signedTransform_apply (side : Bool) (v : (B.clock.H j).E) :
    signedTransform I j rows hj hr hmeas side v =
      I.released.fourier (r j) side
        (lineInput I rows j hj hr side (hmeas side) (lineProjection B.clock ⟨j, side, false, 0⟩ v)) :=
  rfl

private theorem input_norm_le (side : Bool) (u : (B.clock.H j).E) :
    ‖(I.released.completed j hj).positive side u‖ ≤ ‖u‖ := by
  let C := I.released.completed j hj
  have hC : ‖C.coefficient‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖C.coefficient v‖ ^ 2 ≤ ‖C.coefficient v‖ ^ 2 + ‖C.store v‖ ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = ‖v‖ ^ 2 := positiveStoreNorm I j hj v
  exact (positive_norm_le I j hj side u).trans
    ((mul_le_mul_of_nonneg_right hC (norm_nonneg u)).trans_eq (one_mul _))

theorem signedTransform_norm_le (side : Bool) (v : (B.clock.H j).E) :
    ‖signedTransform I j rows hj hr hmeas side v‖ ≤ ‖signedProjection (B := B) j side v‖ := by
  rw [signedTransform_apply, LinearIsometry.norm_map]
  exact (lineInput_norm_le I rows j hj hr side (hmeas side) _).trans (input_norm_le I j hj side _)

/-- The actual release label and the retained joint frequency coordinates
are read together by each cell. -/
def maskEvent (a : Cell) : Set JointIndex :=
  {e | e.1.1.1 = a.dyad ∧ a.good e.2.1 e.2.2.1}

private theorem measurable_frequencies :
    Measurable (fun e : JointIndex => (e.2.1, e.2.2.1)) :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))

theorem maskEvent_measurable (a : Cell) : MeasurableSet (maskEvent a) := by
  have hlabel : Measurable (fun e : JointIndex => e.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  exact (hlabel (measurableSet_singleton a.dyad)).inter
    (measurable_frequencies (OccupiedWindow.goodEvent_measurable a))

/-- The indicator is a complex-linear continuous map on the full joint
release space, with its original measure. -/
def mask (a : Cell) : Carrier I j →L[ℂ] Carrier I j :=
  retain (x := x) (JointMeasure I j) (maskEvent_measurable a)

theorem mask_ae (a : Cell) (u : Carrier I j) :
    mask I j a u =ᵐ[JointMeasure I j] (maskEvent a).indicator u :=
  retain_coe (x := x) (maskEvent_measurable a) u

theorem mask_ae_dyad (a : Cell) (ha : a.dyad = j) (u : Carrier I j) :
    mask I j a u =ᵐ[JointMeasure I j] fun e : JointIndex =>
      if e.1.1.1 = j ∧ a.good e.2.1 e.2.2.1 then u e else 0 := by
  filter_upwards [mask_ae I j a u] with e he
  rw [he]
  have hmem : e ∈ maskEvent a ↔ e.1.1.1 = j ∧ a.good e.2.1 e.2.2.1 := by
    simp only [maskEvent, Set.mem_ofPred, ha]
  by_cases h : e.1.1.1 = j ∧ a.good e.2.1 e.2.2.1
  · rw [indicator_of_mem (hmem.mpr h), ite_eq_left h]
  · rw [indicator_of_notMem (fun hm => h (hmem.mp hm)), ite_eq_right h]

private theorem maskEvent_apart {a b : Cell} (hd : a.dyad = b.dyad)
    (hp : a.positive = b.positive) (hq : a.parity = b.parity) (hab : a ≠ b) :
    Disjoint (maskEvent a) (maskEvent b) := by
  have hi : a.index ≠ b.index := fun he => hab (by cases a; cases b; simp_all)
  have hdis := OccupiedWindow.goodEvent_disjoint hd hi
  apply Set.disjoint_left.mpr
  intro e ha hb
  have ha' : (e.2.1, e.2.2.1) ∈ OccupiedWindow.goodEvent a := ha.2
  have hb' : (e.2.1, e.2.2.1) ∈ OccupiedWindow.goodEvent b := hb.2
  exact Set.disjoint_left.mp hdis ha' hb'

/-- On one sign and parity, the disjoint stored-frequency bands pay for
the finite masks of any joint coefficient. -/
theorem mask_budget (side parity : Bool) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j ∧ a.positive = side ∧ a.parity = parity)
    (u : Carrier I j) : ∑ a ∈ s, ‖mask I j a u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let m := fun a (e : JointIndex) => ‖(maskEvent a).indicator u e‖ₑ ^ 2
  have hm (a : Cell) : Measurable (m a) :=
    ((Lp.stronglyMeasurable u).indicator (maskEvent_measurable a)).enorm.pow_const _
  have hmass (a : Cell) :
      (∫⁻ e, m a e ∂JointMeasure I j) = ∫⁻ e, ‖mask I j a u e‖ₑ ^ 2 ∂JointMeasure I j := by
    apply lintegral_congr_ae
    filter_upwards [mask_ae I j a u] with e he
    simp only [m, he]
  have hp (e : JointIndex) : ∑ a ∈ s, m a e ≤ ‖u e‖ₑ ^ 2 := by
    by_cases he : ∃ a ∈ s, e ∈ maskEvent a
    · obtain ⟨a, ha, hz⟩ := he
      obtain ⟨haj, hap, haq⟩ := hs a ha
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp only [m, indicator_of_mem hz, le_refl]
      · intro b hb hba
        obtain ⟨hbj, hbp, hbq⟩ := hs b hb
        have hdis := maskEvent_apart (hbj.trans haj.symm) (hbp.trans hap.symm)
          (hbq.trans haq.symm) hba
        have hnot : e ∉ maskEvent b := fun he => Set.disjoint_left.mp hdis he hz
        simp [m, indicator_of_notMem hnot]
    · have hz (a : Cell) (ha : a ∈ s) : m a e = 0 := by
        have hnot : e ∉ maskEvent a := fun hz => he ⟨a, ha, hz⟩
        simp [m, indicator_of_notMem hnot]
      rw [Finset.sum_eq_zero hz]
      exact bot_le
  simp only [norm_sq_eq_mass, ← hmass]
  rw [← ENNReal.toReal_sum (fun a _ => by rw [hmass]; exact mass_ne_top (mask I j a u)),
    ← lintegral_finsetSum s (fun a _ => hm a)]
  exact ENNReal.toReal_mono (mass_ne_top u) (lintegral_mono hp)

/-- On a fixed sign, the budget is the norm of that signed Fourier column. -/
theorem signedMask_budget (side parity : Bool) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j ∧ a.positive = side ∧ a.parity = parity)
    (v : (B.clock.H j).E) :
    ∑ a ∈ s, ‖mask I j a (signedTransform I j rows hj hr hmeas a.positive v)‖ ^ 2 ≤
      ‖signedTransform I j rows hj hr hmeas side v‖ ^ 2 := by
  have hsum : ∑ a ∈ s, ‖mask I j a (signedTransform I j rows hj hr hmeas a.positive v)‖ ^ 2 =
      ∑ a ∈ s, ‖mask I j a (signedTransform I j rows hj hr hmeas side v)‖ ^ 2 :=
    Finset.sum_congr rfl (fun a ha => by rw [(hs a ha).2.1])
  rw [hsum]
  exact mask_budget I j side parity s hs _

/-- Opposite signed line projections are orthogonal, so for either parity
both signs share one clock-block budget. -/
theorem bothSigns_budget (parity : Bool) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j ∧ a.parity = parity) (v : (B.clock.H j).E) :
    ∑ a ∈ s, ‖mask I j a (signedTransform I j rows hj hr hmeas a.positive v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let p := fun a : Cell => a.positive = true
  have hflagsTrue (a : Cell) (ha : a ∈ s.filter p) :
      a.dyad = j ∧ a.positive = true ∧ a.parity = parity := by
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
    exact ⟨(hs a ha).1, hp, (hs a ha).2⟩
  have hflagsFalse (a : Cell) (ha : a ∈ s.filter (fun b => ¬p b)) :
      a.dyad = j ∧ a.positive = false ∧ a.parity = parity := by
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
    exact ⟨(hs a ha).1, Bool.eq_false_of_not_eq_true hp, (hs a ha).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  calc
    _ ≤ ‖signedTransform I j rows hj hr hmeas true v‖ ^ 2 +
          ‖signedTransform I j rows hj hr hmeas false v‖ ^ 2 :=
      add_le_add (signedMask_budget I j rows hj hr hmeas true parity _ hflagsTrue v)
        (signedMask_budget I j rows hj hr hmeas false parity _ hflagsFalse v)
    _ ≤ ‖signedProjection (B := B) j true v‖ ^ 2 + ‖signedProjection (B := B) j false v‖ ^ 2 :=
      add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (signedTransform_norm_le I j rows hj hr hmeas true v) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (signedTransform_norm_le I j rows hj hr hmeas false v) 2)
    _ ≤ _ := signedProjection_sq_budget j v

end QG.Scalar.Binding.OccupiedFourier
