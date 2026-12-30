import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.PilotCoverage
import QG.Scalar.Laboratory.Communication.Offers.PilotOfferCoverage

/-! Simultaneous coverage of the installed main source, terminal and relay dials. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab
open PresetTable (means covers_of_datedBefore covers_of_datedBranches_main)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {a t δ : ℝ} {σ : State x.H}

local notation "S" => physicalS j
local notation "T" => E.apparatus install
local notation "Q" => E.grid install s

private theorem main_clocks_of_covers (ha : a ∈ Icc (-S) (4 * S))
    (hCover : ∀ (P : Pilot (StageIndex n)) (W : Dials E.modes P) (target : Values),
      (∀ i : Fin 10, P i ∈ StageLayout.pilotModes n) →
      (∀ i : Fin 10, means E install (.inl s) (P i) (a / S) = gain n * target i) →
      covers W σ n target δ) :
    simultaneousClocks Q S δ ((T).label s) ((T).switch s) a σ := by
  have hDate : a / S ∈ Icc (-1 : ℝ) 4 :=
    ⟨(le_div_iff₀ E.hS).mpr (by simpa only [neg_mul, one_mul] using ha.1),
      (div_le_iff₀ E.hS).mpr ha.2⟩
  have hTime : S * (a / S) = a := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ E.hS.ne']
  obtain ⟨_, _, _, _, _, hLighting⟩ := (E.geometry install s).2.2.2.2
  have hCenter := (hLighting (a / S) hDate).2.2
  rw [hTime] at hCenter
  have hSource (i : Fin 10) : (T).pilot s i ∈ StageLayout.pilotModes n :=
    StageLayout.mem_pilotModes.mpr ⟨StageLayout.sourceCenter s, 0, i, rfl⟩
  have hEnd (i : Fin 10) : (Q).last i ∈ StageLayout.pilotModes n :=
    StageLayout.mem_pilotModes.mpr ⟨StageLayout.readCenter s, 1, i, rfl⟩
  have hRelay (r : Fin (n + 1)) (i : Fin 10) : (Q).relay r i ∈ StageLayout.pilotModes n :=
    StageLayout.mem_pilotModes.mpr ⟨.inl r, 2, i, rfl⟩
  exact ⟨hCover _ (Q).source _ hSource (fun i => (hCenter i).1),
    hCover _ (Q).endRead _ hEnd (fun i => (hCenter i).2.1),
    fun r => hCover _ ((Q).clock r) _ (hRelay r) (fun i => (hCenter i).2.2 r)⟩

/-- All installed main dials cover any reduced presentation of the
undisturbed state at a date in the drive slab. -/
theorem main_clocks_before (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (ha : a ∈ Icc (-S) (4 * S))
    (hOut : Reduced (waitMap x ((a + S) * c.length)) (install s) σ) :
    simultaneousClocks Q S δ ((T).label s) ((T).switch s) a σ :=
  main_clocks_of_covers ha fun _ W target hAddress hCenter =>
    covers_of_datedBefore W R.gauge R.drive R.derivative R.initial
      (R.before a ha) hOut target hAddress hCenter hTail

/-- All installed main dials cover any reduced presentation of the
guarded opening's output, for every mixed register input. -/
theorem main_clocks_after (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (ha : a ∈ Icc t (4 * S)) {input : State (Register ScalarModel.Lab.Letter)}
    (hOut : Reduced ((E.opening install s t).localOutput (a - t)) input σ) :
    simultaneousClocks Q S δ ((T).label s) ((T).switch s) a σ := by
  have hDate := (main_offer_dates s E.hS E.hn ht).1
  have hFlags := R.main_flags hDiv ht a ha
  refine main_clocks_of_covers ⟨hDate.1.trans ha.1, ha.2⟩ fun _ W target hAddress hCenter => ?_
  exact covers_of_datedBranches_main W R.gauge R.drive R.derivative (E.compared install s t)
    (E.compared_pilotOffer install s ht) hFlags (E.stock_reduced install s t)
    hOut target hAddress hCenter hTail

end QG.Scalar.Measurements.Laboratory.DatedRun
