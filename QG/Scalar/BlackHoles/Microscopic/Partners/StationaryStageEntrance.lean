import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadMenu
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryStageContact

/-! The fixed rounded stage determines the entrance tests before the
common dyadic draw, including the reference flight and the original net. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Scalar.Records (degreeLines refiningMesh)
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open StationaryFirstZeroTrace StationaryFirstZeroSelection MainMassReference MainMassFlight
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

set_option maxHeartbeats 1200000 in
/-- Prepare both original early Haar tests at a fixed stage, on the
actual occupied half-net and all microscopic basis rows. Their
tolerances and failure bounds are available before the draw. -/
theorem eventually_prepareStageEntrances_uniform (k : ℕ) (A δ gap q : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) (hgap : 0 < gap) :
    ∃ (C : ℝ) (hC₁ : 1 < C) (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C)
      (_hframe : Real.pi ^ 4 / 4 ≤ C) (debit : ℝ), 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ}
        (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
        ∀ L : LivePartnerLayout B.clock.s l.val,
          let d := stagedStationaryMesh L k C A hC₁ hC hA
          ∃ (hprice : L.price = d.partner) (R : ReadyContact B d L hprice),
            (∀ G : StationaryContactData d,
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) G R.allocation R.exterior)
                (openingPorts B L hprice))) ∧
            ∀ (U : Entrance B d) (V : Hilbert) [FiniteDimensional ℂ V.E] [Nontrivial V.E]
              (enter : Iso V (Dits U.orient)) (entropy : ℝ),
              (Module.finrank ℂ V.E : ℝ) ≤ Real.exp entropy →
              entropy + gap * (r j)^2 ≤ d.rate * mass l.val (entry d B) ^ 2 →
              ∀ (levels : Finset ℕ), (∀ m : UpperLevel (d := d) (entry d B), m.val ∈ levels) →
                ∃ E : EarlyEntrance R U enter levels q,
                  ((E.cutoff + 1 : ℕ) : ℝ) * period d ≤
                    (1 + d.ε) * l.val.2.1^3 *
                      (travelTime (mainMassRate d F) (mass l.val (entry d B) / l.val.2.1) d.x₀ +
                        d.x₀^2 / debit + δ) := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  let H := (k : ℝ) + 2
  let K := ((degreeLines k).card : ℝ)
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hx : a / 2 ≤ 1/2 := by linarith only [(meshReciprocal_bounds k).2]
  have hH : 0 < H := by dsimp [H]; positivity
  have hK : 0 ≤ K := Nat.cast_nonneg _
  obtain ⟨Cmin, htests⟩ := eventually_roundedFirstHit_pair_uniform (x := x) (F := F) (degreeLines k)
    ρ a (a/2) H K 1 δ q hρ ha (half_pos ha) hx hH hK zero_lt_one hδ
  obtain ⟨C, hC₁, hC, hmin, hframe, hready⟩ := eventually_readyStageContact_uniform (x := x) k Cmin A hA
  obtain ⟨debit, hdebit, htests⟩ := htests C (zero_lt_one.trans hC₁)
  refine ⟨C, hC₁, hC, hframe, debit, hdebit, ?_⟩
  filter_upwards [hready, htests,
    eventually_exists_occupiedEntranceRows hgap hρ (show 0 < a / 2 / 3 by positivity)]
      with j hready htests hnet w f J B l hl L
  let d := stagedStationaryMesh L k C A hC₁ hC hA
  obtain ⟨hprice, R, hbands⟩ := hready B l hl L
  refine ⟨hprice, R, hbands, ?_⟩
  intro U V _ _ enter entropy hrank hrankgap levels hlevels
  have hwidth : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨root, N, hroot, hN, hdate, _, _, htest⟩ := htests B l hl d le_rfl le_rfl le_rfl
    le_rfl le_rfl Subset.rfl hwidth hmin le_rfl B.H R.allocation R.base R.exterior
  have heq : root = entryUpperRoot R.base (show main d (entry d B) from R.entryBand) :=
    Subtype.ext hroot
  subst root
  have hM : r j / 3 ≤ l.val.2.1 := by
    have h := l.property.2.1.1
    rw [hl] at h
    have hr : 0 ≤ r j := by unfold r; positivity
    linarith only [h, hr]
  have hmass : a / 2 / 3 * r j ≤ mass l.val (entry d B) := by
    calc
      _ = (a / 2) * (r j / 3) := by ring
      _ ≤ (a / 2) * l.val.2.1 := mul_le_mul_of_nonneg_left hM (half_pos ha).le
      _ ≤ _ := R.entryBand.1
  obtain ⟨Q, hQ, _, hhalf, hunit, hcap⟩ := hnet l.val hl d (entry d B) entropy V
    le_rfl hmass hrank hrankgap (U.frames.enter.comp enter)
  let _ : Nonempty Q := hQ.to_subtype
  let rows := entranceTestRows (fun i : Q => U.frames.enter (enter i))
  obtain ⟨_, _, hf, hs⟩ := htest levels hlevels _ rows hunit
    (by simpa only [hl, entryUpperRoot] using hcap)
  exact ⟨⟨hlevels, N, hN, Q, hQ, hhalf, hf, hs⟩, hdate⟩

/-- The same finite-test preparation on the specified physical system. -/
theorem eventually_prepareStageEntrances (k : ℕ) (A δ gap q : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) (hgap : 0 < gap) :
    ∃ (C : ℝ) (hC₁ : 1 < C) (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C)
      (_hframe : Real.pi ^ 4 / 4 ≤ C) (debit : ℝ), 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
        ∀ L : LivePartnerLayout B.clock.s l.val,
          let d := stagedStationaryMesh L k C A hC₁ hC hA
          ∃ (hprice : L.price = d.partner) (R : ReadyContact B d L hprice),
            (∀ G : StationaryContactData d,
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) G R.allocation R.exterior)
                (openingPorts B L hprice))) ∧
            ∀ (U : Entrance B d) (V : Hilbert) [FiniteDimensional ℂ V.E] [Nontrivial V.E]
              (enter : Iso V (Dits U.orient)) (entropy : ℝ),
              (Module.finrank ℂ V.E : ℝ) ≤ Real.exp entropy →
              entropy + gap * (r j)^2 ≤ d.rate * mass l.val (entry d B) ^ 2 →
              ∀ (levels : Finset ℕ), (∀ m : UpperLevel (d := d) (entry d B), m.val ∈ levels) →
                ∃ E : EarlyEntrance R U enter levels q,
                  ((E.cutoff + 1 : ℕ) : ℝ) * period d ≤
                    (1 + d.ε) * l.val.2.1^3 *
                      (travelTime (mainMassRate d F) (mass l.val (entry d B) / l.val.2.1) d.x₀ +
                        d.x₀^2 / debit + δ) := by
  obtain ⟨C, hC₁, hC, hframe, debit, hDebit, h⟩ :=
    eventually_prepareStageEntrances_uniform (x := x) (F := F) k A δ gap q hA hδ hgap
  exact ⟨C, hC₁, hC, hframe, debit, hDebit, h.mono fun _ hj => hj B⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
