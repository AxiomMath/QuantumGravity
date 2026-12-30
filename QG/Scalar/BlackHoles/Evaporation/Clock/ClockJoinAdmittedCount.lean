import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTerminalCount
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictExitFirstHit

/-! Native particle-number bounds for the departed part of the actual
continued seed on the installed stationary opening. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic QG.Recognition
open QG.Canonical.BH.IdleLaw (Feed Live entry)
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open QG.Scalar.Scattering (finiteCount_iff finiteCount_mono)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QG.Scalar.Evaporation.ClockJoinAdmittedCount

open ClockJoinCountWindow ClockJoinPlacedCountWindow ClockJoinReachedCount ClockJoinTerminalCount
open PhysicalStationaryOpening (Family)
open PhysicalStrictExitWindow (eventually_active_period_le_sq)
open PhysicalStrictExitFirstHit (eventually_admitted_flight_window_at)
open private seed_initial from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictExitWindow

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {L : ℝ} {F : Barrier} {B : Canonical.BH.System w f L F}

variable (A : Family B) (key : Live B)
local notation "𝒫" => A.table.atKey key

/-- The exact rounded level price of the occupied entrance is at most
three times the live key mass. Positivity of the installed entry forces
positivity of its unrounded argument. -/
theorem entry_levelPrice_le : PartnerWalk.levelPrice (𝒫).d (𝒫).initial ≤ 3 * key.val.2.1 := by
  let E := A.atKey key
  have hs := E.contact.spacing_pos
  have hmass : 0 < key.val.2.1 := by
    have hR : 0 < r key.val.1 := by unfold r; positivity
    linarith only [key.property.2.1.1, hR]
  have hthreshold : 0 < threshold key.val := by unfold threshold r; positivity
  have hi : 0 < entry E.d B := by
    by_contra! h
    have hhi := E.entryHigh
    rw [Nat.eq_zero_of_le_zero h, IdleLaw.mass, Nat.cast_zero, zero_mul] at hhi
    exact (lt_asymm hthreshold) hhi
  have hp : 0 < key.val.2.1 - QG.Canonical.BH.IdleLaw.stopped B key.val - E.d.partner - reserve key.val := by
    by_contra! h
    apply hi.ne'
    unfold QG.Canonical.BH.IdleLaw.entry Driven.nearest
    exact Nat.ceil_eq_zero.mpr (by linarith only [div_nonpos_of_nonpos_of_nonneg h hs.le])
  have hreserve : 0 ≤ reserve key.val := div_nonneg hmass.le (Real.sqrt_nonneg _)
  have hpartner : E.d.partner ≤ key.val.2.1 := by
    linarith only [hp, hreserve, key.property.2.2.2.1.1]
  change PartnerWalk.levelPrice E.d (entry E.d B) ≤ 3 * key.val.2.1
  rw [PartnerWalk.levelPrice, ite_eq_left E.entryHigh]
  linarith only [E.entryBand.2, hpartner]

/-- Every occupied rounded line of either exact strong exit has at
least one grid spacing. There is no uniform lower bound required on
the selected main-list or partner band constants. -/
theorem admittedStrongExits_finiteCount {b : Radius} {p : Body.Calibration b}
    (G : Feed p 𝒫) (g : Mat3) (e : PartnerFrame.Signs) (j : Fin (𝒫).orient) :
    let v := QG.Canonical.BH.IdleLaw.seed G g e j
    let N := ⌊PartnerWalk.levelPrice (𝒫).d (𝒫).initial / spacing key.val⌋₊
    finiteCount x N ((𝒫).transport.out v) ∧ finiteCount x N ((𝒫).transport.outPhys v) := by
  let E := A.atKey key
  let v := QG.Canonical.BH.IdleLaw.seed G g e j
  have hv := seed_initial A key G g e j
  have hBand := StationaryExterior.exits_positiveRoundedBands E.contact E.allocation E.partnerDesign
    E.exterior E.partnerClearance E.decay (entry E.d B) hv
  have hAtom := StationaryExterior.exits_gridAtom E.contact E.allocation E.partnerDesign
    E.exterior E.partnerClearance E.decay (entry E.d B) hv
  let q := PartnerWalk.levelPrice (𝒫).d (𝒫).initial
  have hCount (u : x.H.E) (hu : u ∈ ({(𝒫).transport.out v, (𝒫).transport.outPhys v} : Set x.H.E))
      (hq : (gridFieldEnergy x key.val).P {q} u = u) :
      finiteCount x ⌊q / spacing key.val⌋₊ u := by
    exact finiteCount_of_roundedAtom E.contact.spacing_pos hq (hBand u hu)
  exact ⟨hCount ((𝒫).transport.out v) (by simp) hAtom.1,
    hCount ((𝒫).transport.outPhys v) (by simp) hAtom.2⟩

/-- The installed opening price divided by one rounded spacing fits
the travelling count cap. The original active period gives a uniform
bound even as the selected list's parameters vary with the key. -/
theorem eventually_entry_travel_cap (A : Family B) :
    ∀ᶠ R : ℝ in atTop, ∀ key : Live B, active R key.val.1 →
      let P := A.table.atKey key
      ⌊PartnerWalk.levelPrice P.d P.initial / spacing key.val⌋₊ ≤ highTravelCap key.val := by
  filter_upwards [eventually_active_period_le_sq (B := B), eventually_ge_atTop (7000 : ℝ)]
    with R hperiod hR key hkey P
  let E := A.atKey key
  have hM₂ : key.val.2.1 ≤ 9 * R := by
    linarith only [hkey.2, key.property.2.1.2, show 0 ≤ R by linarith only [hR]]
  have hε : 0 ≤ E.d.ε := E.d.allowed.2.2.2.2.2.1.1.le
  have hM : 0 < key.val.2.1 := by
    have hR : 0 < r key.val.1 := by unfold r; positivity
    linarith only [key.property.2.1.1, hR]
  have hz : 0 ≤ key.val.2.1 * length₂ key.val := mul_nonneg hM.le (sq_nonneg _)
  have hscaled : key.val.2.1 * length₂ key.val ≤ period E.d := by
    unfold period
    nlinarith only [mul_nonneg hε hz]
  have hinv : (spacing key.val)⁻¹ ≤ R ^ 2 := by
    rw [spacing, inv_div]
    exact ((div_le_self hz (by linarith only [Real.pi_gt_three])).trans hscaled).trans
      (hperiod key hkey E.d)
  have hQ : PartnerWalk.levelPrice P.d P.initial ≤ 27 * R := by
    linarith only [entry_levelPrice_le A key, hM₂]
  have hcap : PartnerWalk.levelPrice P.d P.initial / spacing key.val ≤ r key.val.1 ^ 4 := by
    have hR₀ : 0 ≤ R := by linarith only [hR]
    calc
      _ ≤ (27 * R) / spacing key.val := div_le_div_of_nonneg_right hQ E.contact.spacing_pos.le
      _ ≤ (27 * R) * R ^ 2 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ (R / 4) ^ 4 := by
        have hh := mul_le_mul_of_nonneg_right (show 27 ≤ R / 256 by linarith only [hR])
          (pow_nonneg hR₀ 3)
        convert hh using 1 <;> ring
      _ ≤ r key.val.1 ^ 4 := pow_le_pow_left₀ (by positivity) hkey.1 4
  exact Nat.floor_mono hcap

/-- The actual stationary strong exits fit the native travelling cap
uniformly on all active keys. -/
theorem eventually_admittedStrongExits_travel {b : Radius} {p : Body.Calibration b} (A : Family B) :
    ∀ᶠ R : ℝ in atTop, ∀ key : Live B, active R key.val.1 →
      let P := A.table.atKey key
      ∀ (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs) (j : Fin P.orient),
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        finiteCount x (highTravelCap key.val) (P.transport.out v) ∧
          finiteCount x (highTravelCap key.val) (P.transport.outPhys v) := by
  filter_upwards [eventually_entry_travel_cap A] with R hcap key hkey P G g e j
  have h := admittedStrongExits_finiteCount A key G g e j
  exact ⟨finiteCount_mono (hcap key hkey) h.1, finiteCount_mono (hcap key hkey) h.2⟩

/-- At the required terminal flight margin the exact departed pair,
including every exit outcome and both controlled signs, loses at most
the rapid real-age bound times the old norm under the upstream joint
count cut. The finish test is on this same admitted original seed. -/
theorem eventually_admitted_departedPair_cutoff {b : Radius} {p : Body.Calibration b}
    (A : Family B) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ key : Live B, active R key.val.1 →
      let P := A.table.atKey key
      ∀ (G : Feed p P) {g : Mat3}, spinFrame g → ∀ (e : PartnerFrame.Signs)
        (j : Fin P.orient) (i : Fin 3) (N : ℕ) (age : ℝ) (outcome : Option ℕ),
        (N : ℝ) * period P.d + 2 * R ^ (5 / 2 : ℝ) ≤ age →
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        PartnerComparison.Finished P.transport N (r key.val.1 ^ (-((n : ℝ) + 1))) v →
        ∀ {old : x.H.E}, finiteCount x (oldPrecutCap key.val) old →
        let J := openingWaveCombine x B.H key.val
        let u := J.joint.pair old (P.axes.rotate g e
          (QG.Canonical.BH.IdleLaw.moving P G.E (.departed i outcome) age none v))
        ‖u - nativeJointCutoff x B.H key.val (placedHighCap key.val) u‖ ≤ ‖old‖ * R ^ (-(n : ℝ)) := by
  filter_upwards [eventually_admittedStrongExits_travel (p := p) A,
    eventually_admitted_flight_window_at (p := p) A n] with R hcount hflight key hkey P G g hg e j
      i N age outcome hdate v htail old hold
  have hPhys := (hcount key hkey G g e j).2
  let ref := if i = 0 then P.transport.outPhys v else 0
  have href : finiteCount x (highTravelCap key.val) ref := by
    by_cases hi : i = 0
    · simpa only [ref, ite_eq_left hi] using hPhys
    · simp only [ref, ite_eq_right hi]
      exact (finiteCount_iff _ _).mpr (fun m _ => by
        exact QG.Scalar.Fields.wave_zero (sectors x) m)
  have h := (hflight key hkey G hg e j i N age hdate htail).2
  exact (departedPair_cutoff_error G.E outcome i age v hg e le_rfl hold href).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))

end QG.Scalar.Evaporation.ClockJoinAdmittedCount
