import QG.Scalar.Fields.Flight.Instruments.FlightPilotFourier
import QG.Scalar.Measurements.Stations.Writing.StationCopyConditional

/-! Compact ordinary prefix images and uniform comparison for finite pilot words. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record prefixRecord)

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem flight_pilot_word {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} {K Y : Hilbert} (J : Split x.H K Y)
    {α : ℝ → Type*} (T : ∀ l, α l → PilotPlan w P N l C)
    (U V : ∀ l a i r, Fin ((T l a).arms i r).P → Unitary x.H x.H)
    (hV : ∀ D : Set Y.E, IsCompact D → ∃ E : Set Y.E, IsCompact E ∧
      ∀ l (a : α l) i r j, ∀ v ∈ D, stationPrefixIdleLift J (V l a i r j) v ∈ E)
    (hUV : ∀ D : Set Y.E, IsCompact D → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
      ∀ (a : α l) i, ∀ r ∈ (T l a).records, ∀ j, ∀ v ∈ D,
        ‖stationPrefixIdleLift J (U l a i r j) v - stationPrefixIdleLift J (V l a i r j) v‖ ≤ ε)
    (m : ℕ) {D : Set Y.E} (hD : IsCompact D) :
    let word := fun (l : ℝ) (a : α l)
      (W : ∀ i r, Fin ((T l a).arms i r).P → Unitary x.H x.H) (r : Record) (p : List (Fin 6)) =>
        (p.map (fun i => J.left.pull (stationPilotAtoms (T l a) W r i))).prod
    (∃ E : Set Y.E, IsCompact E ∧ ∀ l (a : α l) r (p : List (Fin 6)), p.length ≤ m →
      ∀ v ∈ D, word l a (V l a) r p v ∈ E) ∧
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ (a : α l), ∀ r ∈ (T l a).records, ∀ p : List (Fin 6), p.length ≤ m →
      ∀ v ∈ D, ‖word l a (U l a) r p v - word l a (V l a) r p v‖ ≤ ε := by
  intro word
  have hNil (l : ℝ) (a : α l)
      (W : ∀ i r, Fin ((T l a).arms i r).P → Unitary x.H x.H) (r : Record) (v : Y.E) :
      word l a W r [] v = v := by
    simp only [word, List.map_nil, List.prod_nil, one_apply_eq_self]
  have hCons (l : ℝ) (a : α l)
      (W : ∀ i r, Fin ((T l a).arms i r).P → Unitary x.H x.H) (r : Record)
      (i : Fin 6) (p : List (Fin 6)) (v : Y.E) :
      word l a W r (i :: p) v =
        J.left.pull (stationPilotAtoms (T l a) W r i) (word l a W r p v) := by
    simp only [word, List.map_cons, List.prod_cons, mul_apply_eq_comp]
  induction m with
  | zero =>
    refine ⟨⟨D, hD, ?_⟩, ?_⟩
    · intro l a r p hp v hv
      have hp₀ := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
      simpa only [hp₀, hNil] using hv
    · intro ε hε
      exact Eventually.of_forall fun l a r _ p hp v _ => by
        have hp₀ := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
        simpa only [hp₀, hNil, sub_self, norm_zero] using hε.le
  | succ m ih =>
    obtain ⟨⟨E, hE, hOrdinary⟩, hCompare⟩ := ih
    obtain ⟨F, hF, hLift⟩ := hV E hE
    obtain ⟨Z, hZ, hOutput⟩ := flight_pilot_outputs (w := w) J hF
    refine ⟨⟨D ∪ Z, hD.union hZ, ?_⟩, ?_⟩
    · intro l a r p hp v hv
      cases p with
      | nil => exact mem_union_left Z (by simpa only [hNil] using hv)
      | cons i p =>
        have hLength : p.length ≤ m := Nat.le_of_succ_le_succ hp
        let ρ := prefixRecord r i
        let y := word l a (V l a) r p v
        have hy : y ∈ E := hOrdinary l a r p hLength v hv
        apply mem_union_right D
        simpa only [hCons, stationPilotAtoms] using
          hOutput ((T l a).arms i ρ) (V l a i ρ) (r i) y (fun j => hLift l a i ρ j y hy)
    · intro ε hε
      filter_upwards [hCompare (ε / 2) (half_pos hε), hUV E hE (ε / 2) (half_pos hε)] with
        l hTail hHead a r hr p hp v hv
      cases p with
      | nil => simpa only [hNil, sub_self, norm_zero] using hε.le
      | cons i p =>
        have hLength : p.length ≤ m := Nat.le_of_succ_le_succ hp
        let ρ := prefixRecord r i
        let yU := word l a (U l a) r p v
        let yV := word l a (V l a) r p v
        have hy : yV ∈ E := hOrdinary l a r p hLength v hv
        have hChange : ‖yU - yV‖ ≤ ε / 2 := hTail a r hr p hLength v hv
        let X := J.left.pull (stationPilotAtoms (T l a) (U l a) r i)
        let Z := J.left.pull (stationPilotAtoms (T l a) (V l a) r i)
        have hAtom : ‖X‖ ≤ 1 ∧ ‖X yV - Z yV‖ ≤ ε / 2 :=
          flight_pilot_fourier ((T l a).arms i ρ) J (U l a i ρ) (V l a i ρ)
            (r i) (half_pos hε).le yV
            (fun j => hHead a i ρ ((T l a).paddedRecord r hr i) j yV hy)
        have hMove : ‖X yU - X yV‖ ≤ ε / 2 := by
          rw [← map_sub]
          exact (X.le_of_opNorm_le hAtom.1 _).trans (by simpa only [one_mul] using hChange)
        have hStep : ‖X yU - Z yV‖ ≤ ε := by
          calc
            _ ≤ ‖X yU - X yV‖ + ‖X yV - Z yV‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ε / 2 + ε / 2 := add_le_add hMove hAtom.2
            _ = ε := add_halves ε
        simpa only [hCons] using hStep

end QG.Scalar.Fields
