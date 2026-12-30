import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalColumns
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalDetector
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAccurate

/-! A common nearby distance floor for the smooth dated outputs of the selected incident
columns. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private hit_columns_near from QG.Scalar.Laboratory.Newton.Probes.NewtonHitAccurate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem finite_dyad_le (B : ℝ) : {i : ℕ | r i ≤ B}.Finite := by
  have hTop : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hTop.eventually_gt_atTop B)
  exact (finite_Iio i₀).subset (fun i hi => lt_of_not_ge fun h => (hi₀ i h).not_ge hi)

variable {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {K : ℕ → ℕ → Op completedHilbert}

/-- One distance floor works for both placements and all positive central
energies, uniformly over the selected detector menus and capped shell indices
at each dyad. -/
theorem newton_global_distance (g : Bump) (s : Schedule) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a)
    (hK : ∀ i, NewtonColourAt w U (fun _ => 1) (· = i) (K i))
    (hCompress : ∀ i D, 0 ≤ D → ∀ n : ℕ,
      let P : Op completedHilbert := (base c).F.energy.P (Iic D)
      P * K i n * P = w.datedShell completedSectors (U D) i * newtonHitQ n)
    {G : ℕ → ℕ → Set (Op completedHilbert)}
    (hG : ∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j, NewtonHitSelected (newtonGlobalBand c m j) 15 R) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space → ∀ᶠ j : ℕ in atTop,
      ∀ m ≤ j, ∀ n : ℕ, n+1 ≤ ⌊(r j)^5⌋₊ → ∀ R ∈ G m j,
        ∀ j' : ℕ, r j' ≤ 64*r j → ∀ i : ℕ, r (w.d+i) ≤ (r j)^64 →
          ∀ hV : MeasurableSet {p : Space3 | frequency c p < ((m : ℝ)*r j)⁻¹},
            ActsOnHidden c hV n (K i n) → ∀ b : Bool, ∀ d > (0 : ℝ),
              let E : Spectrum completedHilbert := (base c).F.energy
              let S := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
              let X := newtonHitPlacement c s j b d * (R * newtonHitQ n)
              ‖(1 - nearTest c g space j) *
                (E.P (newtonColourBand d 10) *
                  (S * (w.datedShell completedSectors (U (2*d)) i * (S * X))))‖ ≤ ((r j)^10)⁻¹ := by
  classical
  have ready (j : ℕ) : ∀ᶠ u : ℝ in atTop,
      ∀ m ≤ j, ∀ n : ℕ, n+1 ≤ ⌊(r j)^5⌋₊ → ∀ R ∈ G m j,
        ∀ j' : ℕ, r j' ≤ 64*r j → ∀ i : ℕ, r (w.d+i) ≤ (r j)^64 →
          ∀ hV : MeasurableSet {p : Space3 | frequency c p < ((m : ℝ)*r j)⁻¹},
            ActsOnHidden c hV n (K i n) → ∀ b : Bool, ∀ d > (0 : ℝ),
              let E : Spectrum completedHilbert := (base c).F.energy
              let S := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
              let X := newtonHitPlacement c s j b d * (R * newtonHitQ n)
              ‖(1 - nearbyLift c (nearBand_measurable c j) g u) *
                (E.P (newtonColourBand d 10) *
                  (S * (w.datedShell completedSectors (U (2*d)) i * (S * X))))‖ ≤ ((r j)^10)⁻¹ := by
    apply (eventually_all_finite (finite_Iic j)).mpr
    intro m _
    have counts : {n : ℕ | n+1 ≤ ⌊(r j)^5⌋₊}.Finite :=
      (finite_Iic ⌊(r j)^5⌋₊).subset (fun _ hn => Nat.le_of_succ_le hn)
    apply (eventually_all_finite counts).mpr
    intro n hn
    apply (eventually_all_finite (hG m j).1).mpr
    intro R hR
    apply (eventually_all_finite (finite_dyad_le (64*r j))).mpr
    intro j' _
    have shells : {i : ℕ | r (w.d+i) ≤ (r j)^64}.Finite :=
      (finite_dyad_le ((r j)^64)).subset fun i hi =>
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i ≤ w.d+i by omega)).trans hi
    apply (eventually_all_finite shells).mpr
    intro i _
    apply eventually_all.mpr
    intro hV
    by_cases act : ActsOnHidden c hV n (K i n)
    · have hNear : newtonGlobalBand c m j ⊆ nearBand c j := inter_subset_left
      have hExterior : newtonGlobalBand c m j ⊆ {p : Space3 | ((m : ℝ)*r j)⁻¹ ≤ frequency c p} :=
        inter_subset_right
      have hTol : 0 < ((r j)^10)⁻¹ := by unfold r; positivity
      have hStage : 2 ≤ w.J i := (by norm_num : (2 : ℝ) ≤ 3).trans (w.stage i).1
      have both : ∀ᶠ u : ℝ in atTop, ∀ b : Bool, ∀ d > (0 : ℝ),
          let E : Spectrum completedHilbert := (base c).F.energy
          let S := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
          let X := newtonHitPlacement c s j b d * (R * newtonHitQ n)
          ‖(1 - nearbyLift c (nearBand_measurable c j) g u) *
            (E.P (newtonColourBand d 10) *
              (S * (w.datedShell completedSectors (U (2*d)) i * (S * X))))‖ ≤ ((r j)^10)⁻¹ := by
        apply eventually_all.mpr
        intro b
        let X (d : Ioi (0 : ℝ)) := newtonHitPlacement c s j b d.val * (R * newtonHitQ n)
        have hPlaced := ((hG m j).2 R hR).placement c s j n b
        obtain ⟨M, hM, hBound⟩ := hPlaced.bounded
        have hX : NewtonHitColumns (newtonGlobalBand c m j) n 15 X :=
          ⟨⟨M, hM, fun d => hBound d.val⟩, fun d => hPlaced.count d.val,
            hPlaced.uniform.reindex Subtype.val⟩
        have hDated := newton_global_columns_dated hX hδ ha hStage (r j') (r (w.d+i))
          (hK i) act hExterior i (fun D hD => hCompress i D hD n)
        exact (hit_columns_near g hNear hn hDated hTol).mono fun _ hu d hd => hu ⟨d,hd⟩
      exact both.mono fun _ hu _ => hu
    · exact Eventually.of_forall fun _ h => (act h).elim
  choose space₀ later using fun j => eventually_atTop.mp (ready j)
  exact ⟨space₀, fun space hSpace => Eventually.of_forall fun j => later j (space j) (hSpace j)⟩

end QG.Scalar.Fields
