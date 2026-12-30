import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedFlightSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedLogicalResidenceSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstHitMenu

/-! A single reference visit and two compatible Haar tests on the
literal live rounded entrance. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic

open StationaryFirstZeroTrace StationaryFirstZeroSelection MainMassReference MainMassFlight

/-- Both first-hit test allowances fit the same entrance net and the
same original mixer tuple. In the first test the squared tolerance is
scaled for the visit count. The second uses the original residence
tolerance at a visit fixed before the test rows or mixer. -/
theorem eventually_roundedFirstHit_pair_uniform
    {c : Constants} {x : Realized c} {F : Barrier}
    (modes : Finset ModeIndex) (ρ a x₀ Hmax K width δ q : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hx₂ : x₀ ≤ 1/2)
    (hH : 0 < Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ}
        (S : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
          (d.list.card : ℝ) ≤ K → d.list ⊆ modes → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax →
          ∀ (H : Harmonics) (A : Allocation d) (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
          let initial := QG.Canonical.BH.IdleLaw.entry d S
          let R := r l.val.1
          let t := stationaryResidenceThreshold R
          let t₀ := R ^ (-6 : ℝ) * t
          let t₁ := R ^ (-2 : ℝ) * t
          ∃ (root : UpperLevel (d := d) initial) (N : ℕ),
            root.val = initial ∧ N + 1 ≤ root.val ∧
            ((N+1 : ℕ) : ℝ) * period d ≤
              (1 + d.ε) * l.val.2.1^3 *
                (travelTime (mainMassRate d F) (mass l.val initial / l.val.2.1) d.x₀ +
                  d.x₀^2 / debit + δ) ∧
            0 < t₀ ∧ 0 < t₁ ∧
            ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
              (ι : Type) [Fintype ι] [Nonempty ι]
              (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
              (∀ i, ‖rows i‖ = 1) →
              (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
                Real.exp ((dimension d root.val : ℝ) * t₀ / 32) →
              let μ := mixerTupleHaar (fun m : levels => dimension d m.val)
              let first := logicalMenuError x H A root (F := F) G E levels hlevels rows
              let survival := survivalMenuError A root (F := F) G E N levels hlevels rows
              Continuous first ∧ Continuous survival ∧
              μ {z | t₀ / 2 < first z} ≤ ENNReal.ofReal (R ^ (-q)) ∧
              μ {z | t₁ / 2 < survival z} ≤ ENNReal.ofReal (R ^ (-q)) := by
  obtain ⟨Cflight, flight⟩ := eventually_roundedReferenceFlightMenu_uniform (x := x) (F := F)
    modes ρ a x₀ Hmax K width δ hρ ha hx₀ hx₂ hH hK hwidth hδ (p := 2) (by norm_num) q
  obtain ⟨Cfirst, first⟩ := eventually_roundedLogicalResidenceTest_exp_uniform (x := x)
    ρ a x₀ Hmax K width hρ ha hx₀ hH.le hK hwidth (p := 6) (by norm_num) q
  refine ⟨max Cflight Cfirst, fun Cmax hCmax => ?_⟩
  obtain ⟨debit, hd, hflight⟩ := flight Cmax hCmax
  refine ⟨debit, hd, ?_⟩
  filter_upwards [hflight, first Cmax hCmax] with j hjFlight hjFirst w f J S l hl d hrate hlo hx hhi hcard
    hmodes hwidth' hlC hCu H A G E
  obtain ⟨root, N, hr, hN, hage, ht, hsurv⟩ := hjFlight S l hl d hrate hlo hx hhi hcard
    hmodes hwidth' ((le_max_left _ _).trans hlC) hCu A G E
  let R := r l.val.1
  let t := stationaryResidenceThreshold R
  let t₀ := R ^ (-6 : ℝ) * t
  let t₁ := R ^ (-2 : ℝ) * t
  have hR : 0 < R := by unfold R r; positivity
  have hR₁ : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ht' : 0 < t := sq_pos_of_pos (div_pos (Real.rpow_pos_of_pos hR _) (by norm_num))
  have ht₀ : 0 < t₀ := mul_pos (Real.rpow_pos_of_pos hR _) ht'
  refine ⟨root, N, hr, hN, hage, ht₀, mul_pos (Real.rpow_pos_of_pos hR _) ht', ?_⟩
  intro levels hlevels ι instFintype instNonempty rows hunit hcap
  obtain ⟨hfc, _, hfb⟩ :=
    hjFirst S l hl d hrate hlo hx hhi hcard hwidth' ((le_max_right _ _).trans hlC) hCu
      H A G E root hr levels hlevels ι rows hunit hcap
  have hcap' : (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
      Real.exp ((dimension d root.val : ℝ) * (R ^ (-2 : ℝ) * (1/2 * t)) / 16) := by
    refine hcap.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
    rw [show (dimension d root.val : ℝ) * (R ^ (-2 : ℝ) * (1/2 * t)) / 16 =
      (dimension d root.val : ℝ) * t₁ / 32 by dsimp only [t₁]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show t₀ ≤ t₁ from
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)) ht'.le)
      (Nat.cast_nonneg _)) (by norm_num)
  obtain ⟨hsc, hsb⟩ := hsurv levels hlevels ι rows hunit hcap'
  refine ⟨hfc, hsc, hfb, ?_⟩
  have he : R ^ (-2 : ℝ) * (1/2 * t) = t₁ / 2 := by dsimp only [t₁]; ring
  change (mixerTupleHaar (fun m : levels => dimension d m.val))
    {z | R ^ (-2 : ℝ) * (1/2 * t) < survivalMenuError A root (F := F) G E N levels hlevels rows z} ≤ _ at hsb
  rwa [he] at hsb

/-- The same finite-test preparation on the specified physical system. -/
theorem eventually_roundedFirstHit_pair
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F}
    (modes : Finset ModeIndex) (ρ a x₀ Hmax K width δ q : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hx₂ : x₀ ≤ 1/2)
    (hH : 0 < Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
          (d.list.card : ℝ) ≤ K → d.list ⊆ modes → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax →
          ∀ (H : Harmonics) (A : Allocation d) (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
          let initial := QG.Canonical.BH.IdleLaw.entry d S
          let R := r l.val.1
          let t := stationaryResidenceThreshold R
          let t₀ := R ^ (-6 : ℝ) * t
          let t₁ := R ^ (-2 : ℝ) * t
          ∃ (root : UpperLevel (d := d) initial) (N : ℕ),
            root.val = initial ∧ N + 1 ≤ root.val ∧
            ((N+1 : ℕ) : ℝ) * period d ≤
              (1 + d.ε) * l.val.2.1^3 *
                (travelTime (mainMassRate d F) (mass l.val initial / l.val.2.1) d.x₀ +
                  d.x₀^2 / debit + δ) ∧
            0 < t₀ ∧ 0 < t₁ ∧
            ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
              (ι : Type) [Fintype ι] [Nonempty ι]
              (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
              (∀ i, ‖rows i‖ = 1) →
              (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
                Real.exp ((dimension d root.val : ℝ) * t₀ / 32) →
              let μ := mixerTupleHaar (fun m : levels => dimension d m.val)
              let first := logicalMenuError x H A root (F := F) G E levels hlevels rows
              let survival := survivalMenuError A root (F := F) G E N levels hlevels rows
              Continuous first ∧ Continuous survival ∧
              μ {z | t₀ / 2 < first z} ≤ ENNReal.ofReal (R ^ (-q)) ∧
              μ {z | t₁ / 2 < survival z} ≤ ENNReal.ofReal (R ^ (-q)) := by
  obtain ⟨C₀, h⟩ := eventually_roundedFirstHit_pair_uniform (x := x) (F := F)
    modes ρ a x₀ Hmax K width δ q hρ ha hx₀ hx₂ hH hK hwidth hδ
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨debit, hDebit, h⟩ := h Cmax hCmax
  exact ⟨debit, hDebit, h.mono fun _ hj => hj S⟩

end QG.Scalar.Microscopic
