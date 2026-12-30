import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandGap

/-! Physical contacts and terminal separation on the same fixed stage
of the refining mesh before the entrance draw. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Scalar.Records (degreeLines refiningMesh)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- Before the draw, all live keys at a ready dyad have the same
refining stage, size limits, and physical contact margins. The
quantifier over the layout keeps the actual reserve from that key. -/
theorem eventually_readyStageContact_uniform (k : ℕ) (Cmin A : ℝ)
    (hA : 8 * Real.pi + 2 < A) :
    ∃ (C : ℝ) (hC₁ : 1 < C) (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C),
      Cmin ≤ C ∧ Real.pi ^ 4 / 4 ≤ C ∧
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
        ∀ L : LivePartnerLayout B.clock.s l.val,
          let d := stagedStationaryMesh L k C A hC₁ hC hA
          ∃ hprice : L.price = d.partner, ∃ R : ReadyContact B d L hprice,
            ∀ G : StationaryContactData d,
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) G R.allocation R.exterior)
                (openingPorts B L hprice)) := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  let H := (k : ℝ) + 2
  let K := ((degreeLines k).card : ℝ)
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hA₀ : 0 ≤ A := by linarith only [hA, Real.pi_pos]
  obtain ⟨C₀, hcontact⟩ := eventually_readyContact_uniform (x := x)
    ρ a (a/2) H K 1 A hρ ha (by positivity) hH hK zero_lt_one hA₀
  let C := max (max C₀ Cmin) (max 2 (max ((partnerPortGridPrice 1 6 : ℝ)) (Real.pi ^ 4 / 4)))
  have hC₂ : 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : 1 < C := (by norm_num : (1 : ℝ) < 2).trans_le hC₂
  have hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC₁,hC,(le_max_right _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  filter_upwards [hcontact C hC₁.le, StationaryExterior.eventually_exitBandGap_uniform (x := x) C A H
    hC₁.le hA₀] with j hready hgap w f J F B l hl L
  let d := stagedStationaryMesh L k C A hC₁ hC hA
  have hwidth : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  have hC₀ : C₀ ≤ d.C := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨R⟩ := hready B l hl d le_rfl le_rfl le_rfl le_rfl le_rfl hwidth hC₀ le_rfl le_rfl L rfl
  exact ⟨rfl,R,fun G => ⟨StationaryExterior.exitBands G R.allocation R.exterior
    R.design.lengthPositive R.design (hgap B l hl d le_rfl le_rfl le_rfl)⟩⟩

/-- Fixed-stage readiness on the given system. -/
theorem eventually_readyStageContact (k : ℕ) (Cmin A : ℝ)
    (hA : 8 * Real.pi + 2 < A) :
    ∃ (C : ℝ) (hC₁ : 1 < C) (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C),
      Cmin ≤ C ∧ Real.pi ^ 4 / 4 ≤ C ∧
      ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
        ∀ L : LivePartnerLayout B.clock.s l.val,
          let d := stagedStationaryMesh L k C A hC₁ hC hA
          ∃ hprice : L.price = d.partner, ∃ R : ReadyContact B d L hprice,
            ∀ G : StationaryContactData d,
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) G R.allocation R.exterior)
                (openingPorts B L hprice)) := by
  obtain ⟨C, hC₁, hC, hmin, hframe, h⟩ := eventually_readyStageContact_uniform (x := x) k Cmin A hA
  exact ⟨C, hC₁, hC, hmin, hframe, h.mono fun _ hj => hj B⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
