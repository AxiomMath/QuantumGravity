import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameReadings
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPlacement
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft
import QG.Scalar.Dynamics.Einstein.Opening.RelativeAbove
import QG.Scalar.Dynamics.Einstein.Opening.RelativePlane

/-! The divided launch energy on the soft opening interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness Fields QG.Approximation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "bg" => D.background F p o

set_option backward.isDefEq.respectTransparency false in
/-- The soft opening price controls the divided energy above the tiny
interval and below the radius selected for the radial comparison. -/
theorem opening_soft_relative (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice (D.factors F p o) completedSectors win.stage)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (z : Fin n → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k))
    (hSoft : OpeningSoft (D.factors F p o) completedSectors win L b u
      (fun k => unplacedFrame W (D.factors F p o) (L k) (energyData c (b k • u k)) (X₀).o)) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      (L k)^(η-1) < b k → b k ≤ openingRadius win ρ (L k) →
        |rawMean (X₀).D.energy (launch W (b k • u k) (L k)) /
          (L k * (X₀).Q.cutoff.chart.energy (b k • u k)) - 1| < ε := by
  have hPlacement := opening_placement D F p o orders (D.centres F p o le_rfl)
    hLow z L b u hL hp hb hu
  let v (k : ℕ) := launch W (b k • u k) (L k)
  let a₀ (k : ℕ) := (X₀).Q.cutoff.chart.energy (b k • u k)
  let w (k : ℕ) := unplacedFrame W (D.factors F p o) (L k) (energyData c (b k • u k)) (X₀).o
  obtain ⟨ρ, y, A, hρ, hA, hParticle, hScalar⟩ := OpeningSoft.price z hL hb
    (fun k => ⟨(hu k).1, (hu k).2.1, (hu k).2.2.1⟩) hSoft hRadial
  let a (k : ℕ) := normAmp (y k)^2
  let above (k : ℕ) := (L k)^(η-1) < b k
  let below (k : ℕ) := b k ≤ openingRadius win ρ (L k)
  let R (k : ℕ) := above k ∧ below k
  have hPos (k : ℕ) := (hu k).2.2.1
  have hEnergy (k : ℕ) : (b k)^2 / 2 ≤ a₀ k := by
    have h := opening_energy_floor D F p o (hu k).2.2.2
    rwa [freeEnergy_smul, (hu k).2.1, mul_one] at h
  have hNorm (k : ℕ) : ‖v k‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (vacuum_norm X₀)
  obtain ⟨T, hT, hCharge⟩ := charge_scaled_transfer (D.factors F p o) completedSectors rfl
    L b A hL hA y y a v w R hPlacement.1 hPlacement.2 (by
      filter_upwards [hL.eventually_ge_atTop (1 : ℝ),
        hL.eventually_ge_atTop (1 + (bg).bound * (bg).radius),
        hb.eventually_lt_const zero_lt_one, hScalar 1 zero_lt_one, hParticle]
        with k hk hCap hb₁ hCost hP hRegime
      have hFloor : (L k)⁻¹ ≤ b k := by
        rw [← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le hk
          (by linarith only [hη] : (-1 : ℝ) ≤ η-1)).trans hRegime.1.le
      refine ⟨hFloor, hb₁.le, ?_, hP hFloor hRegime.2⟩
      have hs := (hu k).2.2.2
      have hBall := (D.entrance _ hs).2.2.1
      have hBase : |a₀ k| ≤ (bg).bound * (bg).radius := by
        have h := energy_bound_in_ball bg hBall
        rwa [(bg).agrees _ hs hBall] at h
      have hAdd := abs_add_le (a k - a₀ k) (a₀ k)
      rw [sub_add_cancel] at hAdd
      have hB : (b k)^2 ≤ 1 := pow_le_one₀ (hPos k).le hb₁.le
      change |a k - a₀ k| ≤ 1 * (b k)^2 at hCost
      linarith only [hB, hAdd, hBase, hCap, hCost])
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  let good (k : ℕ) := |rawMean (X₀).D.energy (v k) / (L k * a₀ k) - 1| < ε
  change ∀ᶠ k in atTop, above k → below k → good k
  by_contra h
  have hBad : ∃ᶠ k in atTop, above k ∧ below k ∧ ¬good k := by
    simpa only [not_imp] using not_eventually.mp h
  obtain ⟨φ, hφ, hFail⟩ := extraction_of_frequently_atTop hBad
  have hTop := hφ.tendsto_atTop
  have hRel := relative_above_tiny (x := X₀) (L := L ∘ φ) (b := b ∘ φ) (E := a₀ ∘ φ)
    (a := a ∘ φ) (A := T ∘ φ) (v := v ∘ φ) hη (hL.comp hTop)
    (fun k => hPos (φ k)) (fun k => hEnergy (φ k)) (fun k => hNorm (φ k))
    (fun δ hδ => hTop.eventually (hT δ hδ))
    (fun δ hδ => (hTop.eventually (hScalar δ hδ)).mono fun _ hs _ => hs)
    ((hTop.eventually hCharge).mono fun k hk hAbove => hk ⟨hAbove, (hFail k).2.1⟩ 0)
  obtain ⟨k, hk⟩ := (hRel ε hε).exists
  exact (hFail k).2.2 (hk (hFail k).1)

end QG.Scalar.Dynamics.Einstein
