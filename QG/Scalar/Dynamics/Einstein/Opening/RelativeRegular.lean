import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameReadings
import QG.Scalar.Dynamics.Einstein.Opening.RelativeAbove
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFit
import QG.Scalar.Dynamics.Einstein.Rotations.TinySelected

/-! The opening energy between the tiny interval and a compact set
away from the vacuum. Use one amplitude factor on the clock column
and integrate the derivative of the fitted charge on the launch ray. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Witness Fields QG.Approximation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants}

variable {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

set_option backward.isDefEq.respectTransparency false in
/-- On the same registered cut the compact opening and both shrinking
regimes together give the entire relative assertion, including the
maximal square-root domain for every nonzero label tested. -/
theorem relativeEnergy_of_fit (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (hMoves : ∀ U, Canonical.GoodFamily E U → ∀ f, Probe c f →
      ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ U, Canonical.Moves W E L ε d f)
    (ht : TinyRange W D.s) {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice (D.factors F p o) completedSectors win.stage)
    (hFit : OpeningFit W E (D.factors F p o) completedSectors win) :
    RelativeEnergy W := by
  apply relativeEnergy_of_normalized D F p o
  · exact fun _ z K hK hSpan hSmall _ hε =>
      opening_rms_of_moves D F p o hMoves z K hK hSpan hSmall hε
  intro n z
  obtain ⟨η, hη, hTiny⟩ := ht n z
  refine ⟨fun L => L^(η-1), hTiny, ?_⟩
  intro L₀ b u hL₀ hb hu
  let L (k : ℕ) := max 1 (L₀ k)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun k => le_max_right _ _) hL₀
  have hp (k : ℕ) : 0 < L k := zero_lt_one.trans_le (le_max_left _ _)
  have hSame : ∀ᶠ k in atTop, L k = L₀ k :=
    (hL₀.eventually_ge_atTop 1).mono fun _ h => max_eq_right h
  have hPlacement := opening_placement D F p o orders (D.centres F p o le_rfl) hLow z L b u hL hp hb hu
  let v (k : ℕ) := launch W (b k • u k) (L k)
  let a₀ (k : ℕ) := (X₀).Q.cutoff.chart.energy (b k • u k)
  let above (k : ℕ) := (L k)^(η-1) < b k
  obtain ⟨y, grad, a, A, hA, hParticle, hScalar⟩ :=
    opening_particle_fit D F p o hRadial hFit z L b u hL hp hb hu
  have hPos (k : ℕ) := (hu k).2.2.1
  have hEnergy (k : ℕ) : (b k)^2 / 2 ≤ a₀ k := by
    have h := opening_energy_floor D F p o (hu k).2.2.2
    rwa [freeEnergy_smul, (hu k).2.1, mul_one] at h
  have hNorm (k : ℕ) : ‖v k‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (vacuum_norm X₀)
  let w (k : ℕ) := unplacedFrame W (D.factors F p o) (L k) (energyData c (b k • u k)) (X₀).o
  obtain ⟨T,hT,hCharge⟩ := charge_scaled_transfer (D.factors F p o) completedSectors rfl
    L b A hL hA y grad a v w above hPlacement.1 hPlacement.2 (by
      filter_upwards [hL.eventually_ge_atTop (1 : ℝ),
        hL.eventually_ge_atTop (1 + (E).bound * (E).radius),
        hb.eventually_lt_const zero_lt_one, hScalar 1 zero_lt_one, hParticle]
        with k hk hCap hb₁ hCost hP hLarge
      have hFloor : (L k)⁻¹ ≤ b k := by
        rw [← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le hk
          (by linarith [hη.1] : (-1 : ℝ) ≤ η-1)).trans
            (le_of_lt (show (L k)^(η-1) < b k from hLarge))
      refine ⟨hFloor, hb₁.le, ?_, hP hFloor⟩
      have hs := (hu k).2.2.2
      have hBall := (D.entrance _ hs).2.2.1
      have hBase : |a₀ k| ≤ (E).bound * (E).radius := by
        have h := energy_bound_in_ball E hBall
        rwa [(E).agrees _ hs hBall] at h
      have hAdd := abs_add_le (a k - a₀ k) (a₀ k)
      rw [sub_add_cancel] at hAdd
      have hB : (b k)^2 ≤ 1 := pow_le_one₀ (hPos k).le hb₁.le
      linarith only [hB, hAdd, hBase, hCap, hCost])
  have hRel := relative_above_tiny (x := X₀) (a := a)
    hη.1 hL hPos hEnergy hNorm hT
    (fun δ hδ => (hScalar δ hδ).mono fun _ hs _ => hs) (hCharge.mono fun k hk hLarge => hk hLarge 0)
  intro ε hε
  filter_upwards [hSame, hRel ε hε] with k he ht
  simpa only [a₀, v, he] using ht

end QG.Scalar.Dynamics.Einstein
