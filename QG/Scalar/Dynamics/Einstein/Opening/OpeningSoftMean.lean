import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoftGraph
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoftPair
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoftSecond

/-! The soft opening mean for a nearby unit comparison column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness Fields QG.Approximation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o

/-- On the soft interval where the comparison column stays close to the
launch, its centered graph controls the divided mean of the actual launch. -/
theorem opening_soft_mean (orders : QG.Scalar.Integration.RegisteredCutOrders X₀) {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice (D.factors F p o) completedSectors win.stage)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (z : Fin n → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k))
    {v : ℕ → (X₀).H.E} (hv : ∀ k, ‖v k‖ = 1)
    (hSoft : OpeningSoft (D.factors F p o) completedSectors win L b u v)
    {r : ℝ} (hr : 0 < r) (hNear : ∀ᶠ k in atTop, b k ≤ openingRadius win r (L k) →
      ‖launch W (b k • u k) (L k) - v k‖ ≤ (L k)^(-4/5:ℝ)) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      (L k)^(η-1) < b k → b k ≤ openingRadius win ρ (L k) →
        |rawMean (X₀).D.energy (launch W (b k • u k) (L k)) /
          (L k * (X₀).Q.cutoff.chart.energy (b k • u k)) - 1| < ε := by
  have hFree : (X₀).F = completedSectors.fock c.hbar := rfl
  obtain ⟨ρ, hρ, hGraph⟩ := opening_soft_graph hFree hRadial hη z hL hb
    (fun k => ⟨(hu k).1, (hu k).2.1, (hu k).2.2.1⟩) hv hSoft
  refine ⟨min ρ r, lt_min hρ hr, ?_⟩
  intro ε hε
  filter_upwards [hL.eventually_ge_atTop (1:ℝ), hb.eventually_lt_const zero_lt_one, hNear,
    hGraph ε hε, hL.eventually (opening_soft_second D F p o orders z),
    hL.eventually (opening_soft_pair (sharpReturn_trueEnergy_nonnegative X₀) hε)]
    with k hL₁ hb₁ hProximity hFirst hSecond hPair hAbove hBelow
  have hBelowGraph : b k ≤ openingRadius win ρ (L k) :=
    hBelow.trans (div_le_div_of_nonneg_right (min_le_left ρ r) (Real.sqrt_nonneg _))
  have hBelowNear : b k ≤ openingRadius win r (L k) :=
    hBelow.trans (div_le_div_of_nonneg_right (min_le_right ρ r) (Real.sqrt_nonneg _))
  obtain ⟨y, hy, hyNorm⟩ := hFirst hAbove hBelowGraph
  obtain ⟨hSpan, hUnit, hPositive, hData⟩ := hu k
  have hInv : (L k)⁻¹ ≤ b k := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [hη] : (-1:ℝ) ≤ η-1)).trans hAbove.le
  have hFloor : (L k)⁻¹ ≤ L k * (b k)^2 := calc
    _ = L k * ((L k)⁻¹)^2 := by field_simp [(hp k).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hp k).le) hInv 2) (hp k).le
  let q := (X₀).Q.cutoff.chart.energy (b k • u k)
  obtain ⟨_, _, hBall, hEnergy⟩ := D.entrance _ hData
  have hAgree := (D.background F p o).agrees _ hData hBall
  have hCompare : |q - (b k)^2| ≤ (1/2:ℝ) * (b k)^2 := by
    change |(D.background F p o).E (energyData c (b k • u k)) - freeEnergy (b k • u k)| ≤ _ at hEnergy
    rwa [hAgree, freeEnergy_smul, hUnit, mul_one] at hEnergy
  have hLower : (L k * (b k)^2)/2 ≤ L k * q := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hCompare).1 (hp k).le
    linarith only [h]
  have hUpper : L k * q ≤ 2*(L k * (b k)^2) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hCompare).2 (hp k).le
    linarith only [h, mul_nonneg (hp k).le (sq_nonneg (b k))]
  have hLaunchNorm : ‖launch W (b k • u k) (L k)‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (vacuum_norm X₀)
  exact hPair hFloor hLower hUpper hLaunchNorm (hSecond (u k) hSpan hUnit (b k) hPositive hb₁.le)
    (hProximity hBelowNear) hy hyNorm

end QG.Scalar.Dynamics.Einstein
