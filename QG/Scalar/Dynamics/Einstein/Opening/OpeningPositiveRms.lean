import QG.Scalar.Fields.Newton.Cubic.NewtonAffineKicks
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCover
import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameReadings

/-! Uniform opening RMS on compact nonzero parts of a finite label plane. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields Recognition QG.Approximation QG.Spectral
open private momentum_comparison_price from QG.Scalar.Laboratory.NewtonMomentumTrial

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- Local temporal trials on the actual pulsed entries give one uniform
opening RMS bound on the compact nonzero part of the selected chart. -/
theorem opening_positive_rms (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {pack : Packets X₀} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data pack collision (D.factors F p o))
    (trials : ∀ a, smallData (X₀).Q.cutoff.chart.radius a → 0 < (X₀).Q.cutoff.chart.energy a →
      ∀ K : Set Label, IsCompact K → ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ b ∈ K, xNorm 2 (energyData c b - energyData c a) ≤ ρ →
      let u := newtonParticleEntry (D.factors F p o) (lateShear c) completedSectors
        whiteBasis L b completedSectors.vac
      ∃ (t : ℝ) (g y : (X₀).H.E), |t - (X₀).Q.cutoff.chart.energy a| ≤ η ∧
        ‖R.pulse.apply u - g‖ ≤ C * L^(-(7/8) : ℝ) ∧
        Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*t : ℝ) : ℂ)) g y ∧
        ‖y‖ ≤ C * L^(1/8 : ℝ)) :
    ∀ {n : ℕ} (z : Fin n → Label) (K : Set Label), IsCompact K →
      K ⊆ Submodule.span ℝ (range z) → (∀ a ∈ K, smallData D.s a) →
      (∀ a ∈ K, a ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ a ∈ K,
      rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * ε) := by
  intro n z K hK hSpan hSmall hNonzero ε hε
  have hSize (a : Label) (ha : a ∈ K) : xNorm 6 (energyData c a) ≤ D.δ :=
    (D.entrance a (hSmall a ha)).2.1
  have hGood := opening_goodFamily E z K hK hSpan D.entranceSize hSize
  have hθ : (X₀).θ.boundary = (lateShear c).boundary completedSectors whiteBasis := rfl
  have hFree : (X₀).F = completedSectors.fock c.hbar := rfl
  have hAssign : Assigned X₀ (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hPlace := newton_unplaced_launch hAssign W E (lateShear c) completedSectors whiteBasis
    hθ (D.centres F p o le_rfl) hLow K hK hGood 1
  have hSpatial := newton_launch_spatial R (lateShear c) completedSectors whiteBasis hFree K hK
  have hGraph₁ := newtonOpening_compact_powerGraph hAssign orders W (lateShear c)
    completedSectors whiteBasis hθ K hK 1 (1/8) (by norm_num)
  have hGraph₂ := newtonOpening_compact_powerGraph hAssign orders W (lateShear c)
    completedSectors whiteBasis hθ K hK 2 (1/8) (by norm_num)
  have hM : 0 ≤ (E).bound * (E).radius :=
    mul_nonneg (zero_le_one.trans (E).positive.2.2.2.1) (E).positive.1.le
  obtain ⟨K₀, hK₀, retain⟩ := newton_retained_pulse R
  have hη : 0 < ε/16 := by positivity
  refine opening_positive_cover D F p o z hK hSpan hSmall hη
    (fun L a => rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * ε)) ?_
  intro a ha
  have hPositive := (X₀).Q.cutoff.chart.positive a (hSmall a ha)
  have haEnergy : 0 < (X₀).Q.cutoff.chart.energy a :=
    lt_of_le_of_ne ((norm_nonneg _).trans hPositive.1) (fun h => hNonzero a ha (hPositive.2 h.symm))
  obtain ⟨ρ, hρ, C, _, compare⟩ := trials a (hSmall a ha) haEnergy K hK _ hη
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [compare, hSpatial, hPlace, hGraph₁, hGraph₂, newton_kicks_pair (X₀).D.positive hM hε,
    eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_ge_atTop (1+3*C),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/8)).eventually_ge_atTop (K₀+2*C+1)]
    with L trial spatial place graph₁ graph₂ rmsAt hL₁ hCut hGraph b hb hX hd
  let q := (X₀).Q.cutoff.chart.energy b
  let P₀ := momentum3 b
  let r := newtonParticleEntry (D.factors F p o) (lateShear c) completedSectors whiteBasis
    L b completedSectors.vac
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨t, g, y, ht, hClose, hy, hyNorm⟩ := trial b hb hX
  obtain ⟨k, hk, hkNorm⟩ := spatial b hb
  obtain ⟨g', y', hg', hy', hPrice⟩ := retain hL r g y k hy hk
  obtain ⟨err, cost⟩ := momentum_comparison_price hL₁ hK₀ hClose hyNorm hkNorm
  have hCone : ‖P₀‖ ≤ q := ((X₀).Q.cutoff.chart.positive b (hSmall b hb)).1
  have hScalar : |max t ‖P₀‖ - q| ≤ ε/8 := by
    have htq : |t - q| ≤ ε/8 := by
      rw [abs_sub_comm] at hd
      exact (abs_sub_le t ((X₀).Q.cutoff.chart.energy a) q).trans
        ((add_le_add ht hd).trans_eq (by ring))
    have h := (abs_max_sub_max_le_max t ‖P₀‖ q ‖P₀‖).trans
      (max_le htq (by rw [sub_self, abs_zero]; positivity))
    rwa [max_eq_left hCone] at h
  have hScale : max (L*t) ‖L • P₀‖ = L * max t ‖P₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_max_of_nonneg _ _ hL.le]
  have hr : ‖r‖ = 1 :=
    ((newtonParticleEntry (D.factors F p o) (lateShear c) completedSectors whiteBasis L b).norm_map
      _).trans completedSectors.vac_norm
  rw [hScale, hr, mul_one] at hPrice
  have hFace : ‖(X₀).energyMap (launch W b L) - (D.factors F p o).radial r‖ ≤ L⁻¹ := by
    have hMap : (X₀).energyMap (newtonUnplaced (D.factors F p o) (lateShear c)
        completedSectors whiteBasis L b completedSectors.vac) = (D.factors F p o).radial r := by
      change (X₀).energyMap ((D.factors F p o).particle r) = _
      rw [hAssign.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hMap, ← map_sub, (X₀).energyMap.norm_map]
    have hComparison := place b hb
    rw [pow_one] at hComparison
    exact hComparison
  have hPhys : Graph (X₀).D.energy.operator ((X₀).energyMap.symm g') ((X₀).energyMap.symm y') := by
    apply (transportGraph (sharpReturn_energy_transport X₀) freqMeas _ _).mpr
    rwa [(X₀).energyMap.apply_symm_apply, (X₀).energyMap.apply_symm_apply]
  have hUnit : ‖launch W b L‖ = 1 :=
    (((W).W (L • dilate L (amplitude c.hbar b))).norm_map (X₀).o).trans
      (QG.Cutoffs.vacuumNorm (X₀).D)
  have hUpper : |q| ≤ (E).bound * (E).radius := by
    have hBall := (D.entrance b (hSmall b hb)).2.2.1
    change |(X₀).Q.cutoff.chart.energy b| ≤ _
    rw [← (E).agrees b (hSmall b hb) hBall]
    exact energy_bound_in_ball E hBall
  refine rmsAt hUpper hScalar hUnit (by simpa only [Nat.cast_one] using graph₁ b hb)
    (by simpa only [Nat.cast_ofNat] using graph₂ b hb) ?_ hPhys ?_
  · rw [← (X₀).energyMap.norm_map, map_sub, (X₀).energyMap.apply_symm_apply]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((D.factors F p o).radial r) _).trans
      ((add_le_add hFace hg').trans (err.trans
        ((mul_le_mul_of_nonneg_right hCut (Real.rpow_nonneg hL.le _)).trans_eq
          (by rw [← Real.rpow_add hL]; norm_num))))
  · rw [← Complex.coe_smul, ← map_smul, ← map_sub, (X₀).energyMap.symm.norm_map, Complex.coe_smul]
    exact hPrice.trans (cost.trans
      ((mul_le_mul_of_nonneg_right hGraph (Real.rpow_nonneg hL.le _)).trans_eq
        (by rw [← Real.rpow_add hL]; norm_num)))

end QG.Scalar.Dynamics.Einstein
