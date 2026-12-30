import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertion
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData

/-! Broad-clock bounds for radial time insertion and signed free flight. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private movingPower_reached_flight from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFlight

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- The broad-band input gives an order-zero time insertion of size `R * H`. -/
def BroadTimeBand (f : Factors x) (S : Sectors x.H) (l t : ℝ) (y grad : Amp)
    (a : ℝ) (k : ℕ) : Prop :=
  ∀ {R : ℝ}, 1 ≤ R → R ≤ l^(41/100:ℝ) → ∀ {v : x.H.E} {H : ℝ}, ‖v‖ ≤ H →
    (S.fock c.hbar).energy.graphBound k v (H*R^k) →
    ClockRawTimeComparison f S l t y grad a v 0 (R*H)

/-- A higher input graph gives the time insertion in a fixed output graph. -/
def BroadTimeGraph (f : Factors x) (S : Sectors x.H) (l t : ℝ) (y grad : Amp)
    (a : ℝ) (m k : ℕ) : Prop :=
  ∀ (v : x.H.E) (H : ℝ), (S.fock c.hbar).energy.graphBound k v H →
    ClockRawTimeComparison f S l t y grad a v m (l^(-1+1/16:ℝ)*H)

set_option maxHeartbeats 1000000 in
/-- A single positive stage threshold gives both broad-band and fixed-graph
time prices at the free endpoint. -/
theorem softBroadClock (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ j, 0 ≤ M j) →
      (∃ k : ℕ, ∀ᶠ l : ℝ in atTop, ∀ t : ℝ, t ≠ 0 →
        ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
        xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (l^5) : ℝ)) ≤ ε →
        BroadTimeBand f S l t y y ((normAmp y)^2) k) ∧
      ∀ m : ℕ, ∃ k : ℕ, ∀ᶠ l : ℝ in atTop, ∀ t : ℝ, t ≠ 0 →
        ∀ {y : Amp}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) → Amplitude (toAmp c y) →
        xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (l^5) : ℝ)) ≤ ε →
        BroadTimeGraph f S l t y y ((normAmp y)^2) m k := by
  have hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  obtain ⟨εBand,hεBand,hBand⟩ :=
    softEnergy_reached_radial_pullback R₀ S hF hControl hLower hUpper hOrder
  obtain ⟨εGraph,hεGraph,hGraph⟩ := softEnergy_reached_radial_graph R₀ S hF hControl
    hLower hUpper hd₀ hRadial hRadialInv hOrders
  refine ⟨min εBand εGraph,lt_min hεBand hεGraph,?_⟩
  intro M hM
  constructor
  · obtain ⟨k,_,hBand⟩ := hBand M hM (ξ := 1/2) (by norm_num)
    refine ⟨k,?_⟩
    filter_upwards [hBand,eventually_ge_atTop (1:ℝ)] with l hBand hl
    intro t ht y hy hY ha hStage R hR hRange v H hv hTop
    right
    refine ⟨rfl,rfl,?_⟩
    intro a hEval
    rw [fittedDisplacement_eq_soft S ht] at hEval ⊢
    have hl₀ := zero_lt_one.trans_le hl
    have hR₀ := zero_le_one.trans hR
    have hH := (norm_nonneg _).trans hv
    have hRange' := hRange.trans
      (Real.rpow_le_rpow_of_exponent_le hl (show (41/100:ℝ) ≤ 9/10 by norm_num))
    have hTop' : x.F.energy.graphBound k v (H*R^k) := by rwa [hF]
    obtain ⟨err,hEval',hErr⟩ := hBand hy hY ha (hStage.trans (min_le_left _ _))
      hR hRange' hv hTop' hEval
    refine ⟨err,hEval',err,?_,hErr.trans ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero (S.fock c.hbar).energy err err).mpr rfl
    have hFactor : l^(-3+1/2:ℝ) * R^2 ≤ 1 := calc
      _ ≤ l^(-3+1/2:ℝ) * (l^(41/100:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRange 2) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hl₀.le,← Real.rpow_add hl₀]
        exact Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
    calc
      _ = (l^(-3+1/2:ℝ) * R^2) * (R*H) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hR₀ hH) hFactor
  · intro m
    obtain ⟨k,_,hGraph⟩ := hGraph M hM m (ξ := 1/2) (by norm_num) (by norm_num)
    refine ⟨k,?_⟩
    filter_upwards [hGraph,eventually_ge_atTop (1:ℝ)] with l hGraph hl
    intro t ht y hy hY ha hStage v H hTop
    right
    refine ⟨rfl,rfl,?_⟩
    intro a hEval
    rw [fittedDisplacement_eq_soft S ht] at hEval ⊢
    have hTop' : x.F.energy.graphBound k v H := by rwa [hF]
    obtain ⟨err,hEval',hErr⟩ := hGraph hy hY ha (hStage.trans (min_le_right _ _)) hTop' hEval
    rw [hF] at hErr
    obtain ⟨g,_,hg⟩ := hTop
    exact ⟨err,hEval',graphBound_mono_carry (S.fock c.hbar).energy hErr
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) ((norm_nonneg g).trans hg))⟩

set_option maxHeartbeats 1000000 in
/-- Bounded signed flight on the broad incident band has the uniform
error `L^(-93/100) * R^(3/2) * H`. -/
theorem softBroadFlight (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ D : ℝ, ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(41/100 : ℝ) →
      ∀ {v : x.H.E} {H : ℝ}, ‖v‖ ≤ H → x.F.energy.graphBound k v (H*R^k) →
      ∀ T : ℝ, |T| ≤ D →
      ‖softMovingClock f S L T (L • toAmp c y) v - x.F.free T v‖ ≤
        L^(-93/100:ℝ) * R^(3/2:ℝ) * H := by
  obtain ⟨ε,hε,hFlight⟩ := movingPower_reached_flight R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε,hε,?_⟩
  intro M hM D
  obtain ⟨k,hk,hFlight⟩ := hFlight M hM (ξ := 1/10) (by norm_num)
  refine ⟨k,hk,?_⟩
  have hGrow := (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).eventually_ge_atTop (D/c.hbar)
  filter_upwards [hFlight,eventually_ge_atTop (1:ℝ),hGrow] with L hFlight hL hGrow
  intro y hy hY ha hStage R hR hRange v H hv hTop T hT
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  have hH := (norm_nonneg _).trans hv
  have hTime : |T|/c.hbar ≤ L^(1/4:ℝ) :=
    ((div_le_div_iff_of_pos_right c.quantum).mpr hT).trans hGrow
  have hRange' := hRange.trans
    (Real.rpow_le_rpow_of_exponent_le hL (show (41/100:ℝ) ≤ 9/10 by norm_num))
  have hRadius : R^(3/2:ℝ) ≤ L^(123/200:ℝ) := calc
    _ ≤ (L^(41/100:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow hR₀.le hRange (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hL₀.le]; congr 1; norm_num
  have hFactor : (|T|/c.hbar) * L^(-2+1/10:ℝ) * R^(3/2:ℝ) ≤ L^(-93/100:ℝ) := calc
    _ ≤ L^(1/4:ℝ) * L^(-2+1/10:ℝ) * L^(123/200:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hTime (by positivity)) hRadius
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hL₀,← Real.rpow_add hL₀]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hCube : R^3 = R^(3/2:ℝ) * R^(3/2:ℝ) := by
    rw [← Real.rpow_add hR₀,show (3/2:ℝ) + 3/2 = (3:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ (|T|/c.hbar) * L^(-2+1/10:ℝ) * R^3 * H :=
      hFlight hy hY ha hStage hR hRange' hv hTop T
    _ = ((|T|/c.hbar) * L^(-2+1/10:ℝ) * R^(3/2:ℝ)) * R^(3/2:ℝ) * H := by
      rw [hCube]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor (by positivity)) hH

end QG.Scalar.Dynamics.Radiation
