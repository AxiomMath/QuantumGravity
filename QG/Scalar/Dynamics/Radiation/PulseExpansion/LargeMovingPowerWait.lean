import QG.Scalar.Dynamics.Radiation.SoftModes.PowerComparison
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerStage
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFlight

/-! Graph and norm comparison for a signed wait at a power-small centre. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private movingPower_reached_flight from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFlight

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData} {L : ℕ → ℝ}

set_option maxHeartbeats 1400000 in
/-- The signed radial wait uses the free reference with zero phase and
preserves every fixed comoving energy graph with subpower loss. -/
theorem powerWait_transfer (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hL : Tendsto L atTop atTop) (T : ℝ) {M : ℕ → ℝ} (hM : ∀ i, 1 ≤ M i)
    {δ : ℝ} (hδ : 0 < δ) {a g : ℕ → Amp}
    (hPos : ∀ᶠ n in atTop, ∃ y, MovingPowerCentre c (L n) M δ y ∧ a n = L n • toAmp c y)
    (hg : ∀ᶠ n in atTop, g n = freeFlight T (a n)) (b : ℕ → ℝ) :
    PowerTransfer x S L b a g (fun n => pulseRadialWait f (L n*T))
      (fun _ => translations x.F.charge c.hbar (-T,0)) := by
  have hM₀ (i : ℕ) : 0 ≤ M i := zero_le_one.trans (hM i)
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  let U (n : ℕ) := ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n*T))).trans
    (pulseLabFrame x S (L n) (g n)).symm
  have hClock {n : ℕ} {y : Amp} (ha : a n = L n • toAmp c y) (hg' : g n = freeFlight T (a n))
      (v : x.H.E) : U n v = softMovingClock f S (L n) T (L n • toAmp c y) v := by
    simp only [U, LinearIsometryEquiv.trans_apply, pulseLabFrame, LinearIsometryEquiv.symm_trans,
      hScale, hg', ha, pulseRadialWait_apply, softMovingClock]
  change PowerComparison x L b U _
  constructor
  · obtain ⟨ε,hε,hWait⟩ := softReached_moving_clock R₀ S hF
      (hLower (1/2) (by norm_num) (by norm_num)) hUpper hd₀ hRadial hRadialInv hOrders
    intro m _ ξ hξ
    obtain ⟨k,hk,hRun⟩ := hWait m hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hL.eventually (hRun M hM₀ |T|), hPos, hg,
      hL.eventually (MovingPowerCentre.stage (c := c) (W := R₀.d.windows) (M := M) hδ hε)]
      with n hRun hn hgn hStage
    intro R hR hR' v D hv hTop
    obtain ⟨y,hy,ha⟩ := hn
    rw [hClock ha hgn v]
    exact hRun hy.smooth hy.bound hy.amplitude (hStage hy) hR hR' hv hTop le_rfl
  · obtain ⟨ε,hε,hFlight⟩ :=
      movingPower_reached_flight R₀ S hF hControl hLower hUpper (by simpa only [Nat.cast_one] using (hOrders 1).1)
    obtain ⟨k,hk,hFlight⟩ := hFlight M hM₀ (ξ := 1/4) (by norm_num)
    refine ⟨fun _ => 0, fun ξ hξ => ⟨k,hk,?_⟩⟩
    filter_upwards [hL.eventually hFlight, hPos, hg, hL.eventually_ge_atTop 1,
      hL.eventually (MovingPowerCentre.stage (c := c) (W := R₀.d.windows) (M := M) hδ hε),
      hL.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop
        (|T|/c.hbar))] with n hFlight hn hgn hL₁ hStage hT
    intro R hR hR' v D hv hTop
    obtain ⟨y,hy,ha⟩ := hn
    have hLp := zero_lt_one.trans_le hL₁
    have hD := (norm_nonneg _).trans hv
    have hRTop : R ≤ (L n)^(9/10:ℝ) :=
      hR'.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
    have hCube : R^3 ≤ (L n)^(1/4:ℝ) := calc
      _ ≤ ((L n)^(1/100:ℝ))^3 := pow_le_pow_left₀ (zero_le_one.trans hR) hR' 3
      _ = (L n)^(3/100:ℝ) := by rw [← Real.rpow_mul_natCast hLp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    have hCost : (|T|/c.hbar) * (L n)^(-2+(1/4:ℝ)) * R^3 ≤ (L n)⁻¹ := calc
      _ ≤ (L n)^(1/2:ℝ) * (L n)^(-2+(1/4:ℝ)) * (L n)^(1/4:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hT (by positivity)) hCube (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp,
          show (1/2:ℝ)+(-2+1/4)+1/4 = -1 by norm_num, Real.rpow_neg_one]
    have hSlack : (L n)⁻¹ ≤ (L n)^ξ*(|b n| * R+(L n)⁻¹) :=
      (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (zero_le_one.trans hR))).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hL₁ hξ.le))
    simp only [cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    rw [hClock ha hgn v, translations_time x.F T v]
    exact (hFlight hy.smooth hy.bound hy.amplitude (hStage hy) hR hRTop hv hTop T).trans
      (mul_le_mul_of_nonneg_right (hCost.trans hSlack) hD)

end QG.Scalar.Dynamics.Radiation
