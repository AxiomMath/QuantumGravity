import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerStage
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingGuards
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Joint physical support for placements on power-small moving columns. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private movingFix_joint_tail from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingFix
open private PulseJointFix.square_support from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingGuards
open private movingPowerCentre_weight movingPowerCentre_lab
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre
open private pulse_square_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {W : Canonical.RadialDelay.Windows}

/-- The unitary is the identity on the joint square and energy cut.
The numerator is fixed before the dilation. -/
def PowerPlacementFix (x : Realized c) (W : Canonical.RadialDelay.Windows)
    (U : Unitary x.H x.H) : Prop :=
  ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ v, boundedEnergy x (c.mass*L^3) v →
    QG.Scalar.Integration.SquareCap x (Real.sqrt (r/(1+(W.stage (L^5):ℝ)))) v → U v = v

theorem PowerPlacementFix.symm {U : Unitary x.H x.H} (h : PowerPlacementFix x W U) :
    PowerPlacementFix x W U.symm := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,?_⟩
  filter_upwards [h] with L hL v hv hq
  exact U.symm_apply_eq.mpr (hL v hv hq).symm

theorem PowerPlacementFix.of_square {U : Unitary x.H x.H} {R : ℝ} (hR : 0 < R)
    (hU : ∀ v, QG.Scalar.Integration.SquareCap x R v → U v = v) : PowerPlacementFix x W U := by
  refine ⟨R^2,sq_pos_of_pos hR,Eventually.of_forall fun L v _ hv => hU v ?_⟩
  intro n
  filter_upwards [hv n] with k hk σ hσ
  refine (hk σ hσ).trans_le ?_
  rw [Real.sq_sqrt (by positivity)]
  exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))

private theorem powerPlacement_energy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (M : ℕ → ℝ) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ y}, MovingPowerCentre c L M δ y →
      ∀ {v : x.H.E}, boundedEnergy x (L^(91/100:ℝ)) v →
        ‖(S.fock c.hbar).energy.P (Ioi (c.mass*L^3))
          (S.scaling L (S.displacement (L • toAmp c y) v))‖ ≤ L^(-(j:ℝ))*‖v‖ := by
  let p := j+1
  obtain ⟨C,hC,hLab⟩ := movingPowerCentre_lab (x := x) S M p
  have hM : 0 < c.mass := reached_prefix_mass_pos
  let E := (S.fock c.hbar).energy
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop c.mass⁻¹,
    eventually_ge_atTop (C*2^p)] with L hL ht hK
  intro δ y hy v hv
  have hl := zero_lt_one.trans_le hL
  have hLL : L^(91/100:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (91/100:ℝ) ≤ 1 by norm_num)
  have hCap : E.P (Iic L) v = v := by
    simpa only [E,boundedEnergy,hF] using boundedEnergy_mono hLL hv
  obtain ⟨z,hz,hzN⟩ := reached_wait_capped_power E (S.energyScale c.quantum).nonnegative
    hl.le (Nat.cast_nonneg p) hCap
  rw [Real.rpow_natCast] at hzN
  have hvp : ‖v‖ ≤ 2^p * ‖v‖ := le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by norm_num))
  have hp : E.graphBound p v (2^p*‖v‖*L^p) := by
    refine ⟨z,hz,hzN.trans ?_⟩
    calc
      _ ≤ (2*L)^p * ‖v‖ := by gcongr; linarith
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨w,hw,hwN⟩ := hLab hL hy hvp hp
  have hCut : L^2 ≤ 1+c.mass*L^3 := by
    have hm : 1 ≤ c.mass*L := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hM).mp ht
    calc
      _ ≤ (c.mass*L)*L^2 := le_mul_of_one_le_left (sq_nonneg _) hm
      _ ≤ _ := by linarith
  refine (softFlight_high_tail E (Nat.cast_nonneg p) (by positivity : 0 ≤ c.mass*L^3) hw).trans ?_
  calc
    _ ≤ (L^2)^(-(p:ℝ)) * (C*L^p*(2^p*‖v‖)) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hCut (by simp))
        hwN (norm_nonneg _) (by positivity)
    _ = (C*2^p)*L^(-(p:ℝ))*‖v‖ := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hl.le, ← Real.rpow_natCast L p,
        show L^(((2:ℕ):ℝ) * -(p:ℝ)) * (C*L^(p:ℝ)*(2^p*‖v‖)) =
          (C*2^p)*(L^(((2:ℕ):ℝ) * -(p:ℝ))*L^(p:ℝ))*‖v‖ by ring, ← Real.rpow_add hl]
      push_cast
      ring_nf
    _ ≤ L*L^(-(p:ℝ))*‖v‖ := by gcongr
    _ = _ := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hl,show (1:ℝ)+-(p:ℝ) = -(j:ℝ) by dsimp [p]; push_cast; ring]

/-- At every prescribed order both discarded tails are paid on the
original column. The square test uses dimensionless frequencies. -/
theorem PowerPlacementFix.rapid (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} (h : PowerPlacementFix x W U) (M : ℕ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y}, MovingPowerCentre c L M δ y →
      ∀ {v : x.H.E}, boundedEnergy x (L^(91/100:ℝ)) v →
        let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
        ‖U (D v)-D v‖ ≤ L^(-(j:ℝ))*‖v‖ := by
  obtain ⟨r,hr,hFix⟩ := h
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have hbar := c.quantum
  let t := c.mass^2*r/c.hbar^2
  have ht : 0 < t := by dsimp [t]; positivity
  let A (i : ℕ) (_ : ℝ) := 2^i * M i
  filter_upwards [eventually_ge_atTop (4:ℝ),hFix,powerPlacement_energy S hF M (j+1),
    softGuard_stage_lower W ht,MovingPowerCentre.stage (W := W) (M := M) (c := c) hδ
      (show 0 < t*c.hbar/2 by positivity),
    softSquare_rapidTail_variable (c := c) S A (fun _ => radialSubpower_const _) (j+1)]
      with L hL hFix hEnergy hFloor hStage hTail
  intro y hy v hv D
  let s := 1+(W.stage (L^5):ℝ)
  let q := c.mass^2*(r/s)
  have hs : 0 < s := by dsimp only [s]; positivity
  have he : q/c.hbar^2 = t/s := by unfold q t; ring
  have hCenter : responseCoherentSquareCenter (toAmp c y) ≤ (t/s)/2 := by
    refine (softLabel_squareCenter c (hy.smooth 1)).trans ?_
    rw [div_le_iff₀ hbar,div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    change xNorm 1 y ^ 2 * (s * 2) ≤ t * c.hbar
    have hSmall : xNorm 1 y ^ 2 * s ≤ t*c.hbar/2 := hStage hy
    linarith
  have hSquare : ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici q) (D v)‖ ≤
      L^(-((j+1:ℕ):ℝ))*‖v‖ := by
    rw [pulse_square_cut,he]
    exact hTail hFloor hy.amplitude hCenter (movingPowerCentre_weight hy)
      (by simpa only [boundedEnergy,hF] using hv)
  have hJoint (u : x.H.E) (hu : (S.fock c.hbar).energy.P (Iic (c.mass*L^3)) u = u)
      (hq : ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio q) u = u) :
      U u = u := by
    apply hFix u (by simpa only [boundedEnergy,hF] using hu)
    intro n
    filter_upwards [PulseJointFix.square_support hq n] with k hk σ hσ
    have hn : S.wave n u k ≠ 0 := fun hz => hσ (by rw [hF]; exact congrFun hz σ)
    change _ < Real.sqrt (r/s)^2
    rw [Real.sq_sqrt (by positivity)]
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hm)).mp (hk hn)
  have hl : 0 < L := by linarith
  refine (movingFix_joint_tail S c U _ _ (D v) hJoint).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hEnergy hy hv) hSquare) (by norm_num)).trans ?_)
  calc
    _ = 4*(L^(-((j+1:ℕ):ℝ))*‖v‖) := by ring
    _ ≤ L*(L^(-((j+1:ℕ):ℝ))*‖v‖) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      rw [← mul_assoc,Nat.cast_add,Nat.cast_one]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hl,show (1:ℝ) + -((j:ℝ)+1) = -(j:ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
