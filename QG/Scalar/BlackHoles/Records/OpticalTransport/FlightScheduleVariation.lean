import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightEnvelopeScaling
import QG.Scalar.BlackHoles.Records.OpticalTransport.RouteMeanRegularity
import QG.Scalar.BlackHoles.Records.Histories.ThermalRound

/-! The occupied-flight variation bound on the literal relay calendar. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private relaySlotWidth relaySlotWidth_pos relayReadFloor from QG.Scalar.BlackHoles.Records.OpticalTransport.RelayChronology
open private relayTick_inside from QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedRelay
open private aperture_flow_upper from QG.Scalar.BlackHoles.Records.Histories.Timing

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t}

/-- The normalized unit-interval envelope has one fixed switching cost. -/
def flightSwitchCost : ℝ :=
  Real.pi * ∫ q, ‖deriv (contactEnvelope (by norm_num : (0 : ℝ) < 1)) q‖

theorem flightSwitchCost_nonneg : 0 ≤ flightSwitchCost :=
  mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => norm_nonneg _)

/-- One constant relay exchange pays only its own envelope variation. -/
theorem relayPulse_deriv_integral_bound (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    {a b : ℝ} (hab : a < b) :
    Integrable (fun q => ‖deriv (relayPulse Z u j hab).op q‖) ∧
      (∫ q, ‖deriv (relayPulse Z u j hab).op q‖) ≤ flightSwitchCost / (b - a) := by
  let S := relayGate Z u j
  let B := logValue (positiveUnitaryLog S)
  have hd (q : ℝ) : deriv (relayPulse Z u j hab).op q = deriv (contactEnvelope hab) q • B := by
    have h := (((contactEnvelope_smoothDensity hab).1 1).differentiable (by decide) q).hasDerivAt
    exact (h.smul_const B).deriv
  have hi := contactEnvelope_deriv_integral_scale hab
  have hB := swapLog_norm S (relayGate_involutive Z u j)
  simp_rw [hd, norm_smul]
  refine ⟨hi.1.mul_const _, ?_⟩
  rw [integral_mul_const, hi.2, flightSwitchCost]
  calc
    _ ≤ ((∫ q, ‖deriv (contactEnvelope (by norm_num : (0 : ℝ) < 1)) q‖) / (b - a)) * Real.pi :=
      mul_le_mul_of_nonneg_left hB (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (sub_nonneg.mpr hab.le))
    _ = _ := by ring

/-- Every tick in the equal relay subdivision precedes launch. The sum
uses the full catalogued number of ticks and their common actual length. -/
theorem scheduledRelayChain_variation (Z : PortBank T) (hR : 0 < R) (u : t.Port) :
    let chain := relayChain Z (relayLaunchFirst t) (fun v => (relayLaunch_margin t hR v).1) u
    (∀ j, Integrable (fun q => ‖deriv (chain j).op q‖)) ∧
    (∑ j, ∫ q, ‖deriv (chain j).op q‖) ≤
      flightSwitchCost * (relays d R : ℝ)^2 / (relayLaunchFirst t u - t.date u) := by
  dsimp only
  let cutoff := relayLaunchFirst t
  let hm := fun v => (relayLaunch_margin t hR v).1
  have h (j : Fin (relays d R)) := relayPulse_deriv_integral_bound Z u j (relayTick_inside u (hm u) j)
  refine ⟨fun j => (h j).1, ?_⟩
  calc
    _ ≤ ∑ _ : Fin (relays d R), flightSwitchCost / ((cutoff u - t.date u) / (relays d R : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      have hd : relayTick t u (cutoff u) (j.val + 1) - relayTick t u (cutoff u) j.val =
          (cutoff u - t.date u) / (relays d R : ℝ) := by
        unfold relayTick
        push_cast
        ring
      rw [← hd]
      exact (h j).2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_div_eq_mul_div]
      ring

private theorem relay_portTime_sub (t : Schedule F d R s₀) (u v : t.Port) :
    portTime t v - portTime t u = ((v.val : ℝ) - u.val) * relaySlotWidth t := by
  unfold portTime Schedule.date relaySlotWidth
  ring

/-- The small derivative of the actual retiming map turns consecutive
launch dates into receive dates separated by at least half a tick. -/
theorem relay_receive_spacing (L : Route t)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1)
    (hR : 0 < R) {u v : t.Port} (huv : u < v) :
    relaySlotWidth t / 2 ≤ L.recv v - L.recv u := by
  let f := fun s => L.slit.G (L.m s) (4 * Lw d R)
  have hd (q : ℝ) : DifferentiableAt ℝ f q :=
    (((L.slit.flow _).2 _).comp q (routeMean_hasDerivAt L hR q)).differentiableAt
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun q _ => hd q) (fun q _ => hslow q) (mem_univ (L.recv u)) (mem_univ (L.recv v))
  have hrec : 0 ≤ L.recv v - L.recv u := sub_nonneg.mpr (L.delivered.1 huv).le
  have hdiff : ((u.val : ℝ) + 1) ≤ v.val := by exact_mod_cast Nat.succ_le_of_lt huv
  have hslots := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ v.val - u.val by linarith)
    (relaySlotWidth_pos t hR).le
  rw [one_mul] at hslots
  have hsub : relaySlotWidth t ≤ portTime t v - portTime t u := by rwa [relay_portTime_sub]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrec, one_mul] at hh
  have hdist := neg_le_of_abs_le hh
  change -(L.recv v - L.recv u) ≤
    L.slit.G (L.m (L.recv v)) (4 * Lw d R) - L.slit.G (L.m (L.recv u)) (4 * Lw d R) at hdist
  linarith only [hsub, hdist, L.delivered.2 v, L.delivered.2 u]

/-- Each installed launch and receive window has this much time for its
smooth pulse. The near endpoint for receipt is its actual prior receipt
or its own launch, whichever comes later. -/
theorem relay_aperture_window_width (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1) (u : t.Port) :
    let width := min (Lw d R) (relaySlotWidth t / 4)
    width ≤ portTime t u - relayLaunchFirst t u ∧ width ≤ L.recv u - relayReadFirst L u := by
  let w := min (Lw d R) (relaySlotWidth t / 4)
  have hw := min_le_left (Lw d R) (relaySlotWidth t / 4)
  have hs := min_le_right (Lw d R) (relaySlotWidth t / 4)
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hmin : 4 * Lw d R ≤ L.slit.G (L.m (L.recv u)) (4 * Lw d R) := by
    simpa only [(L.slit.flow _).1] using
      aperture_flow_monotone_nonneg L.slit hR (self_mem_Ici (a := (0 : ℝ)))
        (mem_Ici.mpr (hm (L.recv u))) (hm (L.recv u))
  have hlaunch : 2 * w ≤ L.recv u - portTime t u := by
    linarith only [hw, hL, hmin, L.delivered.2 u]
  constructor
  · unfold relayLaunchFirst
    rw [sub_sub_cancel]
    exact le_min (by linarith only [hw, hL]) (by linarith [relaySlotWidth_pos t hR])
  · change w ≤ L.recv u - max ((relayReadFloor L u + L.recv u) / 2)
      (L.recv u - relaySlotWidth t / 4)
    have hf : 2 * w ≤ L.recv u - relayReadFloor L u := by
      unfold relayReadFloor
      split
      · rename_i h
        let prev : t.Port := ⟨u.val - 1, by omega⟩
        change 2 * w ≤ L.recv u - max (portTime t u) (L.recv prev)
        apply le_sub_comm.mp
        apply max_le
        · linarith only [hlaunch]
        · have hp := relay_receive_spacing L hslow hR (show prev < u from Nat.sub_lt h zero_lt_one)
          linarith only [hs, hp]
      · exact hlaunch
    apply le_sub_comm.mp
    exact max_le (by linarith only [hf]) (by linarith only [hs])

/-- The actual route supplies the derivative used in the receive spacing;
the numerical smallness condition is uniform over the full calendar. -/
theorem relay_retiming_deriv_bound (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (q : ℝ) :
    ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤
      (2 * Real.log 6) * ‖deriv L.m q‖ := by
  let g := L.slit.G (L.m q) (4 * Lw d R) / Lw d R
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hmin : 4 * Lw d R ≤ L.slit.G (L.m q) (4 * Lw d R) := by
    simpa only [(L.slit.flow _).1] using
      aperture_flow_monotone_nonneg L.slit hR (self_mem_Ici (a := (0 : ℝ)))
        (mem_Ici.mpr (hm q)) (hm q)
  have h₁ : 1 ≤ g := (le_div_iff₀ hL).mpr (by linarith only [hL, hmin])
  have h₂ : g ≤ 6 :=
    (div_le_iff₀ hL).mpr (by linarith only [hL, aperture_flow_upper L.slit hR (hm q)])
  have hlog := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  have hc := L.slit.plateau.2.1 g
  have hnon : 0 ≤ 2 * L.slit.cut g * Real.log g := by
    exact mul_nonneg (mul_nonneg (by norm_num) hc.1) (Real.log_nonneg h₁)
  have hcoef : 2 * L.slit.cut g * Real.log g ≤ 2 * Real.log 6 := by
    calc
      _ ≤ 2 * 1 * Real.log g := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc.2 (by norm_num)) (Real.log_nonneg h₁)
      _ ≤ _ := by linarith
  have hd : HasDerivAt (fun s => L.slit.G (L.m s) (4 * Lw d R))
      ((2 * L.slit.cut g * Real.log g) * deriv L.m q) q :=
    ((L.slit.flow (4 * Lw d R)).2 (L.m q)).comp q
      (routeMean_hasDerivAt L hR q).differentiableAt.hasDerivAt
  rw [hd.deriv, norm_mul, Real.norm_of_nonneg hnon]
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

end QG.Scalar.Records
