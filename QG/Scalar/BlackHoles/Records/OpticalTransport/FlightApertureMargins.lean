import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightScheduleVariation
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowSpectrum

/-! Spatial margins throughout the installed launch and read pulses. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

open private relaySlotWidth from QG.Scalar.BlackHoles.Records.OpticalTransport.RelayChronology
open private aperture_flow_upper from QG.Scalar.BlackHoles.Records.Histories.Timing

/-- At fixed mesh the complete tick is eventually small compared with
the sharp opening, uniformly over the initial level and all schedules. -/
theorem eventually_flight_tick_le (d : Mesh) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀),
      relaySlotWidth t ≤ Lw d R / 20 := by
  have hz := d.positive.2.2.1.1
  have hlim := (tendsto_rpow_neg_atTop hz).const_mul (τ₀ d)
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (by norm_num : 0 < (1 : ℝ) / 20))] with R hR hsmall
  refine ⟨hR, ?_⟩
  intro F s₀ t
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hs : (1 : ℝ) ≤ t.slots := by exact_mod_cast t.nonempty
  have he : τ₀ d * R / Lw d R = τ₀ d * R ^ (-d.ζ) := by
    rw [Lw, mul_div_assoc]
    congr 1
    calc
      R / R ^ (1 + d.ζ) = R ^ (1 : ℝ) / R ^ (1 + d.ζ) := by rw [Real.rpow_one]
      _ = R ^ (-d.ζ) := by rw [← Real.rpow_sub hR]; ring_nf
  have hscale : τ₀ d * R ≤ Lw d R / 20 := by
    have hsmall' : τ₀ d * R / Lw d R ≤ 1 / 20 := he ▸ hsmall.le
    linarith only [(div_le_iff₀ hL).mp hsmall']
  exact (div_le_self (mul_nonneg (thermalTau_pos d).le hR.le) hs).trans hscale

private theorem retimed_center_dist (L : Route t) (hR : 0 < R)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1)
    (u : t.Port) (q : ℝ) (hq : q ≤ L.recv u) :
    |L.slit.G (L.m q) (4 * Lw d R) - (Lw d R + (q - portTime t u))| ≤
      2 * (L.recv u - q) := by
  let g := fun s => L.slit.G (L.m s) (4 * Lw d R)
  have hd (q : ℝ) : DifferentiableAt ℝ g q :=
    (((L.slit.flow _).2 _).comp q (routeMean_hasDerivAt L hR q)).differentiableAt
  have hg := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hd s) (fun s _ => hslow s) (mem_univ (L.recv u)) (mem_univ q)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonpos (sub_nonpos.mpr hq)] at hg
  have hc : g (L.recv u) = Lw d R + (L.recv u - portTime t u) := by
    dsimp [g]
    linarith only [L.delivered.2 u]
  rw [show g q - (Lw d R + (q - portTime t u)) =
    (g q - g (L.recv u)) + (L.recv u - q) by rw [hc]; ring]
  exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hq)]; linarith only [hg])

private theorem opening_compl_dist (hR : 0 < R) {y z : ℝ}
    (hz : z ∉ openingDistanceWindow d R y) : Lw d R / 10 ≤ |z - y * Lw d R| := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  by_contra! h
  apply hz
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  change (y - 0.1) * Lw d R < z ∧ z ≤ (y + 0.1) * Lw d R
  constructor <;> linarith

/-- A point outside either sharp opening maps at least `L/40` from
the outgoing packet center throughout that aperture's actual pulse. -/
theorem flight_opening_flow_margin (L : Route t) (hR : 0 < R)
    (htick : relaySlotWidth t ≤ Lw d R / 20)
    (hslow : ∀ q, ‖deriv (fun s => L.slit.G (L.m s) (4 * Lw d R)) q‖ ≤ 1)
    (hflow : ∀ q z w, dist z w ≤ 2 * dist (L.slit.G (L.m q) z) (L.slit.G (L.m q) w))
    (u : t.Port) (q z : ℝ) :
    let center := Lw d R + (q - portTime t u)
    (q ∈ Icc (relayLaunchFirst t u) (portTime t u) → z ∉ openingDistanceWindow d R 1 →
      Lw d R / 40 ≤ |L.slit.G (L.m q) z - center|) ∧
    (q ∈ Icc (relayReadFirst L u) (L.recv u) → z ∉ openingDistanceWindow d R 4 →
      Lw d R / 40 ≤ |L.slit.G (L.m q) z - center|) := by
  let center := Lw d R + (q - portTime t u)
  have margin (y : ℝ) (hz : z ∉ openingDistanceWindow d R y)
      (hc : |L.slit.G (L.m q) (y * Lw d R) - center| ≤ Lw d R / 40) :
      Lw d R / 40 ≤ |L.slit.G (L.m q) z - center| := by
    have hp := opening_compl_dist hR hz
    have hdist := hflow q z (y * Lw d R)
    simp only [Real.dist_eq] at hdist
    have htri := abs_sub_le (L.slit.G (L.m q) z) center (L.slit.G (L.m q) (y * Lw d R))
    rw [abs_sub_comm center] at htri
    linarith only [hp, hdist, htri, hc]
  dsimp only
  constructor
  · intro hq hz
    refine margin 1 hz ?_
    rw [one_mul, aperture_flow_fixed_launch L.slit hR]
    have hwidth : portTime t u - q ≤ relaySlotWidth t / 2 := by
      have hfirst := hq.1
      unfold relayLaunchFirst at hfirst
      linarith only [hfirst, min_le_right (2 * Lw d R) (relaySlotWidth t / 2)]
    rw [show Lw d R - center = portTime t u - q by dsimp only [center]; ring,
      abs_of_nonneg (sub_nonneg.mpr hq.2)]
    linarith only [hwidth, htick]
  · intro hq hz
    refine margin 4 hz ((retimed_center_dist L hR hslow u q hq.2).trans ?_)
    linarith only [hq.1, relayRead_width_upper L u, htick]

/-- The belt's margin holds over the entire flight. Outside the belt,
the exact characteristic fixes the tested spatial point. -/
theorem flight_belt_flow_margin (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (htick : relaySlotWidth t ≤ Lw d R / 20) (u : t.Port) {q z : ℝ}
    (hq : q ∈ Icc (relayLaunchFirst t u) (L.recv u)) (hz₀ : z ∉ apertureSpatialWindow d R) :
    Lw d R / 3 ≤ |L.slit.G (L.m q) z - (Lw d R + (q - portTime t u))| := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hz : z ≤ Lw d R / 2 ∨ 6 * Lw d R < z := by
    by_contra! h
    exact hz₀ ⟨h.1, h.2⟩
  have hout : z ∉ Icc (0.6 * Lw d R) (5.4 * Lw d R) := by
    intro hz'
    obtain ⟨hl, hu⟩ := hz'
    rcases hz with hz | hz <;> linarith
  rw [aperture_flow_fixed_off_belt L.slit hR _ _ hout]
  have hl : portTime t u - relaySlotWidth t / 2 ≤ q := by
    have hfirst := hq.1
    unfold relayLaunchFirst at hfirst
    linarith only [hfirst, min_le_right (2 * Lw d R) (relaySlotWidth t / 2)]
  have hu := aperture_flow_upper L.slit hR (hm (L.recv u))
  rcases hz with hz | hz
  · rw [abs_of_nonpos (by linarith only [hl, hL, htick, hz])]
    linarith only [hl, hL, htick, hz]
  · rw [abs_of_nonneg (by linarith only [hu, hq.2, L.delivered.2 u, hL, hz])]
    linarith only [hu, hq.2, L.delivered.2 u, hL, hz]

end QG.Scalar.Records
