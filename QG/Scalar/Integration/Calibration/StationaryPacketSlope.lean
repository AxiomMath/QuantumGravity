import QG.Scalar.Integration.Calibration.CalibrationPacketSlope
import QG.Scalar.Geometry.MassVariation.MassCalibration

/-! The physical packet slope uses local agreement with a stationary branch. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private smooth_packet from QG.Scalar.Geometry.MassVariation.MassCalibration

private theorem packet_translate (y v : Amp) (s t : ℝ) :
    packet y v (s + t) = packet (packet y v s) v t := by
  simp only [packet, add_smul, add_assoc]

/-- The analytic reduced energy furnishes one quadratic remainder
constant for all rays with a uniform order-six entrance and direction
budget, even if the directions vary discontinuously with the date. -/
theorem stationaryPacketSlope_uniform_of_localLift (B : StationaryEnergy units) :
    ∃ δ > (0 : ℝ), ∀ {Y : Type*} {K : Set Y} {y z₀ : Y → Amp}
      {z : Y → Aux} (M : ∀ a, Branch (y a) (z a)) {L ρ : ℝ}, 0 < ρ →
      (∀ a ∈ K, SmoothEnergy (y a) ∧ xNorm 6 (y a) ≤ δ ∧
        Amplitude (z₀ a) ∧ SmoothEnergy (toEnergy units (z₀ a)) ∧
        xNorm 6 (toEnergy units (z₀ a)) ≤ L ∧
        ∀ t ∈ Ioo (-ρ) ρ, (M a).lift (packet (y a) (z₀ a) t) = B.lift (packet (y a) (z₀ a) t)) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K,
        |R ^ 2 * ((M a).energy (packet (y a) (z₀ a) ((R⁻¹)^2)) - (M a).energy (y a)) -
          deriv ((M a).energy ∘ packet (y a) (z₀ a)) 0| ≤ ε := by
  obtain ⟨r, hr, hrB, C, hC, hH⟩ := B.calibration_hessian_uniform
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro Y K y v z M L ρ hρ hData ε hε
  by_cases hEmpty : ¬ K.Nonempty
  · exact .of_forall fun _ a ha => (hEmpty ⟨a, ha⟩).elim
  have hL : 0 ≤ L := by
    obtain ⟨a, ha⟩ := not_not.mp hEmpty
    exact (xNorm_nonneg _ _).trans (hData a ha).2.2.2.2.1
  let η := min (ρ / 2) (r / (2 * max 1 L))
  have hη : 0 < η := lt_min (half_pos hρ) (by positivity)
  let f : Y → ℝ → ℝ := fun a => (M a).energy ∘ packet (y a) (v a)
  have hLocal (a : Y) (ha : a ∈ K) (t : ℝ) (ht : t ∈ Icc 0 η) :
      ContDiffAt ℝ 2 (f a) t ∧ |iteratedDeriv 2 (f a) t| ≤ C * L ^ 2 := by
    obtain ⟨hy, hsize, hv, hvSmooth, hvBound, hLift⟩ := hData a ha
    let b := packet (y a) (v a) t
    have hb : SmoothEnergy b := smooth_packet hy hvSmooth t
    have hRoom : t * L ≤ r / 2 := by
      calc
        t * L ≤ (r / (2 * max 1 L)) * max 1 L :=
          mul_le_mul (ht.2.trans (min_le_right _ _)) (le_max_right _ _) hL (by positivity)
        _ = r / 2 := by
          have hmax : 0 < max (1 : ℝ) L := zero_lt_one.trans_le (le_max_left _ _)
          field_simp [hmax.ne']
    have hbSize : xNorm 6 b ≤ r := by
      change xNorm 6 (y a + t • toEnergy units (v a)) ≤ r
      refine (xNorm_add_le (hy 6) (x_smul t (hvSmooth 6))).trans ?_
      rw [xNorm_smul _ (hvSmooth 6), abs_of_nonneg ht.1]
      linarith [mul_le_mul_of_nonneg_left hvBound ht.1]
    let Mₜ := B.calibrationBranch hb hbSize hrB
    have htρ : t ∈ Ioo (-ρ) ρ :=
      ⟨(neg_neg_of_pos hρ).trans_le ht.1, (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hρ)⟩
    have htρ' : t + 0 ∈ Ioo (-ρ) ρ := by simpa only [add_zero] using htρ
    have hTranslate : (fun u => f a (t + u)) =ᶠ[𝓝 0] Mₜ.energy ∘ packet b (v a) := by
      have hNear : ∀ᶠ u : ℝ in 𝓝 0, t + u ∈ Ioo (-ρ) ρ :=
        (continuous_const.add continuous_id).continuousAt.tendsto (isOpen_Ioo.mem_nhds htρ')
      filter_upwards [hNear] with u hu
      have hL := hLift (t + u) hu
      simp only [f, Function.comp_apply, ← packet_translate, Branch.energy, Mₜ,
        StationaryEnergy.calibrationBranch, b, hL]
    have hShift : ContDiffAt ℝ 2 (fun u => f a (t + u)) 0 :=
      (Mₜ.smooth (v a) hv hvSmooth).congr_of_eventuallyEq hTranslate
    constructor
    · have hSub : ContDiffAt ℝ 2 (fun u : ℝ => u - t) t := contDiffAt_id.sub contDiffAt_const
      have hShift' : ContDiffAt ℝ 2 (fun u => f a (t + u)) (t - t) := by
        rw [sub_self]
        exact hShift
      convert hShift'.comp (f := fun u : ℝ => u - t) t hSub using 1
      funext u
      change f a u = f a (t + (u - t))
      congr 1
      ring
    · have hDeriv := congrFun (iteratedDeriv_comp_const_add 2 (f a) t) 0
      rw [hTranslate.iteratedDeriv_eq 2, add_zero, ← Branch.hessian] at hDeriv
      rw [← hDeriv]
      exact (hH hb hbSize hvSmooth).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (xNorm_nonneg _ _) hvBound 2) hC.le)
  have hDer (a : Y) (ha : a ∈ K) (t : ℝ) (ht : t ∈ Icc 0 η) :
      HasDerivAt (f a) (deriv (f a) t) t :=
    ((hLocal a ha t ht).1.differentiableAt (by decide)).hasDerivAt
  have hLip (a : Y) (ha : a ∈ K) (t : ℝ) (ht : t ∈ Icc 0 η) :
      |deriv (f a) t - deriv (f a) 0| ≤ (C * L ^ 2) * t := by
    have hg (u : ℝ) (hu : u ∈ Icc 0 η) :
        HasDerivAt (deriv (f a)) (iteratedDeriv 2 (f a) u) u := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hLocal a ha u hu).1.derivWithin (m := 1) (by decide)).differentiableAt
        (by decide)).hasDerivAt
    simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu => (hg u hu).hasDerivWithinAt)
        (fun u hu => by simpa only [Real.norm_eq_abs] using (hLocal a ha u (Ico_subset_Icc_self hu)).2)
        t ht
  simpa only [f, Function.comp_apply, packet, zero_smul, add_zero] using
    packetSlope_eventually hη (mul_nonneg hC.le (sq_nonneg L)) hDer hLip ε hε

theorem stationaryPacketSlope_uniform (B : StationaryEnergy units) :
    ∃ δ > (0 : ℝ), ∀ {Y : Type*} {K : Set Y} {y z₀ : Y → Amp}
      {z : Y → Aux} (M : ∀ a, Branch (y a) (z a)) {L : ℝ},
      (∀ a ∈ K, SmoothEnergy (y a) ∧ xNorm 6 (y a) ≤ δ ∧
        Amplitude (z₀ a) ∧ SmoothEnergy (toEnergy units (z₀ a)) ∧
        xNorm 6 (toEnergy units (z₀ a)) ≤ L ∧ (M a).lift = B.lift) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K,
        |R ^ 2 * ((M a).energy (packet (y a) (z₀ a) ((R⁻¹)^2)) - (M a).energy (y a)) -
          deriv ((M a).energy ∘ packet (y a) (z₀ a)) 0| ≤ ε := by
  obtain ⟨δ, hδ, hSlope⟩ := stationaryPacketSlope_uniform_of_localLift B
  refine ⟨δ, hδ, ?_⟩
  intro Y K y v z M L hData
  apply hSlope M (ρ := 1) zero_lt_one
  intro a ha
  obtain ⟨hy, hSize, hv, hSmooth, hV, hLift⟩ := hData a ha
  exact ⟨hy, hSize, hv, hSmooth, hV, fun t _ => congrFun hLift (packet (y a) (v a) t)⟩

end QG.Scalar.Integration
