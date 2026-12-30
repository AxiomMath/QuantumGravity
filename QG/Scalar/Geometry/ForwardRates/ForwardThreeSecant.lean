import QG.Scalar.Geometry.ForwardRates.ForwardThreeEnergyComparison

/-! Signed order-three stability and the vanishing normalized Taylor error. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1400000

/-- Two adjacent interpolations between the order-three Lipschitz
estimate and the order-six buffer give a force that is little-o of
the entrance increment. -/
theorem radial_forward_order_four_squared_le {u : Amp} {M ρ z : ℝ}
    (hu : SmoothEnergy u) (hM : 0 ≤ M)
    (hThree : xNorm 3 u ≤ M * |z|) (hSix : xNorm 6 u ≤ ρ) :
    xNorm 4 u ^ 2 ≤ M * Real.sqrt (ρ * Real.sqrt (M * |z| * ρ)) * |z| := by
  have hFive : xNorm 5 u ≤ ρ := (lower_X (by decide : 5 ≤ 6) (hu 6)).2.trans hSix
  have hFour : xNorm 4 u ≤ Real.sqrt (M * |z| * ρ) :=
    Real.le_sqrt_of_sq_le ((radial_forward_xNorm_adjacent 3 hu).trans
      (mul_le_mul hThree hFive (xNorm_nonneg _ _) (by positivity)))
  have hFive' : xNorm 5 u ≤ Real.sqrt (ρ * Real.sqrt (M * |z| * ρ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_comm ρ]
    exact (radial_forward_xNorm_adjacent 4 hu).trans
      (mul_le_mul hFour hSix (xNorm_nonneg _ _) (Real.sqrt_nonneg _))
  calc
    _ ≤ xNorm 3 u * xNorm 5 u := radial_forward_xNorm_adjacent 3 hu
    _ ≤ (M * |z|) * Real.sqrt (ρ * Real.sqrt (M * |z| * ρ)) :=
      mul_le_mul hThree hFive' (xNorm_nonneg _ _) (by positivity)
    _ = _ := by ring

/-- The actual forward derivative follows from the two signed order-three
energies for the original difference and for its error from the same
linear path. Both use the order-four Taylor force, with constants fixed
before the entrance increment tends to zero. -/
theorem radial_forward_phase_derivative_of_order_three_energies
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp}
    (hb : SmoothEnergy (toEnergy units b)) {w : ℝ → Amp}
    (hInitial : w 0 =ᵐ[volume] toEnergy units b)
    (hEndpoint : SmoothEnergy (w (d-a))) {K : ℝ} (hK : 0 ≤ K)
    (hEnergy : let T := |d-a|
      ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∃ E Eerr,
        let u := radialForwardDifference A a b z
        RadialForwardEnergyOn 3 T K u E (fun s => xNorm 4 (u s) ^ 4) ∧
        RadialForwardEnergyOn 3 T K (fun s => u s - z • w s) Eerr
          (fun s => xNorm 4 (u s) ^ 4)) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 (w (d-a))) 0 := by
  let T := |d-a|
  have hT : 0 ≤ T := abs_nonneg _
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  obtain ⟨ρ, hρ, _, _, _, _, _, hBuffer⟩ :=
    radial_forward_buffered_difference A a T hT hb
  let M := Real.sqrt (K * (K * xNorm 3 (toEnergy units b) ^ 2) *
    Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T))
  let C := Real.sqrt (K * K * Real.exp ((1+K) * T))
  let B (z : ℝ) := M * Real.sqrt (ρ * Real.sqrt (M * |z| * ρ))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hB (z : ℝ) : 0 ≤ B z := by dsimp only [B]; positivity
  have hSmall : Tendsto (fun z => C * B z) (𝓝[≠] 0) (𝓝 0) := by
    have hCont : Continuous (fun z => C * B z) := by
      unfold B
      exact continuous_const.mul (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.mul
          (Real.continuous_sqrt.comp ((continuous_const.mul continuous_abs).mul continuous_const)))))
    have h := hCont.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact (by simpa only [B, abs_zero, mul_zero, zero_mul, Real.sqrt_zero] using h :
      Tendsto (fun z => C * B z) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  apply radial_forward_phase_derivative_of_vanishing_error A a d hb hEndpoint hSmall
  filter_upwards [hEnergy, nhdsWithin_le_nhds hBuffer] with z hE hMotion
  obtain ⟨E, Eerr, hFull, hErr⟩ := hE
  let u := radialForwardDifference A a b z
  have hu : u 0 =ᵐ[volume] z • toEnergy units b := hMotion.2.1
  have hNorm : xNorm 3 (u 0) = |z| * xNorm 3 (toEnergy units b) :=
    (QG.Scalar.Geometry.xNorm_eq_of_ae 3 hu).trans (xNorm_smul z (hb 3))
  have hFour (s : ℝ) (hs : s ∈ Icc (-T) T) : xNorm 4 (u s) ^ 2 ≤ B z * |z| := by
    have hSmooth (s : ℝ) (hs : s ∈ Icc (-T) T) : SmoothEnergy (u s) := (hMotion.2.2 s hs).1
    have hSix (s : ℝ) (hs : s ∈ Icc (-T) T) : xNorm 6 (u s) ≤ ρ := (hMotion.2.2 s hs).2.le
    apply radial_forward_order_four_squared_le (hSmooth s hs) hM _ (hSix s hs)
    have h := radial_forward_order_three_energy_bound hT hK hρ.le hSmooth hSix hFull s hs
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ M * |z|)
    rw [hNorm] at h
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ K * (K * xNorm 3 (toEnergy units b) ^ 2) *
      Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T))]
    exact h.trans_eq (by ring)
  have hZero : u 0 - z • w 0 =ᵐ[volume] 0 := by
    filter_upwards [hu, hInitial] with k hk hwk
    simp only [Pi.sub_apply, Pi.smul_apply, hk, hwk, sub_self, Pi.zero_apply]
  have hNormZero := QG.Scalar.Geometry.xNorm_eq_of_ae 3 hZero
  rw [xNorm_zero] at hNormZero
  have hE0 : Eerr 0 = 0 := by
    apply le_antisymm _ (hErr.comparison 0 h0).1
    simpa only [show radialForwardDifference A a b z = u from rfl, hNormZero,
      zero_pow (by decide : 2 ≠ 0), mul_zero] using (hErr.comparison 0 h0).2.2
  have hResult := radial_forward_order_three_error_bound (z := 1) hK
    (mul_nonneg (hB z) (abs_nonneg z)) hE0
    (fun s hs => by simpa only [abs_one, one_pow, mul_one] using hFour s hs) hErr (d-a)
    (abs_le.mp (show |d-a| ≤ T from le_rfl))
  refine hResult.trans_eq ?_
  have hFactor : K * (K * (B z * |z|) ^ 2) * Real.exp ((1+K) * T) =
      (K * K * Real.exp ((1+K) * T)) * (B z * |z|) ^ 2 := by ring
  rw [abs_one, one_pow, mul_one, hFactor, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (mul_nonneg (hB z) (abs_nonneg z))]
  exact (mul_assoc C (B z) |z|).symm

/-- Uniform estimates on accepted signed subslabs suffice. The entrance
increment and the actual order-six buffer yield the strict improvement
of the continuous test for all sufficiently small entrance parameters. -/
theorem radial_forward_accepted_order_three_energies
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp}
    (hb : SmoothEnergy (toEnergy units b)) {w : ℝ → Amp}
    {K D r : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hr : 0 < r) (test : ℝ → ℝ → ℝ)
    (hLocal : let T := |d-a|
      ∀ᶠ z in 𝓝[≠] (0 : ℝ),
        ContinuousOn (test z) (Icc (-T) T) ∧ test z 0 < r ∧
        ∀ t ∈ Icc 0 T, (∀ s ∈ Icc (-t) t, test z s ≤ r) → ∃ E Eerr,
          let u := radialForwardDifference A a b z
          RadialForwardEnergyOn 3 t K u E (fun s => xNorm 4 (u s) ^ 4) ∧
          RadialForwardEnergyOn 3 t K (fun s => u s - z • w s) Eerr
            (fun s => xNorm 4 (u s) ^ 4) ∧
          ∀ s ∈ Icc (-t) t, test z s ≤ D * xNorm 4 (u s)) :
    let T := |d-a|
    ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∃ E Eerr,
      let u := radialForwardDifference A a b z
      RadialForwardEnergyOn 3 T K u E (fun s => xNorm 4 (u s)^4) ∧
      RadialForwardEnergyOn 3 T K (fun s => u s - z • w s) Eerr (fun s => xNorm 4 (u s)^4) := by
  let T := |d-a|
  have hT : 0 ≤ T := abs_nonneg _
  obtain ⟨ρ,hρ,_,_,_,_,_,hBuffer⟩ := radial_forward_buffered_difference A a T hT hb
  let bound (z : ℝ) := D ^ 2 * ρ * Real.sqrt
    (K * (K * (|z| * xNorm 3 (toEnergy units b)) ^ 2) *
      Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T))
  have hBound : Continuous bound := by
    unfold bound
    exact continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_const.mul (continuous_const.mul ((continuous_abs.mul continuous_const).pow 2))).mul
        continuous_const))
  have hSmall : bound 0 < r ^ 2 := by
    simpa only [bound, abs_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.sqrt_zero]
      using (sq_pos_of_pos hr)
  have hGap := hBound.continuousAt.eventually_lt continuousAt_const hSmall
  filter_upwards [hLocal, nhdsWithin_le_nhds hBuffer, nhdsWithin_le_nhds hGap] with z hL hB hG
  obtain ⟨hTest,hStart,hRows⟩ := hL
  let u := radialForwardDifference A a b z
  have hNorm : xNorm 3 (u 0) = |z| * xNorm 3 (toEnergy units b) :=
    (QG.Scalar.Geometry.xNorm_eq_of_ae 3 hB.2.1).trans (xNorm_smul z (hb 3))
  have hStay := radial_forward_first_exit_of_order_three hK hρ.le hD hr hTest hStart
    (fun s hs => (hB.2.2 s hs).1) (fun s hs => (hB.2.2 s hs).2.le)
    (fun t ht hAccept => by
      obtain ⟨E,_,hE,_,hPrice⟩ := hRows t ⟨ht.1.le,ht.2⟩ hAccept
      exact ⟨E,hE,hPrice⟩)
    (by simpa only [show radialForwardDifference A a b z = u from rfl, hNorm] using hG)
  obtain ⟨E,Eerr,hE,hErr,_⟩ := hRows T ⟨hT,le_rfl⟩ (fun s hs => (hStay s hs).le)
  exact ⟨E,Eerr,hE,hErr⟩

/-- Uniform estimates on accepted signed subslabs suffice. The entrance
increment and the actual order-six buffer yield the strict improvement
of the continuous test for all sufficiently small entrance parameters. -/
theorem radial_forward_phase_derivative_of_accepted_order_three_energies
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp}
    (hb : SmoothEnergy (toEnergy units b)) {w : ℝ → Amp}
    (hInitial : w 0 =ᵐ[volume] toEnergy units b)
    (hEndpoint : SmoothEnergy (w (d-a))) {K D r : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hr : 0 < r) (test : ℝ → ℝ → ℝ)
    (hLocal : let T := |d-a|
      ∀ᶠ z in 𝓝[≠] (0 : ℝ),
        ContinuousOn (test z) (Icc (-T) T) ∧ test z 0 < r ∧
        ∀ t ∈ Icc 0 T, (∀ s ∈ Icc (-t) t, test z s ≤ r) → ∃ E Eerr,
          let u := radialForwardDifference A a b z
          RadialForwardEnergyOn 3 t K u E (fun s => xNorm 4 (u s) ^ 4) ∧
          RadialForwardEnergyOn 3 t K (fun s => u s - z • w s) Eerr
            (fun s => xNorm 4 (u s) ^ 4) ∧
          ∀ s ∈ Icc (-t) t, test z s ≤ D * xNorm 4 (u s)) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 (w (d-a))) 0 := by
  exact radial_forward_phase_derivative_of_order_three_energies A a d hb hInitial hEndpoint hK
    (radial_forward_accepted_order_three_energies A a d hb hK hD hr test hLocal)

end QG.Scalar.Geometry.Dirichlet
