import QG.Scalar.Geometry.Radial.Evolution.RadialForwardDifference

/-! Signed order-four control and the order-three linearization error
for the literal radial entrance, with the physical energy suppliers
exposed at both orders. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A signed, forced squared energy for a specified physical difference.
The source is the square of the norm used in the energy estimate. -/
structure RadialForwardEnergyOn (m : ℕ) (T K : ℝ)
    (u : ℝ → Amp) (E source : ℝ → ℝ) : Prop where
  comparison : ∀ s ∈ Icc (-T) T,
    0 ≤ E s ∧ xNorm m (u s) ^ 2 ≤ K * E s ∧ E s ≤ K * xNorm m (u s) ^ 2
  derivative : ∀ s ∈ Icc (-T) T,
    HasDerivAt E (deriv E s) s ∧ |deriv E s| ≤ K * E s + K * source s

/-- The protected order-six aperture absorbs the square of the order-four
Taylor forcing into the order-four energy on the same signed slab. -/
theorem radial_forward_order_four_energy_bound {T K ρ : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (_hρ : 0 ≤ ρ) {u : ℝ → Amp} {E : ℝ → ℝ}
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (u s))
    (hBuffer : ∀ s ∈ Icc (-T) T, xNorm 6 (u s) ≤ ρ)
    (hEnergy : RadialForwardEnergyOn 4 T K u E (fun s => xNorm 5 (u s) ^ 4)) :
    ∀ s ∈ Icc (-T) T, xNorm 4 (u s) ^ 2 ≤
      K * (K * xNorm 4 (u 0) ^ 2) * Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T) := by
  let D := K * (1 + ρ ^ 2 * K)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hRate (s : ℝ) (hs : s ∈ Icc (-T) T) : |deriv E s| ≤ D * E s := by
    have hI : xNorm 5 (u s) ^ 2 ≤ xNorm 4 (u s) * ρ :=
      (radial_forward_xNorm_adjacent 4 (hSmooth s hs)).trans
        (mul_le_mul_of_nonneg_left (hBuffer s hs) (xNorm_nonneg _ _))
    have hSource : xNorm 5 (u s) ^ 4 ≤ ρ ^ 2 * K * E s := by
      calc
        _ = (xNorm 5 (u s) ^ 2) ^ 2 := by ring
        _ ≤ (xNorm 4 (u s) * ρ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hI 2
        _ = ρ ^ 2 * xNorm 4 (u s) ^ 2 := by ring
        _ ≤ ρ ^ 2 * (K * E s) :=
          mul_le_mul_of_nonneg_left (hEnergy.comparison s hs).2.1 (sq_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ K * E s + K * xNorm 5 (u s) ^ 4 := (hEnergy.derivative s hs).2
      _ ≤ K * E s + K * (ρ ^ 2 * K * E s) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hSource hK) _
      _ = _ := by dsimp only [D]; ring
  intro s hs
  have hG := gronwall_with_error_two_sided hD (E := 0) le_rfl
    (fun t ht => (hEnergy.comparison t ht).1) (fun t ht => (hEnergy.derivative t ht).1)
    (fun t ht => by simpa only [add_zero] using hRate t ht) (abs_le.mpr hs)
  rw [add_zero] at hG
  have hExp : Real.exp ((1+D) * |s|) ≤ Real.exp ((1+D) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity))
  calc
    _ ≤ K * E s := (hEnergy.comparison s hs).2.1
    _ ≤ K * (E 0 * Real.exp ((1+D) * |s|)) := mul_le_mul_of_nonneg_left hG hK
    _ ≤ K * ((K * xNorm 4 (u 0) ^ 2) * Real.exp ((1+D) * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hEnergy.comparison 0 h0).2.2 hExp
        (Real.exp_nonneg _) (mul_nonneg hK (sq_nonneg _))) hK
    _ = _ := by dsimp only [D]; ring

/-- The order-three energy of the linearization error has quartic squared
size in the entrance increment, hence its physical norm is quadratic. -/
theorem radial_forward_order_three_error_bound {T K B z : ℝ}
    (hK : 0 ≤ K) (_hB : 0 ≤ B) {u q : ℝ → Amp} {E : ℝ → ℝ}
    (hInitial : E 0 = 0)
    (hOrderFour : ∀ s ∈ Icc (-T) T, xNorm 4 (u s) ^ 2 ≤ B * |z| ^ 2)
    (hEnergy : RadialForwardEnergyOn 3 T K q E (fun s => xNorm 4 (u s) ^ 4)) :
    ∀ s ∈ Icc (-T) T, xNorm 3 (q s) ≤
      Real.sqrt (K * (K * B ^ 2) * Real.exp ((1+K) * T)) * |z| ^ 2 := by
  let R := K * B ^ 2 * |z| ^ 4
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  intro s hs
  have hG := gronwall_with_error_two_sided hK hR
    (fun t ht => (hEnergy.comparison t ht).1) (fun t ht => (hEnergy.derivative t ht).1)
    (fun t ht => ?_) (abs_le.mpr hs)
  · rw [hInitial, zero_add] at hG
    have hExp : Real.exp ((1+K) * |s|) ≤ Real.exp ((1+K) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ K * (K * B ^ 2) * Real.exp ((1+K) * T))]
    calc
      _ ≤ K * E s := (hEnergy.comparison s hs).2.1
      _ ≤ K * (R * Real.exp ((1+K) * |s|)) := mul_le_mul_of_nonneg_left hG hK
      _ ≤ K * (R * Real.exp ((1+K) * T)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hExp hR) hK
      _ = _ := by dsimp only [R]; ring
  · refine (hEnergy.derivative t ht).2.trans (add_le_add_right ?_ _)
    calc
      K * xNorm 4 (u t) ^ 4 = K * (xNorm 4 (u t) ^ 2) ^ 2 := by ring
      _ ≤ K * (B * |z| ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) (hOrderFour t ht) 2) hK
      _ = R := by dsimp only [R]; ring

/-- The signed energy inequalities on the actual nonlinear difference and
its error from the physical linear path give the original order-three
entrance derivative. The order-six buffer and the initial data come from
the installed motion. -/
theorem radial_forward_phase_derivative_of_signed_energies
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp}
    (hb : SmoothEnergy (toEnergy units b)) {w : ℝ → Amp}
    (hInitial : w 0 =ᵐ[volume] toEnergy units b)
    (hEndpoint : SmoothEnergy (w (d-a))) {K : ℝ} (hK : 0 ≤ K)
    (hEnergy : let T := |d-a|
      ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∃ E4 E3,
        let u := radialForwardDifference A a b z
        RadialForwardEnergyOn 4 T K u E4 (fun s => xNorm 5 (u s) ^ 4) ∧
        RadialForwardEnergyOn 3 T K (fun s => u s - z • w s) E3
          (fun s => xNorm 4 (u s) ^ 4)) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 (w (d-a))) 0 := by
  let T := |d-a|
  have hT : 0 ≤ T := abs_nonneg _
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  obtain ⟨ρ, hρ, _, _, _, _, _, hBuffer⟩ :=
    radial_forward_buffered_difference A a T hT hb
  let B := K * (K * xNorm 4 (toEnergy units b) ^ 2) *
    Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C := Real.sqrt (K * (K * B ^ 2) * Real.exp ((1+K) * T))
  apply radial_forward_phase_derivative_of_quadratic_error A a d hb hEndpoint (C := C)
    (Real.sqrt_nonneg _)
  filter_upwards [hEnergy, nhdsWithin_le_nhds hBuffer] with z hE hMotion
  obtain ⟨E4, E3, h4, h3⟩ := hE
  let u := radialForwardDifference A a b z
  have hu : u 0 =ᵐ[volume] z • toEnergy units b := hMotion.2.1
  have hNorm : xNorm 4 (u 0) = |z| * xNorm 4 (toEnergy units b) :=
    (QG.Scalar.Geometry.xNorm_eq_of_ae 4 hu).trans (xNorm_smul z (hb 4))
  have hOrderFour (s : ℝ) (hs : s ∈ Icc (-T) T) :
      xNorm 4 (u s) ^ 2 ≤ B * |z| ^ 2 := by
    have h := radial_forward_order_four_energy_bound hT hK hρ.le
      (fun s hs => (hMotion.2.2 s hs).1) (fun s hs => (hMotion.2.2 s hs).2.le) h4 s hs
    rw [hNorm] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hZero : u 0 - z • w 0 =ᵐ[volume] 0 := by
    filter_upwards [hu, hInitial] with k hk hwk
    simp only [Pi.sub_apply, Pi.smul_apply, hk, hwk, sub_self, Pi.zero_apply]
  have hNormZero := QG.Scalar.Geometry.xNorm_eq_of_ae 3 hZero
  rw [xNorm_zero] at hNormZero
  have hE3 : E3 0 = 0 := by
    apply le_antisymm _ (h3.comparison 0 h0).1
    simpa only [show radialForwardDifference A a b z = u from rfl, hNormZero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (h3.comparison 0 h0).2.2
  exact radial_forward_order_three_error_bound hK hB hE3 hOrderFour h3 (d-a)
    (abs_le.mp (show |d-a| ≤ T from le_rfl))

end QG.Scalar.Geometry.Dirichlet
