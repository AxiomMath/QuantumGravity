import QG.Scalar.Geometry.Radial.Evolution.RadialForwardFirstExit

/-! The signed forward derivative needs only the order-three
energy and the original order-six buffer. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

set_option maxHeartbeats 1500000

/-- The protected order-six aperture absorbs the square of the order-three
Taylor forcing into the order-three energy on the same signed slab. -/
theorem radial_forward_order_three_energy_bound {T K ρ : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (_hρ : 0 ≤ ρ) {u : ℝ → Amp} {E : ℝ → ℝ}
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (u s))
    (hBuffer : ∀ s ∈ Icc (-T) T, xNorm 6 (u s) ≤ ρ)
    (hEnergy : RadialForwardEnergyOn 3 T K u E (fun s => xNorm 4 (u s) ^ 4)) :
    ∀ s ∈ Icc (-T) T, xNorm 3 (u s) ^ 2 ≤
      K * (K * xNorm 3 (u 0) ^ 2) * Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T) := by
  let D := K * (1 + ρ ^ 2 * K)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hRate (s : ℝ) (hs : s ∈ Icc (-T) T) : |deriv E s| ≤ D * E s := by
    have hI : xNorm 4 (u s) ^ 2 ≤ xNorm 3 (u s) * ρ :=
      (radial_forward_xNorm_adjacent 3 (hSmooth s hs)).trans
        (mul_le_mul_of_nonneg_left ((lower_X (by decide : 5 ≤ 6) (hSmooth s hs 6)).2.trans (hBuffer s hs))
          (xNorm_nonneg _ _))
    have hSource : xNorm 4 (u s) ^ 4 ≤ ρ ^ 2 * K * E s := by
      calc
        _ = (xNorm 4 (u s) ^ 2) ^ 2 := by ring
        _ ≤ (xNorm 3 (u s) * ρ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hI 2
        _ = ρ ^ 2 * xNorm 3 (u s) ^ 2 := by ring
        _ ≤ ρ ^ 2 * (K * E s) :=
          mul_le_mul_of_nonneg_left (hEnergy.comparison s hs).2.1 (sq_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ K * E s + K * xNorm 4 (u s) ^ 4 := (hEnergy.derivative s hs).2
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
    _ ≤ K * ((K * xNorm 3 (u 0) ^ 2) * Real.exp ((1+D) * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hEnergy.comparison 0 h0).2.2 hExp
        (Real.exp_nonneg _) (mul_nonneg hK (sq_nonneg _))) hK
    _ = _ := by dsimp only [D]; ring

set_option maxHeartbeats 1200000 in
/-- The order-three energy on accepted subslabs strictly improves a chart
test bounded by the order-four norm. The initial gap is an explicit
condition on the original entrance increment, the buffered order-six
radius and the common energy constants. -/
theorem radial_forward_first_exit_of_order_three {T K ρ D r : ℝ}
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (_hD : 0 ≤ D) (hr : 0 < r)
    {u : ℝ → Amp} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-T) T)) (hInitial : f 0 < r)
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (u s))
    (hBuffer : ∀ s ∈ Icc (-T) T, xNorm 6 (u s) ≤ ρ)
    (hLocal : ∀ t ∈ Ioc 0 T, (∀ s ∈ Icc (-t) t, f s ≤ r) →
      ∃ E : ℝ → ℝ, RadialForwardEnergyOn 3 t K u E (fun s => xNorm 4 (u s) ^ 4) ∧
        ∀ s ∈ Icc (-t) t, f s ≤ D * xNorm 4 (u s))
    (hGap : D ^ 2 * ρ * Real.sqrt
      (K * (K * xNorm 3 (u 0) ^ 2) * Real.exp ((1 + K * (1 + ρ ^ 2 * K)) * T)) < r ^ 2) :
    ∀ s ∈ Icc (-T) T, f s < r := by
  apply radial_forward_stay_below_level hf hInitial
  intro t ht hTests
  obtain ⟨E, hEnergy, hTest⟩ := hLocal t ht hTests
  have hsub : Icc (-t) t ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg ht.2) ht.2
  let V := 1 + K * (1 + ρ ^ 2 * K)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hPrice (s : ℝ) (hs : s ∈ Icc (-t) t) : f s < r := by
    have hThree := radial_forward_order_three_energy_bound ht.1.le hK hρ
      (fun l hl => hSmooth l (hsub hl)) (fun l hl => hBuffer l (hsub hl)) hEnergy s hs
    have hExp : Real.exp (V * t) ≤ Real.exp (V * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hV)
    have hThree' : xNorm 3 (u s) ^ 2 ≤
        K * (K * xNorm 3 (u 0) ^ 2) * Real.exp (V * T) :=
      hThree.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
    have hNorm := Real.le_sqrt_of_sq_le hThree'
    have hFour : xNorm 4 (u s) ^ 2 ≤
        ρ * Real.sqrt (K * (K * xNorm 3 (u 0) ^ 2) * Real.exp (V * T)) := by
      refine (radial_forward_xNorm_adjacent 3 (hSmooth s (hsub hs))).trans ?_
      rw [mul_comm ρ]
      exact mul_le_mul hNorm ((lower_X (by decide : 5 ≤ 6) (hSmooth s (hsub hs) 6)).2.trans (hBuffer s (hsub hs)))
        (xNorm_nonneg _ _) (Real.sqrt_nonneg _)
    apply (hTest s hs).trans_lt
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hFour (sq_nonneg D)).trans_lt (by
      simpa only [mul_assoc, V] using hGap)
  exact ⟨hPrice t ⟨by linarith [ht.1], le_rfl⟩, hPrice (-t) ⟨le_rfl, by linarith [ht.1]⟩⟩

set_option maxHeartbeats 1200000 in
/-- A vanishing normalized order-three error at the actual endpoint gives its
completed energy derivative in the literal entrance parameter. -/
theorem radial_forward_phase_derivative_of_vanishing_error
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b w : Amp}
    (hb : SmoothEnergy (toEnergy units b)) (hw : SmoothEnergy w)
    {eRate : ℝ → ℝ} (hSmall : Tendsto eRate (𝓝[≠] 0) (𝓝 0))
    (hError : ∀ᶠ z in 𝓝[≠] (0 : ℝ),
      xNorm 3 (radialForwardDifference A a b z (d-a) - z • w) ≤ eRate z * |z|) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 w) 0 := by
  let T := |d-a|
  have hT : 0 ≤ T := abs_nonneg _
  have hd := abs_le.mp (show |d-a| ≤ T from le_rfl)
  obtain ⟨ρ, _, I, _, _, hI, hCentre, hBuffered⟩ :=
    radial_forward_buffered_difference A a T hT hb
  have hdI : d ∈ I := hI ⟨by linarith [hd.1], by linarith [hd.2]⟩
  let f (z : ℝ) := A.flow a d (ray (A.y a) b z)
  have h0 : f 0 =ᵐ[volume] A.y d := by
    have h := hCentre d hdI
    rw [radialForwardDifference, show a + (d-a) = d by ring] at h
    exact h.mono fun k hk => sub_eq_zero.mp hk
  have hf : ∀ᶠ z in 𝓝 (0 : ℝ), SmoothEnergy (f z) :=
    hBuffered.mono fun z hz => ((hz.1.2 d hdI).1).1
  have hCoord : coordinates 3 (f 0) = coordinates 3 (A.y d) :=
    SmallBranch.coordinates_congr (hf.self_of_nhds 3) ((A.lift d).2.1 3) h0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  change Tendsto (fun z : ℝ => z⁻¹ • (coordinates 3 (f (0 + z)) - coordinates 3 (f 0)))
    (𝓝[≠] 0) (𝓝 (coordinates 3 w))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hSmall
  have hNonzero : ∀ᶠ z in 𝓝[≠] (0 : ℝ), z ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hError, nhdsWithin_le_nhds hf, hNonzero] with z hE hF hz
  let e := f z - A.y d - z • w
  have he : X 3 e := x_sub (x_sub (hF 3) ((A.lift d).2.1 3)) (x_smul z (hw 3))
  have hE' : xNorm 3 e ≤ eRate z * |z| := by
    simpa only [radialForwardDifference, show a + (d-a) = d by ring, e, f] using hE
  have hEq : coordinates 3 (z⁻¹ • e) =
      z⁻¹ • (coordinates 3 (f z) - coordinates 3 (f 0)) - coordinates 3 w := by
    rw [coordinates_smul _ he, show e = (f z - A.y d) - z • w from rfl,
      coordinates_sub (x_sub (hF 3) ((A.lift d).2.1 3)) (x_smul z (hw 3)),
      coordinates_sub (hF 3) ((A.lift d).2.1 3), coordinates_smul z (hw 3),
      smul_sub, smul_smul, inv_mul_cancel₀ hz, one_smul, hCoord]
  rw [zero_add, dist_eq_norm, ← hEq]
  refine (coordinates_norm_le_xNorm (x_smul _ he)).trans ?_
  rw [xNorm_smul _ he, abs_inv]
  calc
    _ ≤ |z|⁻¹ * (eRate z * |z|) := mul_le_mul_of_nonneg_left hE' (inv_nonneg.mpr (abs_nonneg _))
    _ = eRate z := by field_simp [abs_ne_zero.mpr hz]


end QG.Scalar.Geometry.Dirichlet
