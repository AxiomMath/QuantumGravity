import QG.Scalar.Laboratory.Newton.Flow.NewtonShortRay
import QG.Scalar.Laboratory.Newton.Flow.NewtonFluxMargin
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
import QG.Scalar.Geometry.Spacetime.ShortSignedEntrance

/-! A compact positive fitted reference on a short signed ray. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub)

set_option autoImplicit false

/-- A nonzero ray with zero entrance flux gives a compact strong-centre
curve with a positive amplitude and the quarter-energy flux bound. -/
theorem newton_short_centre {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (S : History → Tangent) (δ : ℝ) {z : Label} (hz : z ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      flux (energyData c (y.1 • z)) = 0 → Geometry.ShortSignedEntrance e S (y.1 • z) δ y.2 →
      let u := e.flow (energyData c (y.1 • z))
      let P := (fun t => newtonStrongCentre c (u t)) '' Icc (-y.2) y.2
      (∀ w ∈ P, Amplitude w ∧ 0 < normAmp w) ∧ IsCompact (ampLp '' P) ∧
        (∀ w ∈ P, ‖flux w‖ ≤ normAmp w ^ 2 / 4 ∧ X 2 w ∧ xNorm 2 w ≤ R) := by
  obtain ⟨K, _, b, hb, hRay⟩ := newton_short_ray e hz
  obtain ⟨ε, hε, hMargin⟩ := newton_flux_margin
  obtain ⟨M, hM, hCentre⟩ := newton_strong_centre c
  have hPos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hRelSmall : ∀ᶠ a : ℝ in 𝓝[>] 0, M * K ^ 2 * a ≤ ε * b := by
    have hCont : ContinuousAt (fun a : ℝ => M * K ^ 2 * a) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    refine (hCont.continuousWithinAt.eventually_lt_const ?_).mono fun _ ha => ha.le
    simpa only [mul_zero] using mul_pos hε hb
  have hCapSmall : ∀ᶠ a : ℝ in 𝓝[>] 0, K * a + M * (K * a) ^ 2 ≤ R := by
    have hLin : Continuous (fun a : ℝ => K * a) := continuous_const.mul continuous_id
    have hCont : ContinuousAt (fun a : ℝ => K * a + M * (K * a) ^ 2) 0 :=
      (hLin.add (continuous_const.mul (hLin.pow 2))).continuousAt
    refine (hCont.continuousWithinAt.eventually_lt_const ?_).mono fun _ ha => ha.le
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hR
  filter_upwards [hRay, (hPos.and (hRelSmall.and hCapSmall)).prod_mk hPos] with y hLocal hSmall
  obtain ⟨⟨ha, hRel, hCap⟩, _⟩ := hSmall
  intro hFlux hs u P
  let I := Icc (-y.2) y.2
  have hu₂ (t : ℝ) (ht : t ∈ I) : X 2 (u t) := (hLocal t ht).1 2
  have hPhase : ContinuousOn (fun t => coordinates 2 (u t)) I := by
    intro t ht
    exact ((hs.derivatives (abs_le.mpr ht)).1 2).continuousAt.continuousWithinAt
  have hPoint (t : ℝ) (ht : t ∈ I) :
      let w := newtonStrongCentre c (u t)
      Amplitude w ∧ 0 < normAmp w ∧ ‖flux w‖ ≤ normAmp w ^ 2 / 4 ∧
        X 2 w ∧ xNorm 2 w ≤ R := by
    intro w
    obtain ⟨_, huHi, huLo⟩ := hLocal t ht
    obtain ⟨hw, _, hError⟩ := hCentre (hu₂ t ht)
    have hDiff := x_sub hw (hu₂ t ht)
    have hQuad : xNorm 2 (w - u t) ≤ M * (K * y.1) ^ 2 :=
      hError.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (xNorm_nonneg _ _) huHi 2) hM)
    have hRelative : normAmp (w - u t) ≤ ε * normAmp (u t) := by
      calc
        _ ≤ M * (K * y.1) ^ 2 := (amplitude_norm_of_order hDiff).2.trans hQuad
        _ = (M * K ^ 2 * y.1) * y.1 := by ring
        _ ≤ (ε * b) * y.1 := mul_le_mul_of_nonneg_right hRel ha.le
        _ = ε * (b * y.1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left huLo hε.le
    have huFlux : flux (u t) = 0 := (hs.charges t (abs_le.mpr ht)).2.2.trans hFlux
    have hwA := (amplitude_norm_of_order hw).1
    obtain ⟨hwPos, hwFlux⟩ := hMargin (amplitude_norm_of_order (hu₂ t ht)).1 hwA
      ((mul_pos hb ha).trans_le huLo) huFlux hRelative
    refine ⟨hwA, hwPos, hwFlux, hw, ?_⟩
    calc
      xNorm 2 w = xNorm 2 ((w - u t) + u t) := by rw [sub_add_cancel]
      _ ≤ xNorm 2 (w - u t) + xNorm 2 (u t) := xNorm_add_le hDiff (hu₂ t ht)
      _ ≤ M * (K * y.1) ^ 2 + K * y.1 := add_le_add hQuad huHi
      _ ≤ R := by rw [add_comm]; exact hCap
  refine ⟨?_, newton_strong_centre_compact c isCompact_Icc hu₂ hPhase, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hPoint t ht).1, (hPoint t ht).2.1⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hPoint t ht).2.2

end QG.Scalar.Laboratory
