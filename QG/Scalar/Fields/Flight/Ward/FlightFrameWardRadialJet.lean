import QG.Scalar.Fields.Flight.Ward.FlightFrameWardTaylor
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardMixedJet

noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace QG.Scalar.Fields

/-! The vanishing axis quotient supplies one radial power for every time jet. -/

set_option autoImplicit false

theorem flight_frame_ward_radial_jet {n : ℕ} {f Y Z : ℝ × ℝ → ℝ} {t x C : ℝ} (k : ℕ)
    (hx : 0 < x) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 x, ContDiffAt ℝ ∞ f (t,s))
    (hbound : ∀ s ∈ Icc 0 x, |flightFrameWardMixedJet (n+1) k f (t,s)| ≤ C)
    (he : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ 1 Y (u,0) ∧ Y (u,0) = 0 ∧
      (∀ r ∈ Ioc (0:ℝ) x, f (u,r) = r^n * Y (u,r)) ∧ Y (u,x) = Z (u,x)) :
    ContDiffAt ℝ ∞ (fun u => Z (u,x)) t ∧
      |iteratedDeriv k (fun u => Z (u,x)) t| ≤ C*x := by
  have hxI : x ∈ Ioc 0 x := ⟨hx, le_rfl⟩
  have hpow : 0 < x^n := pow_pos hx n
  have hNearCut : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 x := by
    have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := eventually_mem_nhdsWithin
    filter_upwards [hPos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with r hr hrx
    exact ⟨hr, (mem_Iio.mp hrx).le⟩
  have hAxis : ∀ᶠ u in 𝓝 t, ∃ M : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), |f (u,r)| ≤ M*r^(n+1) := by
    filter_upwards [he] with u hu
    have hDeriv : DifferentiableAt ℝ (fun r : ℝ => Y (u,r)) 0 :=
      (hu.1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
    have hBig : (fun r : ℝ => Y (u,r)) =O[𝓝 (0:ℝ)] (fun r => r) := by
      simpa only [hu.2.1, sub_zero] using hDeriv.isBigO_sub
    obtain ⟨M, hM⟩ := (hBig.mono nhdsWithin_le_nhds).bound
    refine ⟨M, ?_⟩
    filter_upwards [hM, hNearCut] with r hr hrI
    have hrPow : 0 < r^n := pow_pos hrI.1 n
    calc
      |f (u,r)| = r^n * |Y (u,r)| := by rw [hu.2.2.1 r hrI, abs_mul, abs_of_pos hrPow]
      _ ≤ r^n * (M*r) := mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs, abs_of_pos hrI.1] using hr) hrPow.le
      _ = M*r^(n+1) := by rw [pow_succ, mul_left_comm]
  have hEndpoint : (fun u => f (u,x)) =ᶠ[𝓝 t] fun u => x^n * Z (u,x) := by
    filter_upwards [he] with u hu
    rw [hu.2.2.1 x hxI, hu.2.2.2]
  have hDiv : (fun u => (x^n)⁻¹ * f (u,x)) =ᶠ[𝓝 t] fun u => Z (u,x) := by
    filter_upwards [hEndpoint] with u hu
    rw [hu, ← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]
  have hSlice : ContDiffAt ℝ ∞ (fun u => f (u,x)) t :=
    (hf x ⟨hx.le, le_rfl⟩).comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hSmooth : ContDiffAt ℝ ∞ (fun u => Z (u,x)) t :=
    (contDiffAt_const.mul hSlice).congr_of_eventuallyEq hDiv.symm
  have hTaylor := flight_frame_ward_taylor k hx hC hf hbound hAxis
  rw [(hEndpoint.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const_mul_field, abs_mul,
    abs_of_pos hpow, pow_succ] at hTaylor
  refine ⟨hSmooth, le_of_mul_le_mul_left ?_ hpow⟩
  calc
    x^n * |iteratedDeriv k (fun u => Z (u,x)) t| ≤ C * (x^n * x) := hTaylor
    _ = x^n * (C*x) := by ac_rfl

end QG.Scalar.Fields
