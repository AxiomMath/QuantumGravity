import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots

noncomputable section

open Filter Set MeasureTheory
open scoped Matrix SchwartzMap ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

local notation "Slots" => Component → FourierLp

open scoped InnerProductSpace

theorem flight_frame_time_shell {V : (Slots) →L[ℂ] amplitudeSpace}
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    {z : amplitudeSpace} (hz : ‖z‖ = 1)
    {l L : ℝ} (hl : 1 ≤ l) (hL : 0 ≤ L)
    (hfar : ∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l^2 ≤ ‖k‖)
    {m : ℕ} {p : Space3} (hp : ‖p‖ ≤ 2)
    {u : Slots} (hu : ∀ i, FlightFrameMoment l p m (u i) L) :
    ‖⟪z,V u⟫_ℂ‖ ≤ ‖V‖ * (L*(l⁻¹)^m) := by
  let shell : Set Space3 := {k | 3 * l ^ 2 ≤ ‖k‖}
  have hShellMeas : MeasurableSet shell := measurableSet_le measurable_const measurable_norm
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hInv : 0 ≤ (l⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr hlPos.le) _
  let center : Space3 := l ^ 2 • p
  have hCenter : ‖center‖ ≤ 2 * l ^ 2 := by
    change ‖l ^ 2 • p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp (sq_nonneg l)
  have hOffset (k : Space3) (hk : k ∈ shell) : l ≤ flightFrameOffset l p k := by
    have hDistance : l ^ 2 ≤ ‖k - center‖ := by
      calc
        l ^ 2 = 3 * l ^ 2 - 2 * l ^ 2 := by ring
        _ ≤ ‖k‖ - ‖center‖ := sub_le_sub hk hCenter
        _ ≤ ‖k - center‖ := norm_sub_norm_le k center
    have hScaled : l ≤ ‖l⁻¹ • (k - center)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlPos.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ hlPos).mpr (by simpa only [pow_two] using hDistance)
    exact hScaled.trans (le_add_of_nonneg_left zero_le_one)
  have hCutLp (i : Component) : MemLp (shell.indicator (⇑(u i))) 2 volume :=
    (Lp.memLp (u i)).indicator hShellMeas.nullMeasurableSet
  let cut : Slots := fun i => (hCutLp i).toLp _
  have hCut (i : Component) : ⇑(cut i) =ᵐ[volume] shell.indicator (⇑(u i)) :=
    (hCutLp i).coeFn_toLp
  have hBound : ‖cut‖ ≤ L * (l⁻¹)^m := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL hInv)).mpr
    intro i
    let weighted (k : Space3) : ℂ := (flightFrameOffset l p k)^m • u i k
    let major : Space3 → ℝ := (l⁻¹)^m • fun k => ‖weighted k‖
    have hWeighted : MemLp weighted 2 volume := (hu i).1
    have hMajor : MemLp major 2 volume := hWeighted.norm.const_smul ((l⁻¹)^m)
    have hPoint (k : Space3) : ‖shell.indicator (⇑(u i)) k‖ ≤ major k := by
      by_cases hk : k ∈ shell
      · rw [indicator_of_mem hk]
        have hW := hOffset k hk
        have hWNonneg := hlPos.le.trans hW
        change ‖u i k‖ ≤ (l⁻¹)^m * ‖(flightFrameOffset l p k)^m • u i k‖
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hWNonneg _)]
        calc
          ‖u i k‖ = (l⁻¹)^m * (l^m * ‖u i k‖) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlPos.ne', one_pow, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlPos.le hW _) (norm_nonneg _)) hInv
      · rw [indicator_of_notMem hk, norm_zero]
        exact mul_nonneg hInv (norm_nonneg _)
    change ‖(hCutLp i).toLp _‖ ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm]
    refine (lpNorm_mono_real hMajor hPoint).trans ?_
    change lpNorm ((l⁻¹)^m • fun k => ‖weighted k‖) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hInv,
      lpNorm_norm hWeighted.aestronglyMeasurable, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hu i).2 hInv
  have hPair : ⟪z,V u⟫_ℂ = ⟪z,V cut⟫_ℂ := by
    change ⟪z.val,(V u).val⟫_ℂ = ⟪z.val,(V cut).val⟫_ℂ
    simp only [L2.inner_def, PiLp.inner_apply, RCLike.inner_apply']
    change (∫ k, ∑ i, conj (frameRep z.val k i) * frameRep (V u).val k i) =
      ∫ k, ∑ i, conj (frameRep z.val k i) * frameRep (V cut).val k i
    apply integral_congr_ae
    filter_upwards [hfar, hV u, hV cut, ae_all_iff.2 hCut] with k hFar huAt hCutAt hk
    by_cases hMem : k ∈ shell
    · have hSame : (fun i => cut i k) = fun i => u i k :=
        funext fun i => (hk i).trans (indicator_of_mem hMem _)
      rw [huAt, hCutAt, hSame]
    · have hzZero : frameRep z.val k = 0 := not_ne_iff.mp (fun h => hMem (hFar h))
      simp only [hzZero, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  calc
    ‖⟪z,V u⟫_ℂ‖ = ‖⟪z,V cut⟫_ℂ‖ := congrArg norm hPair
    _ ≤ ‖z‖ * ‖V cut‖ := norm_inner_le_norm (𝕜 := ℂ) z (V cut)
    _ ≤ ‖V‖ * (L*(l⁻¹)^m) := by
      rw [hz, one_mul]
      exact (V.le_opNorm cut).trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg V))

end QG.Scalar.Fields
