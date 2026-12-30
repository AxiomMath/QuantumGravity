import QG.Scalar.Fields.Flight.Time.FlightFrameTimeShell

/-! Control the pairing when the incoming shell lies outside the carrier band. -/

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

theorem flight_frame_ward_shell {V : (Slots) →L[ℂ] amplitudeSpace}
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    {z : amplitudeSpace} (hz : ‖z‖ = 1)
    {l L : ℝ} (hl : 16 ≤ l) (hL : 0 ≤ L)
    (hfar : ∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → ‖k‖ ≤ l^2/4 ∨ 3*l^2 ≤ ‖k‖)
    {m : ℕ} {p : Space3} (hp₀ : 1/2 ≤ ‖p‖) (hp : ‖p‖ ≤ 2)
    {u : Slots} (hu : ∀ i, FlightFrameMoment l p (2*m) (u i) L) :
    ‖⟪z,V u⟫_ℂ‖ ≤ ‖V‖ * (L*(l⁻¹)^m) := by
  let shell : Set Space3 := {k | ‖k‖ ≤ l ^ 2 / 4} ∪ {k | 3 * l ^ 2 ≤ ‖k‖}
  have hShellMeas : MeasurableSet shell :=
    (measurableSet_le measurable_norm measurable_const).union
      (measurableSet_le measurable_const measurable_norm)
  have hlPos : 0 < l := (by norm_num : (0:ℝ) < 16).trans_le hl
  have hInv : 0 ≤ (l⁻¹)^m := pow_nonneg (inv_nonneg.mpr hlPos.le) _
  let center : Space3 := l ^ 2 • p
  have hCenter : ‖center‖ = l ^ 2 * ‖p‖ := by
    change ‖l ^ 2 • p‖ = _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
  have hOffset (k : Space3) (hk : k ∈ shell) : l ≤ (flightFrameOffset l p k)^2 := by
    have hDistance : l ^ 2 / 4 ≤ ‖k - center‖ := by
      rcases hk with hk | hk
      · have hLower : l ^ 2 * (1/2) ≤ ‖center‖ := by
          rw [hCenter]
          exact mul_le_mul_of_nonneg_left hp₀ (sq_nonneg l)
        calc
          l ^ 2 / 4 = l ^ 2 * (1/2) - l ^ 2 / 4 := by ring
          _ ≤ ‖center‖ - ‖k‖ := sub_le_sub hLower hk
          _ ≤ ‖center - k‖ := norm_sub_norm_le center k
          _ = ‖k - center‖ := norm_sub_rev center k
      · have hUpper : ‖center‖ ≤ l ^ 2 * 2 := by
          rw [hCenter]
          exact mul_le_mul_of_nonneg_left hp (sq_nonneg l)
        calc
          l ^ 2 / 4 ≤ l ^ 2 := by linarith only [sq_nonneg l]
          _ = 3 * l ^ 2 - l ^ 2 * 2 := by ring
          _ ≤ ‖k‖ - ‖center‖ := sub_le_sub hk hUpper
          _ ≤ ‖k - center‖ := norm_sub_norm_le k center
    have hScaled : l / 4 ≤ ‖l⁻¹ • (k - center)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlPos.le), ← div_eq_inv_mul]
      apply (le_div_iff₀ hlPos).mpr
      calc
        l / 4 * l = l ^ 2 / 4 := by ring
        _ ≤ ‖k - center‖ := hDistance
    calc
      l ≤ (l / 4)^2 := by nlinarith only [mul_nonneg hlPos.le (sub_nonneg.mpr hl)]
      _ ≤ (flightFrameOffset l p k)^2 :=
        pow_le_pow_left₀ (by positivity) (hScaled.trans (le_add_of_nonneg_left zero_le_one)) 2
  have hCutLp (i : Component) : MemLp (shell.indicator (⇑(u i))) 2 volume :=
    (Lp.memLp (u i)).indicator hShellMeas.nullMeasurableSet
  let cut : Slots := fun i => (hCutLp i).toLp _
  have hCut (i : Component) : ⇑(cut i) =ᵐ[volume] shell.indicator (⇑(u i)) :=
    (hCutLp i).coeFn_toLp
  have hBound : ‖cut‖ ≤ L * (l⁻¹)^m := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL hInv)).mpr
    intro i
    let weighted (k : Space3) : ℂ := (flightFrameOffset l p k)^(2*m) • u i k
    let major : Space3 → ℝ := (l⁻¹)^m • fun k => ‖weighted k‖
    have hWeighted : MemLp weighted 2 volume := (hu i).1
    have hMajor : MemLp major 2 volume := hWeighted.norm.const_smul ((l⁻¹)^m)
    have hPoint (k : Space3) : ‖shell.indicator (⇑(u i)) k‖ ≤ major k := by
      by_cases hk : k ∈ shell
      · rw [indicator_of_mem hk]
        have hW := hOffset k hk
        have hWNonneg : 0 ≤ flightFrameOffset l p k := by unfold flightFrameOffset; positivity
        change ‖u i k‖ ≤ (l⁻¹)^m * ‖(flightFrameOffset l p k)^(2*m) • u i k‖
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hWNonneg _), pow_mul]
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
