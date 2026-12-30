import QG.Scalar.Dynamics.Einstein.Opening.OpeningUnmaskedLocal
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadDates

/-! Transfer of the small opening row comparison to the local and raw generators. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {L : ℕ → ℝ} {y : ℕ → Amp} {j : ℕ → ℕ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1

/-- An inverse-cubic comparison of the finite rows on joint core columns
gives an inverse-square comparison of graph values on the full joint column. -/
theorem opening_small_graph (Y : NewtonRows Z visible Ec δ a)
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (i : Bool)
    (hCompare : ∀ v : ℕ → movingEnergyCore Jc, JointColumn Jc L (fun n => (v n).1) →
      ∀ᶠ n in atTop, ∀ I J : Finset ℕ,
        (∀ k, k ∈ I ↔ newtonRawKeep Z.window.d i 0 k ∧ r (Z.window.d+k) ≤ (L n^10)^32) →
        (∀ k, k ∈ J ↔ newtonRawKeep Z.window.d i (j n) k ∧ r (Z.window.d+k) ≤ (L n^10)^32) →
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n).1
        let D := 2 * L n^(201/200 : ℝ)
        ‖broadNewtonSum Y D 0 false I u - broadNewtonSum Y D (j n) true J u‖ ≤ L n^(-(3 : ℝ)))
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ x z : completedHilbert.E,
        Graph (broadRawGroup Y true i (j n)).generator.operator u x ∧
        Graph (F i).generator.operator u z ∧ ‖x-z‖ ≤ (L n^2)⁻¹ := by
  obtain ⟨w, hw, hNear⟩ := broad_column_core
    (completedSectors.joint_nonnegative c.quantum zero_le_one) hL hv
  have hTop : Tendsto (fun n => L n^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : (10 : ℕ) ≠ 0)).comp hL
  filter_upwards [opening_local_graph Y hF hL hy hv (k := 10) le_rfl,
    broad_masked_row Y hL hy hv (k := 10) le_rfl, broad_joint_frame_count c hL hv hy,
    hCompare w hw, hNear (1013 : ℝ) (by norm_num), hTop.eventually (broad_newton_wide Y),
    hL.eventually_ge_atTop (5 : ℝ)] with n hLocal hMasked hCount hCompare hNear hWide hL₅
  intro u
  let U : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
  let uCore : completedHilbert.E := U (w n).1
  let D := 2 * L n^(201/200 : ℝ)
  let e := L n^(-(3 : ℝ))
  have hL₁ : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 5).trans hL₅
  have hL₀ := zero_lt_one.trans_le hL₁
  obtain ⟨I, hI, z, hz, hLocal⟩ := hLocal i
  obtain ⟨J, hJ, hMasked⟩ := hMasked (j n) i
  obtain ⟨q, hq, _⟩ := hCount
  obtain ⟨x, hx, _⟩ := (broadRawGroup Y true i (j n)).number_cut hq
  let S := broadNewtonSum Y D 0 false I
  let T := broadNewtonSum Y D (j n) true J
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hD : D ≤ 2 * (L n^10)^(201/200 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow hL₀.le _ (by norm_num)
    simpa only [pow_one] using (pow_le_pow_right₀ hL₁ (by decide : 1 ≤ (10 : ℕ)))
  have hNorm (j' : ℕ) (masked : Bool) (K : Finset ℕ)
      (hK : ∀ k ∈ K, r (Z.window.d+k) ≤ (L n^10)^32) :
      ‖broadNewtonSum Y D j' masked K‖ ≤ L n^1010 := by
    rw [show (1010 : ℕ) = 10*101 by decide, pow_mul]
    exact hWide hD₀ hD j' masked K hK
  have hU : ‖u - uCore‖ ≤ L n^(-(1013 : ℝ)) := by
    change ‖U (v n) - U (w n).1‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hNear
  have hMove (R : Op completedHilbert) (hR : ‖R‖ ≤ L n^1010) :
      ‖R u - R uCore‖ ≤ e := calc
    _ = ‖R (u - uCore)‖ := by rw [map_sub]
    _ ≤ L n^1010 * ‖u - uCore‖ := R.le_of_opNorm_le hR _
    _ ≤ L n^1010 * L n^(-(1013 : ℝ)) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by
      dsimp only [e]
      rw [← Real.rpow_natCast (L n) 1010, ← Real.rpow_add hL₀]
      norm_num
  have hCore : ‖S uCore - T uCore‖ ≤ e := hCompare I J hI hJ
  have hRows : ‖S u - T u‖ ≤ 3 * e := calc
    _ ≤ ‖S u - S uCore‖ + (‖S uCore - T uCore‖ + ‖T uCore - T u‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (S uCore) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (T uCore) _))
    _ ≤ e + (e + e) := by
      rw [norm_sub_rev (T uCore) (T u)]
      exact add_le_add (hMove S (hNorm 0 false I (fun k hk => ((hI k).mp hk).2)))
        (add_le_add hCore (hMove T (hNorm (j n) true J (fun k hk => ((hJ k).mp hk).2))))
    _ = _ := by ring
  have hRate : (L n^10)⁻¹ ≤ e := by
    dsimp only [e]
    rw [← Real.rpow_natCast (L n) 10, ← Real.rpow_neg hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hxRow : ‖x - T u‖ ≤ e := (hMasked (broadRawGroup Y true i (j n)) x hx).trans hRate
  have hzRow : ‖z - S u‖ ≤ e := hLocal.trans hRate
  refine ⟨x, z, hx, hz, ?_⟩
  calc
    _ ≤ ‖x - T u‖ + (‖T u - S u‖ + ‖S u - z‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (T u) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (S u) _))
    _ ≤ 5 * e := by
      rw [norm_sub_rev (T u) (S u), norm_sub_rev (S u) z]
      linarith only [hxRow, hzRow, hRows]
    _ ≤ L n * e := mul_le_mul_of_nonneg_right hL₅ (Real.rpow_nonneg hL₀.le _)
    _ = _ := by
      dsimp only [e]
      rw [mul_comm, ← Real.rpow_add_one hL₀.ne', show -(3 : ℝ) + 1 = -2 by norm_num,
        Real.rpow_neg hL₀.le, Real.rpow_two]

end QG.Scalar.Dynamics.Einstein
