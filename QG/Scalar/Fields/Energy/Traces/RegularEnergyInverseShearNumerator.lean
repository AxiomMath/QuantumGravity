import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarScheduledFree
import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Geometry.CalibrationNative.NativeMeshInputSymbol

/-! The full inverse-shear energy numerator on already projected coefficients. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture
open ScalarModel.BH (Schedule units)

open private taperedDilatedEnergy taperedDilatedEnergy_bound taperedDilatedEnergy_congr
  regularEnergyTaperedConfiguration regularEnergyModes_shift_contDiff
  regularEnergyModes_linear_contDiff regularEnergyAnnularRiesz_contDiff
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws
open private regularEnergyLowerPhase regularEnergyLowerPhase_apply
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAction
open private translateMap translateMap_coordinates from QG.Scalar.Geometry.Flow.LinearizedAxis

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- The coefficient argument has already passed through the mesh matrix.
The full annular shift acts on the reconstructed amplitude exactly once. -/
theorem regularEnergyAnnularInverse_coeff_coordinates_of_pos {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : 0 < L) (x : Space3) :
    let y (p : Coeff S) := DS.translate x (dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S p)))
    (∀ p, SmoothEnergy (y p)) ∧ ∀ m : ℕ, ContDiff ℝ ∞ (fun p => coordinates m (y p)) := by
  intro y
  let T := taperedDilatedEnergy S L
  let G (m : ℕ) := regularEnergyTaperedConfiguration S hL m
  let e : Coeff S →L[ℝ] EuclideanSpace ℂ (Fin S.modes.d) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ
  let z (p : Coeff S) :=
    dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S p))
  have hz (p : Coeff S) : SmoothEnergy (z p) :=
    regularEnergyAnnularInverse_smoothEnergy_of_pos S D hL (amplitude_valid S p)
  refine ⟨fun p => smoothEnergy_translate (hz p) x, fun m => ?_⟩
  obtain ⟨_, _, H⟩ := taperedDilatedEnergy_bound S hL m
  have hEq (p : Coeff S) : coordinates m (z p) =
      coordinates m (T (S.modes.vector (e p))) -
        G m (regularEnergyAnnularRiesz D (shift (S.modes.vector (e p)))
          (shift (S.modes.vector (e p)))) := by
    have ha : S.modes.vector (e p) = amplitude S p := rfl
    have hs := regularEnergyAnnularShift_valid D (amplitude S p)
    change coordinates m (T (regularEnergyAnnularInverse D (amplitude S p))) = _
    rw [ha, regularEnergyAnnularInverse, map_sub, coordinates_sub (H (amplitude_valid S p)).1 (H hs).1]
    congr 1
    exact tangent_coordinates_congr m
      (taperedDilatedEnergy_congr S hL (regularEnergyAnnularShift_rep D (amplitude S p)))
  have hS := (regularEnergyModes_shift_contDiff S.modes).comp e.contDiff
  have hR : ContDiff ℝ ∞ (fun p : Coeff S =>
      regularEnergyAnnularRiesz D (shift (S.modes.vector (e p))) (shift (S.modes.vector (e p)))) :=
    (regularEnergyAnnularRiesz_contDiff (E := ↥realFrameSpace) D.form (3 / units.hbar)).comp hS
  have hZ : ContDiff ℝ ∞ (fun p => coordinates m (z p)) := by
    simp_rw [hEq]
    exact ((regularEnergyModes_linear_contDiff S hL m S.modes).comp e.contDiff).sub
      ((G m).contDiff.comp hR)
  change ContDiff ℝ ∞ (fun p => coordinates m (DS.translate x (z p)))
  have hTranslate (p : Coeff S) := translateMap_coordinates x (hz p m)
  simp_rw [← hTranslate]
  exact (translateMap x).contDiff.comp hZ

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected zero-source action is a smooth function of the full order-six
coordinates on a free aperture. The mixed graph supplies the auxiliary
increment for each smooth physical endpoint, including the TT directions. -/
theorem regularEnergySelectedAction_phase {k : ℕ}
    (A : Continuation g J) (t : ℝ) :
    ∃ ε > (0 : ℝ), ∃ H : Phase → ℝ, ContDiffOn ℝ k H (ball 0 ε) ∧
      ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
        H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y) := by
  obtain ⟨I, _, _, hI, _, _, _, d, hd, _, _, _, ⟨B, hBranch⟩, _⟩ :=
    A.moves {t} isCompact_singleton
  obtain ⟨_, _, C, hC⟩ := A.stationary {t} isCompact_singleton 6
  have hChart := hBranch t (hI (mem_singleton t))
  have hInv := (hC t (mem_singleton t)).2.2.1
  obtain ⟨e, he, lo, hi, hlo, hhi, lift, hLift, hSelected⟩ :=
    regularEnergySelectedPhaseSixGraph A t hInv (k + 1) (Nat.succ_ne_zero k)
  obtain ⟨r, hr, L, hGraph⟩ := continuation_selected_mixed_compact A (K := {t}) isCompact_singleton k
  obtain ⟨Z, _, _, _, _, hZ⟩ := hGraph ⟨t, mem_singleton t⟩
  obtain ⟨F, hF, hF_eq⟩ := phaseAction_smooth_on_det_range units hlo hhi k
  let ε := min (min d r) (e / ((L : ℝ) + 1))
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := lt_min (lt_min hd hr) (div_pos he hL)
  have heε : ε ≤ e := (min_le_right _ _).trans (div_le_self he.le (by linarith [L.coe_nonneg]))
  let H (p : Phase) := F (regularEnergyLowerPhase (coordinates 6 (A.y t) + p), lift p)
  refine ⟨ε, hε, H, ?_, fun y hy hNear => ?_⟩
  · exact hF.comp_contDiffOn (((regularEnergyLowerPhase.contDiff.comp
      (contDiff_const.add contDiff_id)).contDiffOn).prodMk
      (((hLift.mono (ball_subset_ball heε)).of_le (by simp))))
  · let p := coordinates 6 y - coordinates 6 (A.y t)
    have hDiff : X 6 (y - A.y t) := x_sub (hy 6) ((A.lift t).2.1 6)
    have hp : p ∈ ball 0 e := by
      rw [mem_ball, dist_zero_right, show p = coordinates 6 (y - A.y t) from
        (coordinates_sub (hy 6) ((A.lift t).2.1 6)).symm]
      exact (coordinates_norm_le_xNorm hDiff).trans_lt (hNear.trans_le heε)
    have hpEq : coordinates 6 (A.y t) + p = coordinates 6 y := by dsimp [p]; abel
    obtain ⟨hZEq, _, hZNorm⟩ := hZ y hy
      (hNear.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hZe : Z p ∈ ball 0 e := by
      rw [mem_ball, dist_zero_right]
      apply hZNorm.trans_lt
      calc
        (L : ℝ) * xNorm 6 (y - A.y t) ≤ ((L : ℝ) + 1) * xNorm 6 (y - A.y t) :=
          mul_le_mul_of_nonneg_right (by linarith) (xNorm_nonneg _ _)
        _ < e := by
          rw [mul_comm]
          exact (lt_div_iff₀ hL).mp (hNear.trans_le (min_le_right _ _))
    obtain ⟨hs, ha, hDet⟩ := hSelected y p hp hy hpEq hChart
      (hNear.trans_le ((min_le_left _ _).trans (min_le_left _ _))) ⟨Z p, hZe, hZEq.symm⟩
    let u := lift p
    have hs' : Energy.Stationary units y 0 (realizeAux u) := ha.symm ▸ hs
    change F (regularEnergyLowerPhase (coordinates 6 (A.y t) + p), u) = _
    rw [hpEq, regularEnergyLowerPhase_apply hy, hF_eq y u hy
      (Energy.regularPoint_of_stationary hs' hy) hs'.defined hDet, ha]

theorem regularEnergyAnnularInverse_coeff_coordinates {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) (x : Space3) :
    let y (p : Coeff S) := DS.translate x (dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S p)))
    (∀ p, SmoothEnergy (y p)) ∧ ∀ m : ℕ, ContDiff ℝ ∞ (fun p => coordinates m (y p)) :=
  regularEnergyAnnularInverse_coeff_coordinates_of_pos S D ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1) x

end QG.Scalar.Fields
