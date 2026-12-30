import QG.Scalar.Measurements.Stations.Writing.StationGrazingAxis
import QG.Scalar.Measurements.Stations.Writing.StationWeylCutAxis
import QG.Scalar.Measurements.Stations.Writing.StationCountReached

/-! Weyl commutators on the returned self-adjoint grazing cut. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition
open QG.Canonical.StationFlags QG.Scalar.Fields
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {T : OscFrame w ι} {g : AxisIndex ι → Amp} {U : Unitary x.H x.H}
  {P A : Op x.H} {K : ℝ}

open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

theorem stationGrazingCutAxis
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hg : ∀ j, Amplitude (g j))
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    (hA : IsSelfAdjoint A) (he : P * A = A)
    (j : AxisIndex ι) (t : ℝ) (v : x.H.E) :
    let W := (originalSectors x).displacement (t • g j)
    ‖W (pullOp U A v) - pullOp U A (W v)‖ ≤
      4*((⌊K⌋₊:ℝ)+1)^2 * ‖A‖ * |t| * ‖v‖ := by
  intro W
  let V := w.W (t • axis T j)
  let L := unitaryOp V
  let C := (2 * ((⌊K⌋₊ : ℝ) + 1)^2 * |t|) * ‖A‖
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hOut (y : x.H.E) : ‖V (A y) - A y‖ ≤ C * ‖y‖ := by
    have hy : P (A y) = A y := DFunLike.congr_fun he y
    have hAxis := stationGrazingAxis T P hP j t (A y)
    rw [hy] at hAxis
    calc
      _ ≤ (2 * ((⌊K⌋₊ : ℝ) + 1)^2 * |t|) * ‖A y‖ := hAxis
      _ ≤ (2 * ((⌊K⌋₊ : ℝ) + 1)^2 * |t|) * (‖A‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm y) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hInv (y : x.H.E) : ‖L.adjoint y - y‖ = ‖V y - y‖ := by
    rw [show L.adjoint = unitaryOp V.symm from V.adjoint_eq_symm]
    change ‖V.symm y - y‖ = ‖V y - y‖
    rw [← V.norm_map (V.symm y - y), map_sub, V.apply_symm_apply, norm_sub_rev]
  have hIn : ‖A * (L - 1)‖ ≤ C := by
    rw [← ContinuousLinearMap.adjoint.norm_map (A * (L - 1))]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
    change ‖(star (A * (L - 1))) y‖ ≤ _
    rw [star_mul, star_sub, star_one]
    change ‖(L.adjoint - 1) (A.adjoint y)‖ ≤ _
    rw [show A.adjoint = A from hA.star_eq, sub_apply, one_apply_eq_self, hInv]
    exact hOut y
  have hPhysical (y : x.H.E) : ‖V (A y) - A (V y)‖ ≤ C * ‖y‖ + C * ‖y‖ := by
    have hDiff : V (A y) - A (V y) = (V (A y) - A y) - (A * (L - 1)) y := by
      change L (A y) - A (L y) = (L (A y) - A y) - (A * (L - 1)) y
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
      abel
    rw [hDiff]
    exact (norm_sub_le _ _).trans (add_le_add (hOut y)
      (((A * (L - 1)).le_opNorm y).trans (mul_le_mul_of_nonneg_right hIn (norm_nonneg y))))
  have hWeyl : x.F.D (t • g j) = W := physicalWeyl_eq x.F (line_valid (hg j) t)
  have hTransport (y : x.H.E) : V (U y) = U (W y) := by
    simpa only [hWeyl] using hU j t y
  have hPull (y : x.H.E) : U (pullOp U A y) = A (U y) := by
    change U (U.symm (A (U y))) = A (U y)
    rw [U.apply_symm_apply]
  rw [← U.norm_map (W (pullOp U A v) - pullOp U A (W v)), map_sub,
    ← hTransport (pullOp U A v), hPull v, hPull (W v), ← hTransport v]
  calc
    _ ≤ C * ‖U v‖ + C * ‖U v‖ := hPhysical (U v)
    _ = _ := by
      rw [U.norm_map]
      dsimp only [C]
      ring

end QG.Scalar.Measurements.Stations
