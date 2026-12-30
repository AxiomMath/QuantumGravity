import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarNumerator
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarAperture

/-! The order-three extension on a single dyad at all covered projected centres. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture
open ScalarModel.BH (Schedule units)
open private compactScale_pos from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private fixedAnnulusRate_nonneg from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

theorem nativeCollar_energy_dist (S : Stage s j) (q p : NativeCollarEnergySpace S) :
    xNorm 0 (toEnergy units (amplitude S (nativeCollarDecode S q) -
      amplitude S (nativeCollarDecode S p))) = dist q p := by
  have hSub (u v : Coeff S) : amplitude S (u - v) = amplitude S u - amplitude S v := by
    simp only [NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hDecode (u : NativeCollarEnergySpace S) :
      nativeCollarEnergyCoordinates S (nativeCollarDecode S u) = u :=
    (nativeCollarEnergyCoordinates S).apply_symm_apply u
  rw [← hSub, ← nativeCollarEnergyCoordinates_norm, map_sub, dist_eq_norm]
  simp only [hDecode]

/-- Uniform admission data of the two actual projected translated paths at
one dyad. The reference entrance, aperture floor and support all have a
strict positive energy margin. -/
def NativeCollarAdmitted {J : ℝ} (a : QG.Canonical.BH.Pair J) (n : ℕ)
    (S : Stage s j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (H ε α d R M : ℝ) (p : NativeCollarEnergySpace S) : Prop :=
  ‖p‖ ≤ M - 1 ∧
    (∃ i, ∃ t : regularEnergyActivationDates a n i, ∃ (L : ℝ) (x : Space3), L⁻¹ ∈ Icc H⁻¹ H ∧
      xNorm 6 (nativeCollarPrepared S D L x (nativeCollarDecode S p) -
        (a.ref i).evolution.y t) < ε / 4) ∧
    ∀ q : NativeCollarEnergySpace S, dist q p < α / 2 →
      d ≤ aperture S (nativeCollarDecode S q) ∧ Function.support
        (weight S.probe S.cutoff (amplitude S (nativeCollarDecode S q))) ⊆ closedBall 0 R

def nativeCollarWidth {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (s : Schedule) (j : ℕ) (H ε α M : ℝ) : ℝ :=
  min (1 / 8) (min (α / 8) (ε / (16 * (1 + nativeCollarPreparationPrice D s j H M))))

def nativeCollarApertureBase (S : Stage s j) (Ca R : ℝ) : ℝ :=
  max 1 (nativeCollarProbePrice S) * max 1 (Ca * volume.real (closedBall (0 : Space3) R))

def nativeCollarStagePrice (S : Stage s j) {lo hi : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (H ε C α d R M Ca Cm : ℝ) (m : ℕ) : ℝ :=
  regularHeatCutoffExtensionBound
    (regularHeatScheduled_meshOrderPrice (S.modes.d) (nativeCollarWidth D s j H ε α M))
    (regularHeatCutoffExtensionBound (fun l => Cm * (nativeCollarProbePrice S) ^ l)
      (regularHeatScheduledQuotientPrice d (nativeCollarApertureBase S Ca R)
        (nativeCollarNumeratorPrice D s j H C M))) m

/-- On the admitted projected centres, the compact energy extension has
the full germ of the already selected quotient and keeps the original
inactive jets zero. The spatial integral uses the original Lebesgue
measure and a common support bound on the energy collar. -/
theorem nativeCollar_stage_extension {J : ℝ} (a : QG.Canonical.BH.Pair J) (n : ℕ)
    (S : Stage s j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo)
    (F : Amp → ℝ) {H ε C α d R M Ca Cm : ℝ}
    (hPhase : NativeCollarPhaseCover a n H ε C S D F)
    (hH : 1 ≤ H) (hε : 0 < ε) (hC : 0 ≤ C) (hα : 0 < α) (hd : 0 < d) (hM : 2 ≤ M)
    (hCa : 0 ≤ Ca) (hCm : 0 ≤ Cm)
    (hCutoff : ∀ m, 1 ≤ m → m ≤ 3 → ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ m (S.cutoff ∘ nativeCollarProbePower) u‖ ≤ Ca)
    (hMultiplier : ∀ m ≤ 3, ∀ u : Fin S.count → ℂ, ‖u‖ ≤ nativeCollarProbePrice S * M →
      ‖iteratedFDeriv ℝ m (fun v => S.cutoff (nativeCollarProbePower v) /
        (nativeCollarProbePower v) ^ 2) u‖ ≤ Cm)
    {U : Set (NativeCollarEnergySpace S)}
    (hU : ∀ p ∈ U, NativeCollarAdmitted a n S D H ε α d R M p) :
    ∃ B : NativeCollarEnergySpace S → ℝ, ContDiff ℝ 3 B ∧ HasCompactSupport B ∧
      tsupport B ⊆ closedBall 0 M ∧
      (∀ p ∈ U, B =ᶠ[𝓝 p] fun q => regularEnergyLocalQuotient S.probe S.cutoff F
        (regularEnergyNativeFree S) (amplitude S (nativeCollarDecode S q))) ∧
      (∀ m ≤ 3, ∀ p, nativeCollarPower S p ≤ S.edge → iteratedFDeriv ℝ m B p = 0) ∧
      ∀ m ≤ 3, ∀ p, ‖iteratedFDeriv ℝ m B p‖ ≤ nativeCollarStagePrice S D H ε C α d R M Ca Cm m := by
  let K := closure U
  let w := nativeCollarWidth D s j H ε α M
  let I := thickening (4 * w) K
  let Q := nativeCollarPreparationPrice D s j H M
  have hQ : 0 ≤ Q := by
    unfold Q nativeCollarPreparationPrice nativeCollarEnergyWeight
    positivity [fixedAnnulusRate_nonneg D 6, zero_le_one.trans hH, show 0 ≤ M by linarith]
  have hw : 0 < w := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hw₁ : 4 * w ≤ 1 / 2 := by
    have h : w ≤ 1 / 8 := min_le_left _ _
    linarith
  have hwα : 4 * w ≤ α / 2 := by
    have h : w ≤ α / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hwε : Q * (4 * w) ≤ ε / 4 := by
    have h : w ≤ ε / (16 * (1 + Q)) := (min_le_right _ _).trans (min_le_right _ _)
    have hp : 0 < 16 * (1 + Q) := by positivity
    have h' := (le_div_iff₀ hp).mp h
    nlinarith only [h', hw.le]
  have hClosed : K ⊆ closedBall 0 (M - 1) :=
    closure_minimal (fun p hp => mem_closedBall_zero_iff.mpr (hU p hp).1) isClosed_closedBall
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hClosed
  have hNear (q : NativeCollarEnergySpace S) (hq : q ∈ I) :
      ∃ p ∈ U, dist q p < 4 * w ∧ ‖q‖ ≤ M := by
    rw [show I = thickening (4 * w) U from thickening_closure] at hq
    obtain ⟨p, hp, hD⟩ := mem_thickening_iff.mp hq
    refine ⟨p, hp, hD, le_of_lt ?_⟩
    calc
      ‖q‖ ≤ dist q p + ‖p‖ := by simpa only [sub_add_cancel, dist_eq_norm] using norm_add_le (q - p) p
      _ < 4 * w + (M - 1) := add_lt_add_of_lt_of_le hD (hU p hp).1
      _ ≤ M := by linarith
  have hAp (q : NativeCollarEnergySpace S) (hq : q ∈ I) :=
    let ⟨p, hp, hDist, _⟩ := hNear q hq
    (hU p hp).2.2 q (hDist.trans_le hwα)
  let G (q : NativeCollarEnergySpace S) := F (amplitude S (nativeCollarDecode S q)) -
    regularEnergyNativeFree S (amplitude S (nativeCollarDecode S q))
  have hG (q : NativeCollarEnergySpace S) (hq : q ∈ I) : ContDiffAt ℝ 3 G q ∧
      ∀ m ≤ 3, ‖iteratedFDeriv ℝ m G q‖ ≤ nativeCollarNumeratorPrice D s j H C M m := by
    obtain ⟨p, hp, hDist, hMq⟩ := hNear q hq
    obtain ⟨hMp, ⟨i, t, L, x, hL, hDate⟩, _⟩ := hU p hp
    have hDp : nativeCollarEnergyCoordinates S (nativeCollarDecode S p) = p :=
      (nativeCollarEnergyCoordinates S).apply_symm_apply p
    have hDq : nativeCollarEnergyCoordinates S (nativeCollarDecode S q) = q :=
      (nativeCollarEnergyCoordinates S).apply_symm_apply q
    obtain ⟨hX, hNorm⟩ := nativeCollar_preparation_difference S (M := M) D hlo hH hL x
      (nativeCollarDecode S q) (nativeCollarDecode S p)
      (by simpa only [hDq] using hMq) (by rw [hDp]; linarith only [hMp])
    rw [hDq, hDp, ← dist_eq_norm] at hNorm
    have hBound := hNorm.trans ((mul_le_mul_of_nonneg_left hDist.le hQ).trans hwε)
    let y := nativeCollarPrepared S D L x
    let y₀ := (a.ref i).evolution.y t
    obtain ⟨hY, _⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D
      (compactScale_pos hH hL) (-(L⁻¹ • x))
    have hEnt : xNorm 6 (y (nativeCollarDecode S q) - y₀) < ε := by
      have he : y (nativeCollarDecode S q) - y₀ =
          (y (nativeCollarDecode S q) - y (nativeCollarDecode S p)) +
          (y (nativeCollarDecode S p) - y₀) := by abel
      rw [he]
      calc
        _ ≤ xNorm 6 (y (nativeCollarDecode S q) - y (nativeCollarDecode S p)) +
            xNorm 6 (y (nativeCollarDecode S p) - y₀) :=
          xNorm_add_le hX (x_sub (hY _ 6) (((a.ref i).evolution.lift t).2.1 6))
        _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hBound hDate
        _ ≤ ε := by linarith only [hε]
    exact nativeCollar_numerator_jets a n S D hlo F hPhase hM hH q hMq i t x hL hEnt
  have hIso : IsOpen I := isOpen_thickening
  let A := nativeCollarApertureBase S Ca R
  have hA : 0 ≤ A := by unfold A nativeCollarApertureBase; positivity
  have hAjet (m : ℕ) (hm : 1 ≤ m) (hm₃ : m ≤ 3) (q : NativeCollarEnergySpace S) (hq : q ∈ I) :
      ‖iteratedFDeriv ℝ m (aperture S ∘ nativeCollarDecode S) q‖ ≤ A ^ m := by
    have h := nativeCollar_aperture_derivative S hIso (fun q hq => (hAp q hq).2) m hCa (hCutoff m hm hm₃) q hq
    refine h.trans ?_
    have hV : 0 ≤ Ca * volume.real (closedBall (0 : Space3) R) := by positivity
    have hK₀ := nativeCollarProbePrice_nonneg S
    unfold A nativeCollarApertureBase
    rw [mul_pow]
    calc
      _ = nativeCollarProbePrice S ^ m * (Ca * volume.real (closedBall (0 : Space3) R)) := by ring
      _ ≤ (max 1 (nativeCollarProbePrice S)) ^ m * (max 1 (Ca * volume.real (closedBall (0 : Space3) R))) ^ m :=
        mul_le_mul (pow_le_pow_left₀ hK₀ (le_max_right _ _) m)
          ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))) hV (by positivity)
  let P := nativeCollarNumeratorPrice D s j H C M
  have hP (m : ℕ) : 0 ≤ P m := by
    unfold P nativeCollarNumeratorPrice nativeCollarActionBase
    positivity [zero_le_one.trans hH]
  let N (m : ℕ) := Cm * (nativeCollarProbePrice S) ^ m
  have hN (m : ℕ) : 0 ≤ N m := mul_nonneg hCm (pow_nonneg (nativeCollarProbePrice_nonneg S) _)
  obtain ⟨B, hB, hBc, hBs, hBg, hBz, hBj⟩ :=
    nativeCollar_quotient_extension S F hK hw hd hA N P hN hP
      (fun q hq => (hG q hq).1.contDiffWithinAt) (fun q hq => (hAp q hq).1) hAjet
      (fun m hm q hq => (hG q hq).2 m hm)
      (fun m hm q hq => nativeCollar_multiplier_derivative S m hCm (hMultiplier m hm) q
        ((hNear q hq).choose_spec.2.2))
  refine ⟨B, hB, hBc, ?_, fun p hp => hBg p (subset_closure hp), hBz, ?_⟩
  · intro p hp
    have hpI : p ∈ I := cthickening_subset_thickening' (by positivity) (by linarith [hw]) K (hBs hp)
    exact mem_closedBall_zero_iff.mpr ((hNear p hpI).choose_spec.2.2)
  · intro m hm p
    simpa only [nativeCollarStagePrice, nativeCollarEnergyCoordinates_rank] using hBj m hm p

end QG.Scalar.Fields
