import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearNumerator
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarScheduledSymbol
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarSmoothFit

/-! Selected inverse-shear numerators supply the finite-stage scheduled symbol. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open ScalarModel.BH (Schedule units)

open private regularEnergyPreparedScalar_action_translate
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarSmoothFit
open private regularEnergy_translate_cancel
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem regularEnergyInverseShear_recentered_action {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : 0 < L) (A : Continuation g J) (t : ℝ) (x : Space3) (z : Amp) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y := DS.translate x (dilatedEnergy L⁻¹ (prepare z))
    Energy.action units (prepare z) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y))) (prepare z)) =
      L * Energy.action units y 0 (A.solve t y) := by
  intro prepare y
  change Energy.action units (prepare z) 0 (dilatedAux L (shiftAuxFields x (A.solve t y))) = _
  have hScale := action_dilated hL units (dilatedEnergy L⁻¹ (prepare z))
    (shiftAuxFields x (A.solve t y))
  rw [dilatedEnergy_inv hL] at hScale
  have hCancel : DS.translate (-x) y = dilatedEnergy L⁻¹ (prepare z) := by
    simpa only [y, neg_neg] using regularEnergy_translate_cancel (-x) (dilatedEnergy L⁻¹ (prepare z))
  have hShift : Energy.action units (dilatedEnergy L⁻¹ (prepare z)) 0
      (shiftAuxFields x (A.solve t y)) = Energy.action units y 0 (A.solve t y) := by
    simpa only [hCancel] using regularEnergyPreparedScalar_action_translate units y (A.solve t y) x
  exact hScale.trans (congrArg (L * ·) hShift)


/-- Local registration with a fixed entrance and recentering on a neighborhood
gives smoothness of the literal inverse-shear numerator at its covered label. -/
theorem regularEnergyInverseShear_numerator_contDiffAt_of_pos {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : 0 < L) {k : ℕ} {ε : ℝ} {H : Phase → ℝ}
    (A : Continuation g J) (t : ℝ)
    (hH : ContDiffOn ℝ k H (ball 0 ε))
    (hSelected : ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
      H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y))
    (x : Space3) (F : Amp → ℝ) (p : Coeff S) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (q : Coeff S) := DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
    xNorm 6 (y p - A.y t) < ε →
    (∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y)))
        (prepare (amplitude S q)))) →
    ContDiffAt ℝ k (fun q : Coeff S =>
      F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)) p := by
  intro prepare y hp hF
  obtain ⟨hy, hCoord⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D (inv_pos.mpr hL) x
  let η (q : Coeff S) := coordinates 6 (y q) - coordinates 6 (A.y t)
  have hη : ContDiff ℝ k η := ((hCoord 6).sub contDiff_const).of_le (by simp)
  have hNorm (q : Coeff S) : phaseXTwo (η q) = xNorm 6 (y q - A.y t) := by
    unfold η phaseXTwo
    rw [← coordinates_sub (hy q 6) ((A.lift t).2.1 6),
      ← xNorm_sq (x_sub (hy q 6) ((A.lift t).2.1 6)), Real.sqrt_sq (xNorm_nonneg _ _)]
  have hp' : η p ∈ ball 0 ε := by
    rw [mem_ball, dist_zero_right, show η p = coordinates 6 (y p - A.y t) from
      (coordinates_sub (hy p 6) ((A.lift t).2.1 6)).symm]
    exact (coordinates_norm_le_xNorm (x_sub (hy p 6) ((A.lift t).2.1 6))).trans_lt hp
  have hNear : ∀ᶠ q in 𝓝 p, xNorm 6 (y q - A.y t) < ε := by
    simp_rw [← hNorm]
    exact (phaseXTwo_continuous.comp hη.continuous).continuousAt.eventually_lt_const
      ((hNorm p).trans_lt hp)
  have hFree : ContDiffAt ℝ k
      (fun q : Coeff S => regularEnergyNativeFree S (amplitude S q)) p :=
    ((regularEnergyNativeFree_coeff_price S).1.of_le (by simp)).contDiffAt
  have hAction := (contDiffAt_const (c := L)).mul
    ((hH.contDiffAt (isOpen_ball.mem_nhds hp')).comp p hη.contDiffAt)
  refine (hAction.sub hFree).congr_of_eventuallyEq ?_
  filter_upwards [hNear, hF] with q hq hFq
  have hSel : H (η q) = Energy.action units (y q) 0 (A.solve t (y q)) :=
    hSelected (y q) (hy q) hq
  have hActionEq : F (amplitude S q) = L * H (η q) := by
    rw [hSel]
    exact hFq.trans (regularEnergyInverseShear_recentered_action S D hL A t x (amplitude S q))
  exact congrArg (fun v => v - regularEnergyNativeFree S (amplitude S q)) hActionEq

theorem regularEnergyInverseShear_numerator_contDiffAt {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4) {k : ℕ} {ε : ℝ} {H : Phase → ℝ}
    (A : Continuation g J) (t : ℝ)
    (hH : ContDiffOn ℝ k H (ball 0 ε))
    (hSelected : ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
      H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y))
    (x : Space3) (F : Amp → ℝ) (p : Coeff S) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (q : Coeff S) := DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
    xNorm 6 (y p - A.y t) < ε →
    (∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y)))
        (prepare (amplitude S q)))) →
    ContDiffAt ℝ k (fun q : Coeff S =>
      F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)) p :=
  regularEnergyInverseShear_numerator_contDiffAt_of_pos S D (inv_pos.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1))
    A t hH hSelected x F p

/-- At a fixed dyad, ambient smoothness at the closed projected collar gives
finite derivative prices on that collar, including its boundary. -/
theorem regularEnergyInverseShear_numerator_collar {s : Schedule} {j : ℕ}
    (S : Stage s j) (F : Amp → ℝ) {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    (a : ℝ) (k : ℕ) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    let G := fun p : Coeff S => F (amplitude S p) - regularEnergyNativeFree S (amplitude S p)
    (∀ p ∈ cthickening (4 * a) V, ContDiffAt ℝ k G p) →
    ∃ P : ℕ → ℝ, (∀ n, 0 ≤ P n) ∧ ContDiffOn ℝ k G (thickening (4 * a) V) ∧
      ∀ n ≤ k, ∀ p ∈ cthickening (4 * a) V, ‖iteratedFDeriv ℝ n G p‖ ≤ P n := by
  intro active V G hLocal
  have hImage : IsCompact (projectCoefficients S '' U) :=
    hU.image (projectCoefficients_contDiff S 0).continuous
  have hV : IsCompact V := hImage.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono (fun _ h => h.1)) hImage.isClosed)
  have hClosed : IsCompact (cthickening (4 * a) V) := hV.cthickening
  have hPrice (n : ℕ) : ∃ P ≥ (0 : ℝ), n ≤ k →
      ∀ p ∈ cthickening (4 * a) V, ‖iteratedFDeriv ℝ n G p‖ ≤ P := by
    by_cases hn : n ≤ k
    · have hCont : ContinuousOn (fun p => ‖iteratedFDeriv ℝ n G p‖) (cthickening (4 * a) V) :=
        fun p hp => ((hLocal p hp).continuousAt_iteratedFDeriv (by exact_mod_cast hn)).continuousWithinAt.norm
      obtain ⟨D, hD⟩ := (hClosed.image_of_continuousOn hCont).bddAbove
      exact ⟨max D 0, le_max_right _ _, fun _ p hp =>
        (hD (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => (hn h).elim⟩
  choose P hP₀ hP using hPrice
  exact ⟨P, hP₀, fun p hp =>
    (hLocal p (thickening_subset_cthickening _ _ hp)).contDiffWithinAt, hP⟩

/-- The scheduled symbol obtains both numerator inputs from local selected
action charts covering the closed collar. Each neighborhood can use its
own entrance, dilation and fixed recentering translation. -/
theorem regularEnergyInverseShear_scheduled_symbol {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    {ι : Type*} {shape : ι → ScalarModel.BH.Shape} {gap : ι → ℝ}
    {geo : ∀ i, ScalarModel.BH.Geometry (shape i) (gap i)}
    (A : ∀ i, Continuation (geo i) J) (t : ι → ℝ) (k : ℕ) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧
      ∀ (F : Amp → ℝ) {U : Set (MeshSpace S.modes)}, IsCompact U →
      ∀ {a b d C : ℝ}, 0 < a → 0 < b → 0 < d → 0 ≤ C →
      ∀ (M : ℕ → ℝ), (∀ n, 0 ≤ M n) →
      let E := regularEnergyNativeFree S
      let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
      let V := closure (projectCoefficients S '' active)
      let I := thickening (4 * a) V
      let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      (∀ p ∈ cthickening (4 * a) V, ∃ (i : ι) (L : ℝ) (x : Space3),
        L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 ∧
        xNorm 6 (DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S p))) -
          (A i).y (t i)) < ε i ∧
        ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
          (dilatedSolve L (fun Y => shiftAuxFields x ((A i).solve (t i) (DS.translate x Y)))
            (prepare (amplitude S q)))) →
      (∀ p ∈ I, d ≤ aperture S p) →
      (∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ I, ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ C ^ n) →
      (∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
      ∃ (P : ℕ → ℝ) (B : MeshSpace S.modes → ℝ), (∀ n, 0 ≤ P n) ∧
        ContDiff ℝ k B ∧ HasCompactSupport B ∧
        (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ regularHeatScheduled_profilePrice S
          (regularHeatScheduled_meshOrderPrice S.modes.d a) (regularHeatScheduled_meshOrderPrice S.modes.d b)
          M (regularHeatScheduledQuotientPrice d C P) n) ∧
        (∀ w ∈ U, B w = Q (amplitude S (projectCoefficients S w))) ∧
        (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) ∧
        ∀ z : Amp, (∀ y : Space3,
          S.edge < probePower S.probe (S.project (DS.translate y z)) →
          label S.modes (DS.translate y z) ∈ U) →
          E z + (∫ y : Space3, regularEnergyProbePower S.probe (DS.translate y z) ^ 2 *
            B (label S.modes (DS.translate y z))) = regularNativeEnergySymbol S.probe E Q S.project z := by
  choose ε hε H hH hSelected using fun i => regularEnergySelectedAction_phase (k := k) (A i) (t i)
  refine ⟨ε, hε, ?_⟩
  intro F U hU a b d C ha hb hd hC M hM₀ E active V I Q prepare hCover hFloor hA hM
  obtain ⟨P, hP₀, hG, hP⟩ := regularEnergyInverseShear_numerator_collar S F hU a k
    (fun p hp => by
      obtain ⟨i, L, x, hL, hNear, hMatch⟩ := hCover p hp
      exact regularEnergyInverseShear_numerator_contDiffAt S D hL (A i) (t i)
        (hH i) (hSelected i) x F p hNear hMatch)
  obtain ⟨B, hB⟩ := regularEnergyPreparedScalar_scheduled_symbol S F hU ha hb hd hC
    k M P hM₀ hP₀ hG hFloor hA (fun n hn p hp =>
      hP n hn p (thickening_subset_cthickening _ _ hp)) hM
  exact ⟨P, B, hP₀, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩

end QG.Scalar.Fields
