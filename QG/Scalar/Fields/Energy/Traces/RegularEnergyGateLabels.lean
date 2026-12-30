import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoverage
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
import QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice

/-! The fixed-dyad translated label closure and its active coefficient
charts on the fitted energy gate. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r units)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
open private nativeRadialMeshWindowMode_zero_of_small from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTT
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private amplitude_congr xWeight_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

set_option maxHeartbeats 950000

/-- The finitely many original scalar and TT windows share a strictly
positive lower frequency at each fixed dyad. Every orthonormal mode is
a finite linear combination of these windows. -/
theorem regularEnergyGate_mesh_frequency_floor (s : Schedule) (j : ℕ) :
    ∃ b > (0 : ℝ), ∀ q (k : Space3), ‖k‖ < b →
      (nativeRadialMeshSpeciesCoordinates s j).modes.b q k = 0 := by
  classical
  let W := nativeRadialMeshWindows s j
  let C := nativeRadialMeshSpeciesCoordinates s j
  let f (q : Fin W.count) := radialMeshRadius (W.left q)
  have hFloor : ∃ b > (0 : ℝ), ∀ q, b ≤ f q := by
    by_cases h : (Finset.univ : Finset (Fin W.count)).Nonempty
    · exact ⟨Finset.univ.inf' h f, (Finset.lt_inf'_iff h).2
        (fun q _ => radialMeshRadius_pos (W.left q)), fun q => Finset.inf'_le f (Finset.mem_univ q)⟩
    · exact ⟨1, one_pos, fun q => (h ⟨q, Finset.mem_univ q⟩).elim⟩
  obtain ⟨b, hb, hLow⟩ := hFloor
  refine ⟨b, hb, fun q k hk => ?_⟩
  obtain ⟨c, hc⟩ := C.basisCombination q
  change C.modes.b q k = 0
  rw [hc, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  suffices hZero : Sum.elim W.mode (nativeRadialMeshTTMode (s := s) (j := j)) l k = 0 by
    change c l • (Sum.elim W.mode (nativeRadialMeshTTMode (s := s) (j := j)) l k) = 0
    rw [hZero, smul_zero]
  cases l with
  | inl l => exact nativeRadialMeshWindowMode_zero_of_small l (hk.trans_le (hLow l.1))
  | inr l =>
    change nativeRadialMeshTTMode l k = 0
    ext i
    simp [nativeRadialMeshTTMode, nativeRadialMeshWindowMode_zero_of_small
      l.1 (hk.trans_le (hLow l.1.1))]

private theorem gateMesh_label_energy_bound (P : DS.Modes) {b : ℝ} (hb : 0 < b)
    (hOff : ∀ q (k : Space3), ‖k‖ < b → P.b q k = 0) :
    ∀ {z : Amp}, X 0 (toEnergy units z) → ∀ x : Space3,
      ‖label P (DS.translate x z)‖ ≤ (Real.sqrt (units.hbar * b))⁻¹ * xNorm 0 (toEnergy units z) := by
  intro z hz x
  let U := {k : Space3 | b ≤ ‖k‖}
  let w := U.indicator (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
  let C := (Real.sqrt (units.hbar * b))⁻¹
  let v := DS.translate x z
  let u := weightedAmp (toEnergy units v) w
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw : Measurable w :=
    (by fun_prop : Measurable (fun k : Space3 => (Real.sqrt (units.hbar * ‖k‖))⁻¹)).indicator
      (measurableSet_le measurable_const measurable_norm)
  have hBound (k : Space3) : |w k| ≤ C := by
    by_cases hk : k ∈ U
    · rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _,
        abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos units.quantum hb))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le))
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hC
  have hv : X 0 (toEnergy units v) := by
    dsimp only [v]
    rw [energy_translate]
    exact X_translate hz x
  obtain ⟨hu, hNorm⟩ := weighted_amplitude_of_X hv hw (by
    intro k
    simpa only [pow_zero, mul_one] using hBound k)
  have hEq : label P v = label P u := by
    ext i
    change pairAmp (P.b i) v = pairAmp (P.b i) u
    apply integral_congr_ae
    filter_upwards [toAmp_toEnergy units v] with k hkInv
    by_cases hk : k ∈ U
    · have h₀ : u k = v k := by
        change w k • toEnergy units v k = v k
        rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _]
        exact hkInv
      simp only [h₀]
    · simp [hOff i k (lt_of_not_ge hk)]
  change ‖label P v‖ ≤ C * xNorm 0 (toEnergy units z)
  rw [hEq]
  refine (label_norm_le P hu).trans (hNorm.trans_eq ?_)
  dsimp only [v]
  rw [energy_translate, xNorm_translate]

/-- Every translate of each original admissible native label, before
projection. The index can retain the radius, date and branch of a label. -/
def regularEnergyGateRawLabels {s : Schedule} {j : ℕ} (S : Stage s j)
    {Γ : Type*} (z : Γ → Amp) : Set (MeshSpace S.modes) :=
  {w | ∃ (γ : Γ) (x : Space3), w = label S.modes (DS.translate x (z γ))}

/-- The canonical pre-projection label closure is compact from a
fixed-dyad full energy cap. The radius may depend on the dyad without any
asymptotic bound, and the translations range over all of physical space. -/
theorem regularEnergyGate_labels_compact {s : Schedule} {j : ℕ} (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    {Γ : Type*} (z : Γ → Amp) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ γ, X 0 (toEnergy units (z γ)))
    (hNorm : ∀ γ, xNorm 0 (toEnergy units (z γ)) ≤ M) :
    ∃ Q ≥ (0 : ℝ), IsCompact (closure (regularEnergyGateRawLabels S z)) ∧
      ∀ w ∈ closure (regularEnergyGateRawLabels S z), ‖w‖ ≤ Q := by
  obtain ⟨b, hb, hOff⟩ := regularEnergyGate_mesh_frequency_floor s j
  let C := (Real.sqrt (units.hbar * b))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLabel (γ : Γ) (x : Space3) :=
    gateMesh_label_energy_bound S.modes hb (by rw [hModes]; exact hOff) (hX γ) x
  have hBound : closure (regularEnergyGateRawLabels S z) ⊆ closedBall (0 : MeshSpace S.modes) (C * M) := by
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨γ, x, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((hLabel γ x).trans
      (mul_le_mul_of_nonneg_left (hNorm γ) hC))
  exact ⟨C * M, mul_nonneg hC hM, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hBound,
    fun w hw => mem_closedBall_zero_iff.mp (hBound hw)⟩

/-- The fixed positive scale bound transfers an undilated order-zero
energy cap to the original native Fourier energy on either path. -/
theorem regularEnergyGate_native_X₀_cap {R H M : ℝ} (hR : 0 < R) (j : ℕ)
    (hH : R / r j ≤ H) {y : Amp} (hy : X 0 y) (hNorm : xNorm 0 y ≤ M) :
    X 0 (toEnergy units (native R j y)) ∧
      xNorm 0 (toEnergy units (native R j y)) ≤ Real.sqrt H * M := by
  have hL : 0 < R / r j := div_pos hR (by unfold r; positivity)
  have hAE : toEnergy units (native R j y) =ᵐ[volume] dilatedEnergy (R / r j) y :=
    (toEnergy_native_ae hR j y).trans
      (EventuallyEq.of_eq (dilatedEnergy_eq_weighted hL y).symm)
  obtain ⟨hX, hBound⟩ := dilatedEnergy_X_of_pos hL hy
  refine ⟨(amplitude_congr (xWeight_congr hAE)).mpr hX, ?_⟩
  rw [xNorm_congr hAE]
  simp only [pow_zero, mul_one] at hBound
  exact hBound.trans (mul_le_mul (Real.sqrt_le_sqrt hH) hNorm (xNorm_nonneg _ _) (Real.sqrt_nonneg _))

/-- Restrict to the literal strict probe gate and close the projected
active labels in coefficient space. -/
def regularEnergyGateProjectedClosure {s : Schedule} {j : ℕ} (S : Stage s j)
    {Γ : Type*} (z : Γ → Amp) : Set (Coeff S) :=
  closure (projectCoefficients S '' {w ∈ closure (regularEnergyGateRawLabels S z) |
    S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})

/-- The active projected closure is a closed subset of the continuous
image of the compact raw label closure. -/
theorem regularEnergyGate_projectedClosure_compact {s : Schedule} {j : ℕ} (S : Stage s j)
    {Γ : Type*} (z : Γ → Amp) (hU : IsCompact (closure (regularEnergyGateRawLabels S z))) :
    IsCompact (regularEnergyGateProjectedClosure S z) := by
  have hK := hU.image (projectCoefficients_contDiff S 0).continuous
  apply hK.of_isClosed_subset isClosed_closure
  exact closure_minimal (image_mono (fun _ hw => hw.1)) hK.isClosed

/-- Every point in the closed four-width collar is in an open six-width
chart around a raw projected label. The retained label index and
translation are original witnesses, and the latter lies in the paid
spatial strip. -/
theorem regularEnergyGate_active_collar_charts {s : Schedule} {j : ℕ} (S : Stage s j)
    {Γ : Type*} (z : Γ → Amp) {H σ : ℝ} (hσ : 0 < σ)
    (hStrip : ∀ γ x, S.edge < probePower S.probe (S.project (DS.translate x (z γ))) →
      x ∈ closedBall (0 : Space3) H)
    (P : Γ → Space3 → Coeff S → Prop)
    (hChart : ∀ γ x, x ∈ closedBall (0 : Space3) H → ∀ p : Coeff S,
      dist p (projectCoefficients S (label S.modes (DS.translate x (z γ)))) ≤ 6 * σ → P γ x p) :
    ∀ p ∈ cthickening (4 * σ) (regularEnergyGateProjectedClosure S z),
    ∃ (γ : Γ) (x : Space3), x ∈ closedBall (0 : Space3) H ∧
      let q := projectCoefficients S (label S.modes (DS.translate x (z γ)))
      S.edge < probePower S.probe (S.project (DS.translate x (z γ))) ∧
        dist p q < 5 * σ ∧ p ∈ ball q (6 * σ) ∧ ∀ v ∈ ball q (6 * σ), P γ x v := by
  let W := {w : MeshSpace S.modes | S.edge < probePower S.probe
    (amplitude S (projectCoefficients S w))}
  let A := regularEnergyGateRawLabels S z
  let D := projectCoefficients S '' (A ∩ W)
  have hClosure : regularEnergyGateProjectedClosure S z = closure D :=
    regularHeatScheduledTube_active_projected_closure S A
  have hCover : cthickening (4 * σ) (regularEnergyGateProjectedClosure S z) ⊆ thickening (5 * σ) D := by
    rw [hClosure, ← thickening_closure]
    exact cthickening_subset_thickening' (by positivity) (by linarith only [hσ]) _
  intro p hp
  obtain ⟨_, ⟨w, ⟨hw, hActive⟩, rfl⟩, hDist⟩ := mem_thickening_iff.mp (hCover hp)
  obtain ⟨γ, x, rfl⟩ := hw
  have hA : S.edge < probePower S.probe (S.project (DS.translate x (z γ))) := hActive
  have hx := hStrip γ x hA
  refine ⟨γ, x, hx, hA, hDist, mem_ball.mpr (hDist.trans (by linarith only [hσ])), ?_⟩
  exact fun v hv => hChart γ x hx v (le_of_lt (mem_ball.mp hv))

end QG.Scalar.Fields
