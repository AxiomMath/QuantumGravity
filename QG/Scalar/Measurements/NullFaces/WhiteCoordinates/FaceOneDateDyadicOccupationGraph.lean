import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCylinderStepOccupation
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicSectionEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy

/-! The lower dyadic step on the original momentum shell and its exact
occupation graph on the finite Gaussian sections. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Oscillator QG.Boson QG.Spectral QG.Recognition QG.Approximation
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

variable {H : Hilbert} {n : ℕ}

/-- On the half-open band with index j the additive weight is exactly
one plus 2 to the power j. The value at zero is one. -/
def oneDatePhysicalDyadicWeight (x : Space3) : ℝ :=
  if 0 < ‖x‖ then 1 + (2 : ℝ)^⌊Real.logb 2 ‖x‖⌋ else 1

theorem oneDatePhysicalDyadicWeight_measurable : Measurable oneDatePhysicalDyadicWeight := by
  unfold oneDatePhysicalDyadicWeight
  apply Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable) _ measurable_const
  have hLog : Measurable (Real.logb 2) := Real.measurable_log.div_const _
  exact (measurable_of_countable (fun j : ℤ => 1 + (2 : ℝ)^j)).comp
    (Int.measurable_floor.comp (hLog.comp continuous_norm.measurable))

theorem oneDatePhysicalDyadicWeight_onBand {j : ℤ} {x : Space3}
    (hx : x ∈ whiteDyadicBand j) : oneDatePhysicalDyadicWeight x = 1 + (2 : ℝ)^j := by
  have hPos : 0 < ‖x‖ := (zpow_pos (by norm_num) _).trans_le hx.1
  have hFloor : ⌊Real.logb 2 ‖x‖⌋ = j := by
    refine Int.floor_eq_iff.mpr ⟨(Real.le_logb_iff_rpow_le (by norm_num) hPos).mpr ?_,
      (Real.logb_lt_iff_lt_rpow (by norm_num) hPos).mpr ?_⟩
    · simpa only [Real.rpow_intCast] using hx.1
    · rw [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast]
      exact hx.2
  rw [oneDatePhysicalDyadicWeight, ite_eq_left hPos, hFloor]

/-- Pointwise comparison with the literal unrounded momentum and number
weight, valid also at zero. -/
theorem oneDatePhysicalDyadicWeight_bounds (x : Space3) :
    1 ≤ oneDatePhysicalDyadicWeight x ∧
      oneDatePhysicalDyadicWeight x ≤ 1 + ‖x‖ ∧
      1 + ‖x‖ ≤ 2 * oneDatePhysicalDyadicWeight x := by
  by_cases hx : 0 < ‖x‖
  · let j := ⌊Real.logb 2 ‖x‖⌋
    have hb : 1 < (2 : ℝ) := by norm_num
    have h₁ : (2 : ℝ)^j ≤ ‖x‖ := by
      rw [← Real.rpow_intCast]
      exact (Real.le_logb_iff_rpow_le hb hx).mp (Int.floor_le _)
    have h₂ : ‖x‖ < (2 : ℝ)^(j + 1) := by
      rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
      exact (Real.logb_lt_iff_lt_rpow hb hx).mp (Int.lt_floor_add_one _)
    rw [oneDatePhysicalDyadicWeight_onBand (show x ∈ whiteDyadicBand j from ⟨h₁, h₂⟩)]
    have hNonneg : 0 ≤ (2 : ℝ)^j := by positivity
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h₂
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hz : ‖x‖ = 0 := le_antisymm (le_of_not_gt hx) (norm_nonneg _)
    simp [oneDatePhysicalDyadicWeight, hz]

private theorem config_stepSupport (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i)) (i : Fin n) :
    ∀ᵐ x ∂volume, oneDatePhysicalDyadicWeight x ≠ oneDateDyadicAdditiveWeight band i →
      configuration (b i) x = 0 := by
  filter_upwards [hs i] with x hx hne
  have hn : x ∉ whiteDyadicBand (band i) := fun h =>
    hne (oneDatePhysicalDyadicWeight_onBand h)
  funext j
  have h := congrArg (fun u : RealFrameFibre => u j) (hx hn)
  change (frameRep (b i) x) j = (0 : RealFrameFibre) j at h
  simp [configuration, undoScalar, show frameRep (b i) x j = 0 from h]

/-- Every ordinary Hermite multi-index has exactly its dyadic additive
step value on the original physical spectrum. Prefix and spectator
coordinates enter the same sum. -/
theorem oneDateDyadicSection_stepDiagonal (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (band : ℕ → ℤ) (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i)) (n : ℕ) :
    Diagonal (faceStepEnergy (S.fock hbar) oneDatePhysicalDyadicWeight_measurable)
      (fun m => cylinderVacuumEmbedding S b n (occupationGrid n m))
      (oneDateSectionStepValue (fun i : Fin n => oneDateDyadicAdditiveWeight band i)) :=
  oneDateSection_stepDiagonal S b hbar oneDatePhysicalDyadicWeight_measurable _ (config_stepSupport b band hs)

private theorem stepGraph_iff (S : Sectors H) (b : WhiteBasis) (hbar : ℝ) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    {f : ℝ → ℂ} (hf : Measurable f) (v z : (oscillatorSpace n).E) :
    let V : (oscillatorSpace n).E →ₗᵢ[ℂ] H.E := cylinderVacuumEmbedding S b n
    let A := faceStepEnergy (S.fock hbar) oneDatePhysicalDyadicWeight_measurable
    let D := basisResolution (occupationGrid n)
      (oneDateSectionStepValue (fun i : Fin n => oneDateDyadicAdditiveWeight band i))
    Graph (A.mult f) (V v) (V z) ↔ Graph (D.mult f) v z := by
  intro V A D
  let B := occupationGrid n
  let q := oneDateSectionStepValue (fun i : Fin n => oneDateDyadicAdditiveWeight band i)
  have hA : Diagonal A (fun m => V (B m)) q := oneDateDyadicSection_stepDiagonal S b hbar band hs n
  have hD : Diagonal D B q := basisDiagonal B q
  have hCarrier : ∀ {g : ℝ → ℂ}, IsBoundedBorel g → ∀ u : (oscillatorSpace n).E,
      A.bounded g (V u) = V (D.bounded g u) := by
    intro g hg u
    let L := V.toContinuousLinearMap
    have h : (A.bounded g).comp L = L.comp (D.bounded g) := by
      apply onTotal (basisTotal B)
      intro m
      change A.bounded g (V (B m)) = V (D.bounded g (B m))
      rw [hA.boundedAt hg m, hD.boundedAt hg m]
      exact (V.map_smul (g (q m)) (B m)).symm
    exact DFunLike.congr_fun h u
  rw [graphBandIff A hf, graphBandIff D hf]
  constructor <;> intro h k
  · have hk := h k
    rw [hCarrier (cutBB hf k), ← boundedInd A (bandMeas hf k), hCarrier (indBB (bandMeas hf k)),
      boundedInd D (bandMeas hf k)] at hk
    exact V.injective hk
  · rw [hCarrier (cutBB hf k), ← boundedInd A (bandMeas hf k), hCarrier (indBB (bandMeas hf k)),
      boundedInd D (bandMeas hf k), h k]

/-- The maximal physical dyadic power graph and the finite ordinary
weighted occupation graph coincide on the isometric cylinder image. -/
theorem oneDateDyadicSection_powerGraph_iff (S : Sectors H) (b : WhiteBasis)
    (hbar : ℝ) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (q : ℝ) (v z : (oscillatorSpace n).E) :
    let V : (oscillatorSpace n).E →ₗᵢ[ℂ] H.E := cylinderVacuumEmbedding S b n
    let A := faceStepEnergy (S.fock hbar) oneDatePhysicalDyadicWeight_measurable
    let d := fun m : Occupation n =>
      (1 + ∑ i : Fin n, oneDateDyadicAdditiveWeight band i * (m i : ℝ)) ^ q
    Graph (A.power q) (V v) (V z) ↔
      Graph (basisSpectrum (occupationGrid n) d).operator v z := by
  intro V A d
  let B := occupationGrid n
  let e := oneDateSectionStepValue (fun i : Fin n => oneDateDyadicAdditiveWeight band i)
  refine (stepGraph_iff S b hbar band hs (powerMeas q) v z).trans ?_
  change Graph ((basisResolution B e).mult (powerSymbol q)) v z ↔
    Graph ((basisResolution B d).mult freq) v z
  rw [(basisDiagonal B e).graph (basisTotal B) (powerMeas q),
    (basisDiagonal B d).graph (basisTotal B) freqMeas]
  rfl

end QG.Scalar.Laboratory
