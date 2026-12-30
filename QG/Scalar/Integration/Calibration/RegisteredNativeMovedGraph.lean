import QG.Scalar.Integration.Calibration.GaussianWeightedCalibrationGraph
import QG.Scalar.Integration.Calibration.GaussianOccupationRayBound
import QG.Scalar.Integration.Propagation.RegisteredComovingCount

/-! The moved operator and its ordinary count compression on the selected
receiver's unloaded Gaussian. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

set_option autoImplicit false
set_option quotPrecheck false

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {q : CutPlan F.stopLaws P k} {o s : OperatingData completedHilbert} {J : ℝ}
    {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (iso : ∀ i a, normAmp ((B.pair.ref i).evolution.y a) = 0 →
      ∀ f, Amplitude f → normAmp (((B.pair.ref i).evolution.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse
        (Complex.I • prior.e j))))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

local notation "x₀" => finalCut F p o
local notation "D₀" => (fun (i : Bool) (a : ℝ) (n : ℕ) =>
  nativeCalibrationDifference (B.pair.ref i).evolution prior a n (iso i a) (reg i a n))
local notation "T₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D₀ M v hScale hSmooth
local notation "s₀" => RegisteredPair.pairedGaussianRecentering B h D₀ M v hScale hSmooth

/-- The same Weyl and recentering, tested against the given spectral
product on both the original and applied columns. -/
def calibrationMovedEnergyGraphVia {c : Constants} {x : Realized c} {w : Field x}
    {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (U : Unitary x.H x.H) (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (shift : Amp)
    (u : ℕ → x.H.E) (z : lp (fun _ : ℕ => x.H.E) 2) : Prop :=
  let L := length c R
  let f := calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R
  let W := ((x.F.D (dilate L shift)).trans (E.W sectors basis f)).trans U
  ∀ j, Graph x.F.energy.operator (W (u j)) (W (z j))

set_option maxHeartbeats 2500000 in
/-- At a fixed prior stage, choose the original finite-carrier density
before testing either controlled product. It supplies both graphs for all sufficiently large radii and every
ordinary count cutoff. The only date bounds concern the original rays. -/
theorem RegisteredPair.nativeMovedControlledGraphs
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    (hLabels : ∀ l : ℕ, ∃ U V W X : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W ∧ 0 ≤ X ∧
      ∀ i a, a ∈ K i →
        normAmp (weightAmp (labelWeight (l+2)) (toAmp units ((B.pair.ref i).evolution.y a))) ≤ U ∧
        normAmp (weightAmp (labelWeight (l+2)) (v i a n)) ≤ V ∧
        |multiplier (D₀ i a n) (M i a n)| ≤ W ∧
        (normAmp ((B.pair.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
          xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ≤ X ∧
          xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse
            (Complex.I • prior.e j))) ≤ X)) :
    ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      (∀ i a f, Amplitude f → ampLp f ∈ carrier (T₀ i a n).diff →
        (κ i a).read (carrierWeyl (x₀).F (carrier (T₀ i a n).diff) f) =
          Complex.exp (-(gaussian prior n ((B.pair.ref i).evolution.tangent a prior.date) f / 2 : ℝ) : ℂ)) ∧
      ∀ U₀ : Unitary (x₀).H (x₀).H, GraphControl (x₀).F.energy U₀ →
      ∃ e : ℕ, ∃ C ≥ (0 : ℝ),
      let ρ i a R := installCarrierDensity (x₀).F (carrier (T₀ i a n).diff) (κ i a) (length c R)
      ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      SameState (calibrationUnloaded (T₀ i a n) R (s₀ i a n R)) (ρ i a R) ∧
      ∀ N : ℝ, ∃ z zLow : lp (fun _ : ℕ => (x₀).H.E) 2,
        calibrationMovedEnergyGraphVia U₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R) (ρ i a R).vec z ∧
        calibrationMovedEnergyGraphVia U₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R) (fun j => (x₀).F.number.P (Iio N) ((ρ i a R).vec j)) zLow ∧
        ‖z‖ + ‖zLow‖ ≤ C * R ^ e := by
  let T := fun i a => T₀ i a n
  have hSpec i a := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec
    B h D₀ M v hScale hSmooth i a n
  have hDiff i a : (T i a).diff = D₀ i a n := (hSpec i a).1
  have hMass i a : (T i a).mass = M i a n := (hSpec i a).2.1
  have hVel i a : (T i a).velocity = v i a n := (hSpec i a).2.2.1
  choose κ hκ using fun i a => exists_finiteCarrierGaussian (x₀).F (T i a).diff
  refine ⟨κ, hκ, fun U₀ hU₀ => ?_⟩
  obtain ⟨l, _, hGraph⟩ := nativePair_controlledGraphs_of_weightedOccupation (x := x₀) U₀ hU₀
    (lateShear c) completedSectors whiteBasis rfl B.pair K hK n T iso (fun i a => reg i a n)
    hDiff (fun i a _ => by rw [hVel]; exact hScale i a n) (fun i a _ => by rw [hVel]; exact hSmooth i a n)
  obtain ⟨U, V, W, X, hU, hV, hW, _, hLabels⟩ := hLabels l
  choose A hA hPrice using fun i =>
    nativeCalibration_covarianceRayOccupation_uniform (B.pair.ref i).evolution (K i) (hK i)
      n l c.quantum.le (iso i) (fun a => reg i a n) (fun a ha => (hLabels i a ha).2.2.2)
  let L := max (A false) (A true)
  have hMax (i : Bool) : A i ≤ L := by cases i <;> simp [L]
  have hL : 0 ≤ L := (hA false).trans (hMax false)
  have hFock : (x₀).F = completedSectors.fock c.hbar := rfl
  have hOccupation : GaussianWeightedOccupationBound (x₀).F (fun i a => (T i a).diff) K l L := by
    refine gaussianWeightedOccupationBound_of_rayTrace (x₀).F _ K l ?_ ?_
    · intro i a ha
      rw [hDiff]
      exact (hPrice i a ha).trans (ENNReal.ofReal_le_ofReal (hMax i))
    · rw [hFock]
      intro i a _ κ hκ
      exact carrierGaussian_weightedOccupation_le_rayTrace completedSectors c.quantum
        (T i a).diff κ hκ l
  obtain ⟨C, hC, hMoved⟩ := hGraph hL hU hV hW hOccupation
    (fun i a ha => (hLabels i a ha).1)
    (fun i a ha => by rw [hVel]; exact (hLabels i a ha).2.1)
    (fun i a ha => by rw [hDiff, hMass]; exact (hLabels i a ha).2.2.1)
  let ρ i a R := installCarrierDensity (x₀).F (carrier (T i a).diff) (κ i a) (length c R)
  refine ⟨14*l, 2+2*C, by positivity, ?_⟩
  dsimp only
  intro i a ha R hR hLength
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hLength₀ : 0 < length c R := zero_lt_one.trans_le hLength
  have hShift : recentered (T i a).diff x₀ R (s₀ i a n R) := by
    rw [hDiff]
    exact RegisteredPair.pairedGaussianRecentering_spec B h D₀ M v hScale hSmooth hR₀ i a n
  have hChar := RegisteredPair.pairedGaussianRecentering_characteristic
    B h D₀ M v hScale hSmooth hR₀ i a n
  have hSame := sameState_carrier_of_dilatedCharacteristic completedSectors hFock (T i a).diff
    (calibrationUnloaded (T i a) R (s₀ i a n R)) (κ i a) (hκ i a) hLength₀ hChar
  refine ⟨hSame, fun N => ?_⟩
  let f := calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a)
  let b := calibrationMoveLabel (T i a) R
  have hMem : f + b ∈ ({f, f+b} : Set Amp) := Set.mem_insert_of_mem _ rfl
  obtain ⟨⟨z, hz, hzN⟩, hLow⟩ :=
    hMoved i a ha (κ i a) (hκ i a) hR hLength hShift (f+b) hMem
  obtain ⟨w, hw, hwN⟩ := hLow (D := Iio N) measurableSet_Iio
  refine ⟨z, w, hz, hw, (add_le_add hzN hwN).trans ?_⟩
  calc
    _ = 2 + 2 * C * R ^ (14*l) := by ring
    _ ≤ 2 * R ^ (14*l) + 2 * C * R ^ (14*l) :=
      add_le_add (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ hR (n := 14*l)) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
/-- At a fixed prior stage, one finite-carrier density at each original
date supplies both graphs for all sufficiently large radii and every
ordinary count cutoff. The only date bounds concern the original rays. -/
theorem RegisteredPair.nativeMovedEnergyGraphs
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    (hLabels : ∀ l : ℕ, ∃ U V W X : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W ∧ 0 ≤ X ∧
      ∀ i a, a ∈ K i →
        normAmp (weightAmp (labelWeight (l+2)) (toAmp units ((B.pair.ref i).evolution.y a))) ≤ U ∧
        normAmp (weightAmp (labelWeight (l+2)) (v i a n)) ≤ V ∧
        |multiplier (D₀ i a n) (M i a n)| ≤ W ∧
        (normAmp ((B.pair.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
          xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ≤ X ∧
          xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse
            (Complex.I • prior.e j))) ≤ X)) :
    ∃ e : ℕ, ∃ C ≥ (0 : ℝ),
      ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      (∀ i a f, Amplitude f → ampLp f ∈ carrier (T₀ i a n).diff →
        (κ i a).read (carrierWeyl (x₀).F (carrier (T₀ i a n).diff) f) =
          Complex.exp (-(gaussian prior n ((B.pair.ref i).evolution.tangent a prior.date) f / 2 : ℝ) : ℂ)) ∧
      let ρ i a R := installCarrierDensity (x₀).F (carrier (T₀ i a n).diff) (κ i a) (length c R)
      ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      SameState (calibrationUnloaded (T₀ i a n) R (s₀ i a n R)) (ρ i a R) ∧
      ∀ N : ℝ, ∃ z zLow : lp (fun _ : ℕ => (x₀).H.E) 2,
        calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R) (ρ i a R).vec z ∧
        calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R) (fun j => (x₀).F.number.P (Iio N) ((ρ i a R).vec j)) zLow ∧
        ‖z‖ + ‖zLow‖ ≤ C * R ^ e := by
  obtain ⟨κ, hκ, hGraph⟩ := RegisteredPair.nativeMovedControlledGraphs B h iso reg M v hScale
    hSmooth K hK n hLabels
  obtain ⟨e, C, hC, hG⟩ := hGraph ((x₀).J.trans (x₀).energyMap) h.1.2.2.2.2.2.1
  exact ⟨e, C, hC, κ, hκ, hG⟩

end QG.Scalar.Integration
