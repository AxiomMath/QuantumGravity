import QG.Scalar.Fields.Flight.Screen.FlightFrameAdjustment
import QG.Scalar.Fields.Flight.Screen.FlightFrameReadout
import QG.Scalar.Fields.Flight.Screen.FlightFrameRate

/-! The physical axis at a grazing site. The same cutoff estimates the
data in the two signed equations and the two powered return tests. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol (ordinaryPacket)
open private amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

/-- The inverse at time zero acts on both real quadratures by the
prescribed correction product, followed by the physical logarithm. -/
def FlightFrameAt (b R : ℝ) (A : FrameOp) (p : List (Factor)) (T : Tangent) : Prop :=
  StationWaveFrame b R T ∧ StationWaveFrame b R (tangentInv T) ∧
    ∀ {f : Amp} (hf : Amplitude f),
      (∃ h : Amplitude (T.direct f), amplitudePoint h =
        p.foldr (fun q u => NormedSpace.exp (flightFramePart q) u)
          (NormedSpace.exp A (amplitudePoint hf))) ∧
      (∃ h : Amplitude (T.inverse f), amplitudePoint h =
        NormedSpace.exp (-A) (p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u)
          (amplitudePoint hf)))

/-- The launch costs in the order used by pilotGrazing_forcedRates and
FlightGrazingTrial. The error before the cutoff is in the energy norm. -/
def FlightFrameAxis (c : Constants) (T : Tangent) (N : ℕ) (l R M B ε lam : ℝ) (z : Amp) : Prop :=
  let f := flightFrameSeed c T l z
  AmpCore c f ∧ normAmp f ≤ B*pilotDecay N (-(9/8)) ∧ normAmp (toAmp c f) ≤ R ∧
  Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ B*pilotDecay N (-(9/8)) ∧
  xNorm 1 f ≤ M*l^3 ∧ normAmp f ≤ M*l ∧
  X 1 (toEnergy c (T.inverse z)) ∧
  normAmp (f - toEnergy c (T.inverse z)) ≤ B*pilotDecay N 6 ∧
  normAmp (toAmp c f - T.inverse z) ≤ B*pilotDecay N 6 ∧
  normAmp (toAmp c f - ordinaryPacket lam z) ≤ ε

private theorem frame_cut_fit {c : Constants} {T : Tangent} {z : Amp}
    {l R M P B ε lam : ℝ} {N : ℕ}
    (hz : Amplitude z) (hl : 1 ≤ l) (hM : 1 ≤ M) (hMP : M ≤ P)
    (h : FlightFrameLaunch c T l R M z)
    (hRate : P*l ≤ B*pilotDecay N (-(9/8)))
    (h14 : P*(l⁻¹)^14 ≤ B*pilotDecay N 6) (h16 : P*(l⁻¹)^16 ≤ B*pilotDecay N 6)
    (hFit : normAmp (T.inverse z - ordinaryPacket lam z) ≤ (P-M)*l⁻¹)
    (hε : P*l⁻¹ ≤ ε) :
    FlightFrameAxis c T N l R M B ε lam z := by
  let f := flightFrameSeed c T l z
  obtain ⟨hf,hR,hDouble,hInv,hNorm,hX,hAmp,hFull,hEnergy⟩ := h
  have hl₀ := zero_le_one.trans hl
  have hM₀ := zero_le_one.trans hM
  have hUpper := (mul_le_mul_of_nonneg_right hMP hl₀).trans hRate
  refine ⟨hf,hNorm.trans hUpper,hR,hDouble,
    hInv.trans ((le_mul_of_one_le_right hM₀ hl).trans hUpper),hX,hNorm,hFull,
    hEnergy.trans ((mul_le_mul_of_nonneg_right hMP (by positivity)).trans h14),
    hAmp.trans ((mul_le_mul_of_nonneg_right hMP (by positivity)).trans h16),?_⟩
  have hu := mapValid T.continuous.2 hz
  have hv := amplitude_ordinaryPacket lam hz
  have hTri : normAmp (toAmp c f - ordinaryPacket lam z) ≤
      normAmp (toAmp c f - T.inverse z) + normAmp (T.inverse z - ordinaryPacket lam z) := by
    rw [← ampLp_norm (amplitude_sub hf.2 hv),← ampLp_norm (amplitude_sub hf.2 hu),
      ← ampLp_norm (amplitude_sub hu hv),ampLp_sub hf.2 hv,ampLp_sub hf.2 hu,ampLp_sub hu hv]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hi : (l⁻¹)^16 ≤ l⁻¹ :=
    pow_le_of_le_one (inv_nonneg.mpr hl₀) (inv_le_one_of_one_le₀ hl) (by decide)
  exact hTri.trans ((add_le_add (hAmp.trans (mul_le_mul_of_nonneg_left hi hM₀))
    hFit).trans ((by ring : M*l⁻¹+(P-M)*l⁻¹ = P*l⁻¹).trans_le hε))

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

/-- Freeze after all finite inverse-frequency corrections. The centre
and phase are arbitrary and the constant precedes the list of symbols. -/
theorem flight_frame_axis (B : SeedBox e hχ b τ center) {D : ℝ} (hD : 0 ≤ D)
    (L : ℕ) {U : ℝ} (hU : 1 ≤ U)
    {C J M E : ℝ} (hC : 1 ≤ C) (hJ : 1 ≤ J) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ K ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in Filter.atTop,
    ∀ i : Fin 6, 2 ≤ i.val →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    E*(l⁻¹)^16 ≤ ε ∧
    ∀ {θ : Param} {A : FrameOp}, FlightFrameSlice B θ D A →
      ∀ {p : List (Factor)}, p.length ≤ L → (∀ q ∈ p, FlightFrameShift b U q) →
      ∀ {T : Tangent} {R : ℝ}, FlightFrameAt b R A p T →
      ∀ {y : Space3} {z : Amp}, y ≠ 0 → Amplitude z → FlightFrameLocalized y (C*l⁻¹) z →
        FlightFrameLaunch c T l R M z →
        normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) ≤ J*(l⁻¹)^2 →
        FlightFrameAxis c T N l R M K ε ((B.A θ).ψ (0,‖y‖)^4) z := by
  obtain ⟨S,hS,hAdjust⟩ := flight_frame_adjustment B.spans.1.le hU L
  obtain ⟨W,hW,hRead⟩ := flight_frame_readout B hD
  let P := max E (M+W*(S*J+C))
  have hP : M+W*(S*J+C) ≤ P := le_max_right ..
  have hMP : M ≤ P := (le_add_of_nonneg_right (by positivity : 0 ≤ W*(S*J+C))).trans hP
  obtain ⟨K,hK,hRate⟩ := flight_frame_rate κ hκ (hM.trans hMP)
  refine ⟨K,hK,?_⟩
  intro ε hε
  filter_upwards [hRate ε hε] with N hN
  intro i hi l
  obtain ⟨hl,hGrowth,h14,h16,hSmall⟩ := hN i hi
  have hi₀ := inv_nonneg.mpr (zero_le_one.trans hl)
  have hi₁ := inv_le_one_of_one_le₀ hl
  refine ⟨(mul_le_mul (le_max_left E _) (pow_le_of_le_one hi₀ hi₁ (by decide))
    (by positivity) (hE.trans (le_max_left ..))).trans hSmall,?_⟩
  intro θ A hA p hp hShift T R hT y z hy hz hLoc hLaunch hLow
  refine frame_cut_fit hz hl hM hMP hLaunch hGrowth h14 h16 ?_ hSmall
  obtain ⟨hv,he⟩ := (hT.2.2 hz).2
  refine (hRead hA hy hz (by positivity) hLoc _ hv he).trans ?_
  have hSmall' := hAdjust p hp hShift hz
  have hg := hLow.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hi₀ hi₁ (by decide))
    (zero_le_one.trans hJ))
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hSmall'.trans (mul_le_mul_of_nonneg_left hg (zero_le_one.trans hS))) le_rfl)
    (zero_le_one.trans hW)).trans ?_
  rw [← mul_assoc S,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr hP) hi₀

end QG.Scalar.Fields
