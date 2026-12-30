import QG.Scalar.Integration.Calibration.RegisteredTransportedMiddle
import QG.Scalar.Integration.Calibration.RegisteredNativeTranslatedDates
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasJets
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasDiagonal
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindowLeak
import QG.Scalar.Geometry.CalibrationNative.NativePhysicalHeatMiddle
import QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment
import QG.Scalar.Geometry.CalibrationNative.NativeAperture

/-! The prepared scalar heat correction on the registered physical mesh. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition Witness QG.Approximation QG.Spectral
open Canonical.BH Canonical.BH.FractionSymbol Canonical.ClockMargins
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeAntiWickCoherent (MeshSpace label)
open NativeAntiWickJets (middleExpectation)
open private nativeRadius_pos nativeLength_pos from QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private dilate_translate_native from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent
open private regularPairing_diagonal_window from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

/-- The quartic constant in the prepared heat correction, prior to multiplication by probe
mass. -/
def preparedHeatConstant (P : DS.Modes) : ℝ :=
  8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2

theorem registeredNativePreparedHeat_jet {c : Constants} (x : Realized c)
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar) (j : ℕ) (P : DS.Modes)
    (b : MeshSpace P → ℝ) (k : ℕ) (hb : ContDiff ℝ (k + 4 : ℕ) b)
    (hc : HasCompactSupport b) {C : ℝ≥0} (hC : ∀ q, ‖iteratedFDeriv ℝ (k + 4) b q‖ ≤ C) :
    let hb₃ : ContDiff ℝ 3 b := hb.of_le (by exact_mod_cast (show 3 ≤ k + 4 by omega))
    let M := registeredNativeAntiWickMiddle x j P (nativeScalarHeatSymbol P j b)
      (nativeScalarHeatSymbol_continuous j hb₃) (nativeScalarHeatSymbol_compact j hc)
    let W : MeshSpace P → ℝ := middleExpectation (F.fock 1) (registeredAntiWickModes c j P) M (r j)⁻¹
    ContDiff ℝ k W ∧ ∀ q, ‖iteratedFDeriv ℝ k (W - b) q‖ ≤
      (r j)⁻¹ ^ 4 * (C : ℝ) * preparedHeatConstant P := by
  intro hb₃ M W
  have hMiddle := registeredNativeMiddle_eq_coherentIntegral x F hF j P b hb₃ hc
  change M = _ at hMiddle
  dsimp only [W]
  rw [hMiddle]
  exact regularCoherentIntegral_compact_heat_jet_bias F (registeredAntiWickModes c j P)
    (nativeRadius_pos j).ne' b k hb hc hC

private theorem preparedHeatPhysical_power {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (a : Space3) (z : Amp) :
    regularEnergyProbePower (fun i => dilate L (S.probe i))
      (DS.translate (L • a) (dilate L z)) = probePower S.probe (DS.translate a z) := by
  unfold regularEnergyProbePower probePower
  apply Finset.sum_congr rfl
  intro i _
  rw [← dilate_translate_native, dilate_pair hL, pair_scalar (S.probes i).2]

private theorem preparedHeatPhysical_integral {c : Constants} {s : Schedule} {j : ℕ}
    (S : Stage s j) (b : MeshSpace S.modes → ℝ) (z : Amp) :
    let L := length c (r j)
    let Q := registeredAntiWickModes c j S.modes
    (∫ a : Space3, regularEnergyProbePower (fun i => dilate L (S.probe i))
       (DS.translate a (dilate L z)) ^ 2 * ((L ^ 3)⁻¹ * b (label Q (DS.translate a (dilate L z))))) =
      ∫ a : Space3, nativeTranslatedProbeWeight S z a * b (label S.modes (DS.translate a z)) := by
  intro L Q
  have hL : 0 < L := nativeLength_pos c j
  let N (a : Space3) := nativeTranslatedProbeWeight S z a * b (label S.modes (DS.translate a z))
  have hPull (a : Space3) :
      regularEnergyProbePower (fun i => dilate L (S.probe i)) (DS.translate a (dilate L z)) ^ 2 *
        ((L ^ 3)⁻¹ * b (label Q (DS.translate a (dilate L z)))) = (L ^ 3)⁻¹ * N (L⁻¹ • a) := by
    have ha : L • (L⁻¹ • a) = a := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have hPower := preparedHeatPhysical_power S hL (L⁻¹ • a) z
    have hLabel : label Q (DS.translate (L • (L⁻¹ • a)) (dilate L z)) =
        label S.modes (DS.translate (L⁻¹ • a) z) := by
      ext i
      change pairAmp (dilate L (S.modes.b i))
        (DS.translate (L • (L⁻¹ • a)) (dilate L z)) = pairAmp (S.modes.b i) (DS.translate (L⁻¹ • a) z)
      rw [← dilate_translate_native, dilate_pair hL]
    rw [ha] at hPower hLabel
    rw [hPower, hLabel]
    dsimp only [N, nativeTranslatedProbeWeight]
    ring
  simp_rw [hPull]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume N hL.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hL.ne'), one_mul]

private theorem preparedHeatPhysical_pair_mass {c : Constants} {s : Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) :
    let L := length c (r j)
    let probe := fun i => dilate L (S.probe i)
    let f := (r j : ℂ) • dilate L z
    let value := fun i k => regularCoherentPairValue j (probe i) (probe k) f
    (∀ i k, MemLp (value i k) 2 volume) ∧
      (∑ i, ∑ k, ∫ a : Space3, ‖value i k a‖ ^ 2) =
        L ^ 3 * ∫ a : Space3, nativeTranslatedProbeWeight S z a := by
  intro L probe f value
  have hL : 0 < L := nativeLength_pos c j
  let N := nativeTranslatedProbeWeight S z
  let W (a : Space3) := regularEnergyProbePower probe (DS.translate a (dilate L z)) ^ 2
  have hp (i : Fin S.count) : Amplitude (probe i) := dilate_valid hL (S.probes i).1.1
  have hzphys := dilate_valid hL hz
  have hPull (a : Space3) : W a = N (L⁻¹ • a) := by
    have ha : L • (L⁻¹ • a) = a := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have h := preparedHeatPhysical_power S hL (L⁻¹ • a) z
    rw [ha] at h
    exact congrArg (· ^ 2) h
  have hN : Integrable N := NativeProbeRegularity.integrable_native_probe_square S hz
  have hW : Integrable W := (hN.comp_smul (inv_ne_zero hL.ne')).congr (ae_of_all _ fun a => (hPull a).symm)
  have hSum (a : Space3) : (∑ i, ∑ k, ‖value i k a‖ ^ 2) = W a :=
    regularCoherentPairValue_sum_native j probe hp hzphys a
  have hCont (i k : Fin S.count) : Continuous (value i k) := by
    change Continuous (regularCoherentPairValue j (probe i) (probe k) ((r j : ℂ) • dilate L z))
    rw [funext (regularCoherentPairValue_native j (hp i) (hp k) hzphys)]
    exact (pair_translate_continuous (hp i) hzphys).mul (pair_translate_continuous (hp k) hzphys)
  have hMass (i k : Fin S.count) : Integrable (fun a => ‖value i k a‖ ^ 2) := by
    refine hW.mono' (((hCont i k).norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hSum]
    refine (Finset.single_le_sum (f := fun l => ‖value i l a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ k, ‖value i k a‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨fun i k => (memLp_two_iff_integrable_sq_norm (hCont i k).aestronglyMeasurable).2
    (hMass i k), ?_⟩
  have hRow (i : Fin S.count) :
      (∑ k, ∫ a : Space3, ‖value i k a‖ ^ 2) = ∫ a : Space3, ∑ k, ‖value i k a‖ ^ 2 :=
    (integral_finsetSum _ fun k _ => hMass i k).symm
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hMass i k)]
  simp_rw [hSum, hPull]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume N hL.le, finrank_euclideanSpace_fin, smul_eq_mul]

/-- The supplied compact symbol and ordered wide pair realization use the
same physical probes and sectors as the registered stage. -/
structure RegisteredPreparedHeatStage {c : Constants} (x : Realized c) (F : Sectors x.H)
    {s : Schedule} {j : ℕ} (S : Stage s j) where
  symbol : MeshSpace S.modes → ℝ
  smooth : ContDiff ℝ 4 symbol
  compact : HasCompactSupport symbol
  fourth : ℝ≥0
  fourth_bound : ∀ a, ‖iteratedFDeriv ℝ 4 symbol a‖ ≤ fourth
  wide : Plateau
  taper : ℝ → ℝ
  measurable_taper : Measurable taper
  rows : RegularCutPairAnalysis x.H (Fin S.count)
  lower : ℝ
  support : ∀ i q p, q ∉ regularRemovalAnnulus c s j lower →
    dilate (length c (r j)) (S.probe i) q p = 0
  realizes : RegularCutPairRealizes F c s j wide
    (fun i => dilate (length c (r j)) (S.probe i)) rows

namespace RegisteredPreparedHeatStage

variable {c : Constants} {x : Realized c} {F : Sectors x.H} {s : Schedule} {j : ℕ} {S : Stage s j}
variable (H : RegisteredPreparedHeatStage x F S)

def physicalSymbol : MeshSpace S.modes → ℝ :=
  fun a => ((length c (r j)) ^ 3)⁻¹ * H.symbol a

theorem physicalSymbol_smooth : ContDiff ℝ 4 H.physicalSymbol :=
  H.smooth.const_smul (((length c (r j)) ^ 3)⁻¹)

theorem physicalSymbol_compact : HasCompactSupport H.physicalSymbol :=
  H.compact.mul_left

def middle : Op x.H :=
  regularCoherentIntegral F (registeredAntiWickModes c j S.modes) _
    (regularFitLocalSymbol_integrable _ (nativeRadius_pos j).ne'
      (H.physicalSymbol_smooth.of_le (by norm_num)) H.physicalSymbol_compact)

theorem middle_eq_registered (hF : x.F = F.fock c.hbar) :
    H.middle = registeredNativeAntiWickMiddle x j S.modes (nativeScalarHeatSymbol S.modes j H.physicalSymbol)
      (nativeScalarHeatSymbol_continuous j (H.physicalSymbol_smooth.of_le (by norm_num)))
      (nativeScalarHeatSymbol_compact j H.physicalSymbol_compact) :=
  (registeredNativeMiddle_eq_coherentIntegral x F hF j S.modes H.physicalSymbol
    (H.physicalSymbol_smooth.of_le (by norm_num)) H.physicalSymbol_compact).symm

def free : Op x.H := regularCoherentFitFree F c (s.band j) (r j) H.taper H.measurable_taper H.wide j

def seed : Op x.H :=
  regularTransportedEnergyFitSeed F (registeredAntiWickModes c j S.modes) c s j c.hbar c.quantum
    H.taper H.measurable_taper H.wide H.physicalSymbol
    (H.physicalSymbol_smooth.of_le (by norm_num)) H.physicalSymbol_compact H.rows

theorem seed_eq_orderedRows :
    H.seed = H.free + ∑ i : Fin S.count, ∑ k : Fin S.count,
      regularTransportedPairOperator F c.hbar c.quantum H.middle (H.rows i k) (H.rows i k) := by
  rfl

def freeValue (z : Amp) : ℝ := (ev (nativeVector (x := x) j z) H.free).re

def wideError (z : Amp) : ℝ :=
  let L := length c (r j)
  let value := fun i k => regularCoherentPairValue j (dilate L (S.probe i)) (dilate L (S.probe k))
    ((r j : ℂ) • dilate L z)
  let p := fun i k => lpNorm (value i k) 2 volume
  let D := (activeObservable c (s.band j) (r j)).spectral F
  let cap := H.wide.edge j - 2 * ((s.band j) ^ 2 / (r j) ^ 2)
  let ε := fun i k =>
    (‖H.rows i k‖ + p i k) * Real.sqrt ((D.law (nativeVector (x := x) j z)).real (Ioi cap))
  ∑ i : Fin S.count, ∑ k : Fin S.count,
    ‖H.middle‖ * (ε i k * p i k + p i k * ε i k + ε i k * ε i k)

def weightedFourth (z : Amp) : ℝ :=
  (H.fourth : ℝ) * preparedHeatConstant S.modes * ∫ a, nativeTranslatedProbeWeight S z a

theorem diagonal (hF : x.F = F.fock c.hbar) {z : Amp} (hz : Amplitude z)
    (hSymbol : ∀ a : Space3, H.symbol (label S.modes (DS.translate a z)) =
      S.localSymbol (S.project (DS.translate a z))) :
    |(ev (nativeVector (x := x) j z) H.seed).re - (H.freeValue z + S.fitted z)| ≤
      H.wideError z + (r j)⁻¹ ^ 4 * H.weightedFourth z := by
  let L := length c (r j)
  let Q := registeredAntiWickModes c j S.modes
  let probe := fun i => dilate L (S.probe i)
  let f := (r j : ℂ) • dilate L z
  let value := fun i k => regularCoherentPairValue j (probe i) (probe k) f
  let u := nativeVector (x := x) j z
  have hL : 0 < L := nativeLength_pos c j
  let b : ℝ≥0 := ⟨(L ^ 3)⁻¹, by positivity⟩
  have hFourth (w : MeshSpace S.modes) :
      ‖iteratedFDeriv ℝ 4 H.physicalSymbol w‖ ≤ ((b * H.fourth : ℝ≥0) : ℝ) := by
    change ‖iteratedFDeriv ℝ 4 (fun v => (b : ℝ) • H.symbol v) w‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' H.smooth.contDiffAt, norm_smul,
      Real.norm_of_nonneg b.coe_nonneg, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (H.fourth_bound w) b.coe_nonneg
  obtain ⟨hLp, hMass⟩ := preparedHeatPhysical_pair_mass (c := c) S hz
  have hProbe (i : Fin S.count) : Amplitude (probe i) := dilate_valid hL (S.probes i).1.1
  have hColumn : u = (F.fock c.hbar).D f (F.fock c.hbar).o := by
    change x.F.D (r j • dilate L z) x.F.o = _
    rw [hF]
    rfl
  have hRead := regularTransportedEnergyFitSeed_native_trace_diagonal F Q c s j c.hbar c.quantum
    H.wide H.taper H.measurable_taper probe hProbe H.rows H.realizes H.lower H.support
    H.physicalSymbol H.physicalSymbol_smooth H.physicalSymbol_compact hFourth
    (dilate_valid hL hz) hLp
  dsimp only at hRead
  rw [← hColumn] at hRead
  have hIntegral :
      (∫ a : Space3, regularEnergyProbePower probe (DS.translate a (dilate L z)) ^ 2 *
        H.physicalSymbol (label Q (DS.translate a (dilate L z)))) = S.fitted z := by
    have hInt := preparedHeatPhysical_integral (c := c) S H.symbol z
    dsimp only at hInt
    rw [show (∫ a : Space3, regularEnergyProbePower probe (DS.translate a (dilate L z)) ^ 2 *
        H.physicalSymbol (label Q (DS.translate a (dilate L z)))) = _ from hInt]
    simp_rw [hSymbol]
    rfl
  rw [hIntegral] at hRead
  let p := fun i k => lpNorm (value i k) 2 volume
  let D := (activeObservable c (s.band j) (r j)).spectral F
  let cap := H.wide.edge j - 2 * ((s.band j) ^ 2 / (r j) ^ 2)
  let ε := fun i k => (‖H.rows i k‖ + p i k) * Real.sqrt ((D.law u).real (Ioi cap))
  let E (i k : Fin S.count) := ‖H.middle‖ * (ε i k * p i k + p i k * ε i k + ε i k * ε i k)
  let κ := (r j)⁻¹ ^ 4 * ((b * H.fourth : ℝ≥0) : ℝ) * preparedHeatConstant S.modes
  simp only [Lp.norm_toLp] at hRead
  change ‖(ev u H.seed).re - ((ev u H.free).re + S.fitted z)‖ ≤
    ∑ i, ∑ k, (E i k + κ * ∫ a : Space3, ‖value i k a‖ ^ 2) at hRead
  have hSplit :
      (∑ i, ∑ k, (E i k + κ * ∫ a : Space3, ‖value i k a‖ ^ 2)) =
        (∑ i, ∑ k, E i k) + κ * (∑ i, ∑ k, ∫ a : Space3, ‖value i k a‖ ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  change (∑ i, ∑ k, ∫ a : Space3, ‖value i k a‖ ^ 2) =
    L ^ 3 * ∫ a, nativeTranslatedProbeWeight S z a at hMass
  rw [hSplit, hMass] at hRead
  have hJac : (b : ℝ) * L ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hL.ne')
  have hPrice : κ * (L ^ 3 * ∫ a, nativeTranslatedProbeWeight S z a) =
      (r j)⁻¹ ^ 4 * H.weightedFourth z := by
    simp only [κ, weightedFourth, NNReal.coe_mul]
    linear_combination
      ((r j)⁻¹ ^ 4 * (H.fourth : ℝ) * preparedHeatConstant S.modes *
        (∫ a, nativeTranslatedProbeWeight S z a)) * hJac
  rw [hPrice, Real.norm_eq_abs] at hRead
  exact hRead


def energySandwich {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J) : Op x.H :=
  let T := d.data.windows.energy.window (d.data.windows.activeEnergy j) j 1
  T * H.seed * T

def outerError (small : Plateau) (z : Amp) : ℝ :=
  let D := (activeObservable c (s.band j) (r j)).spectral F
  2 * ‖H.seed‖ * Real.sqrt ((D.law (nativeVector (x := x) j z)).real (Ioi (small.edge j)))

/-- The fitted-energy read uses the two literal outer windows. The inner
wide removal error keeps the two linear leg terms and their product. -/
theorem energyRead {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J)
    (hSchedule : d.s = s) (hF : x.F = F.fock c.hbar)
    (hFit : (d.data.windows.fit j).operator = everywhere (H.energySandwich d))
    {z : Amp} (hz : Amplitude z)
    (hSymbol : ∀ a : Space3, H.symbol (label S.modes (DS.translate a z)) =
      S.localSymbol (S.project (DS.translate a z))) :
    |nativeRead d j false z - (H.freeValue z + S.fitted z)| ≤
      (H.outerError d.data.windows.energy z + H.wideError z) +
        (r j)⁻¹ ^ 4 * H.weightedFourth z := by
  subst s
  let L := length c (r j)
  let Q := registeredAntiWickModes c j S.modes
  let u := nativeVector (x := x) j z
  have hColumn : u = (F.fock c.hbar).D ((r j : ℂ) • dilate L z) (F.fock c.hbar).o := by
    change x.F.D (r j • dilate L z) x.F.o = _
    rw [hF]
    rfl
  let T := d.data.windows.energy.window (d.data.windows.activeEnergy j) j 1
  have hT : T = d.data.windows.energy.window ((activeObservable c (d.s.band j) (r j)).spectral F) j 1 :=
    regularPairing_diagonal_window d.data.windows F hF j
  have hGraph : Graph (d.data.windows.fit j).operator u ((T * H.seed * T) u) := by
    rw [hFit, everywhereGraph]
    rfl
  have hMean : nativeRead d j false z = (ev u (T * H.seed * T)).re := (operatorPair hGraph).symm
  have hTail := regularTransportedEnergyFitSeed_window_leak F Q c d.s j c.hbar c.quantum
    d.data.windows.energy H.wide H.taper H.measurable_taper H.physicalSymbol
    (H.physicalSymbol_smooth.of_le (by norm_num)) H.physicalSymbol_compact H.rows
    ((r j : ℂ) • dilate L z)
  dsimp only at hTail
  rw [← hColumn, ← hT, Real.norm_eq_abs] at hTail
  change |(ev u (T * H.seed * T)).re - (ev u H.seed).re| ≤ H.outerError d.data.windows.energy z at hTail
  have hDiag := H.diagonal hF hz hSymbol
  rw [hMean]
  exact (abs_sub_le _ (ev u H.seed).re _).trans
    ((add_le_add hTail hDiag).trans_eq (by ring))

theorem weightedFourth_nonneg (z : Amp) : 0 ≤ H.weightedFourth z := by
  unfold weightedFourth preparedHeatConstant
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun a => sq_nonneg _

theorem quartic_le_active {R : ℝ} (hR : 0 < R) (hActive : active R j) {z : Amp}
    {C : ℝ≥0} (hRate : H.weightedFourth z ≤ (C : ℝ) * R ^ 3) :
    (r j)⁻¹ ^ 4 * H.weightedFourth z ≤ 256 * (C : ℝ) / R := by
  have hInv : (r j)⁻¹ ≤ 4 / R := by
    rw [← one_div]
    exact (div_le_div_iff₀ (nativeRadius_pos j) hR).mpr (by linarith [hActive.1])
  have hPow : (r j)⁻¹ ^ 4 ≤ (4 / R) ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (nativeRadius_pos j).le) hInv _
  calc
    _ ≤ (4 / R) ^ 4 * ((C : ℝ) * R ^ 3) :=
      mul_le_mul hPow hRate (H.weightedFourth_nonneg z) (by positivity)
    _ = _ := by field_simp; ring

end RegisteredPreparedHeatStage

section Registered

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
  {o : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)

/-- One signed inverse-radius budget for both registered fraction reads,
with the reference fitted-energy estimate retaining the physical free term.
The phase-independent amplitude comparison moves only the installed
fraction reading to the scheduled fitted column. -/
theorem registeredPair_preparedHeat_signedRemainders
    (G : Sectors (finalCut F p o).H) (hG : (finalCut F p o).F = G.fock c.hbar)
    (K : Bool → Set ℝ) (S : ∀ j, Stage B.clock.s j)
    (H : ∀ j, RegisteredPreparedHeatStage (finalCut F p o) G (S j))
    (hFit : ∀ j ≥ B.clock.s.floor,
      (B.clock.data.windows.fit j).operator = everywhere ((H j).energySandwich B.clock))
    (n : ℕ) (Ctail Cjet Cmatch Camp : ℝ≥0)
    (hDates : ∀ᶠ R : ℝ in atTop, ∀ i t, t ∈ K i → t ∈ Icc 0 (2 * activation B.clock.s R / R))
    (hSymbols : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ K i →
      let z := native R j (referencePath B.pair i t)
      B.Y.path.symbols.fraction j z = (S j).fitted z ∧
      (∀ a : Space3, (H j).symbol (label (S j).modes (DS.translate a z)) =
        (S j).localSymbol ((S j).project (DS.translate a z))))
    (hRates : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ K i →
      let z := native R j (referencePath B.pair i t)
      (H j).outerError B.clock.data.windows.energy z + (H j).wideError z ≤ (Ctail : ℝ) / R ∧
      (H j).weightedFourth z ≤ (Cjet : ℝ) * R ^ 3 ∧
      |nativeRead B.clock j true z - (nativeRead B.clock j false z - (H j).freeValue z)| ≤
        (Cmatch : ℝ) / R ∧
      2 * ‖B.clock.data.windows.Z j‖ * (R * (R ^ n)⁻¹) ≤ (Camp : ℝ) / R)
    (hAmplitude : ∀ᶠ R : ℝ in atTop, ∀ i t, t ∈ Icc 0 (2 * activation B.clock.s R / R) →
      normAmp (toAmp units (B.Y.path.z i R t - referencePath B.pair i t)) ≤ (R ^ n)⁻¹) :
    ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ K i →
      let z := native R j (referencePath B.pair i t)
      let zFit := native R j (B.Y.path.z i R t)
      let b := B.Y.path.symbols.fraction j z
      let e := ((Ctail : ℝ) + 256 * Cjet) / R
      let δ := ((Ctail : ℝ) + 256 * Cjet + Cmatch + Camp) / R
      nativeRead B.clock j false z - ((H j).freeValue z + b) ∈ Icc (-e) e ∧
      nativeRead B.clock j true z - b ∈ Icc (-δ) δ ∧
      nativeRead B.clock j true zFit - b ∈ Icc (-δ) δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hDates, hSymbols, hRates, hAmplitude,
    B.Y.path.follows false, B.Y.path.follows true] with
    R hR hDatesR hSym hRate hAmp hFalse hTrue j hj hActive i t ht
  intro z zFit b e δ
  have hy : Amplitude (toAmp units (referencePath B.pair i t)) :=
    ((B.pair.ref i).evolution.lift _).2.2.1
  have hz : Amplitude z := NativePlaneLocality.amplitude_native hR j hy
  obtain ⟨hSymbolFit, hLocal⟩ := hSym j hj hActive i t ht
  obtain ⟨hTail, hFourth, hMatch, hTransferRate⟩ := hRate j hj hActive i t ht
  have hEnergy := (H j).energyRead B.clock rfl hG (hFit j hj) hz hLocal
  change b = (S j).fitted z at hSymbolFit
  rw [← hSymbolFit] at hEnergy
  have hEnergy' : |nativeRead B.clock j false z - ((H j).freeValue z + b)| ≤ e := by
    exact hEnergy.trans ((add_le_add hTail ((H j).quartic_le_active hR hActive hFourth)).trans_eq
      (by dsimp only [e]; ring))
  have hFra := (abs_sub_le (nativeRead B.clock j true z)
    (nativeRead B.clock j false z - (H j).freeValue z) b)
  have hFra' : |nativeRead B.clock j true z - b| ≤ (Cmatch : ℝ) / R + e := by
    refine hFra.trans (add_le_add hMatch ?_)
    rw [show nativeRead B.clock j false z - (H j).freeValue z - b =
      nativeRead B.clock j false z - ((H j).freeValue z + b) by ring]
    exact hEnergy'
  have hDate := hDatesR i t ht
  have hFollows : motion B.clock.s B.Y.path.symbols R (B.Y.path.z i R) t := by
    cases i
    · exact hFalse t hDate
    · exact hTrue t hDate
  have hTransfer := registeredNativeRead_amplitude_le B.clock hR j hFollows.2.1 hy
  have hTransfer' : |nativeRead B.clock j true zFit - nativeRead B.clock j true z| ≤ (Camp : ℝ) / R :=
    hTransfer.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hAmp i t hDate) hR.le) (by positivity)).trans hTransferRate)
  have hFitted : |nativeRead B.clock j true zFit - b| ≤ δ := by
    refine (abs_sub_le _ (nativeRead B.clock j true z) _).trans
      ((add_le_add hTransfer' hFra').trans_eq ?_)
    dsimp only [δ, e]
    ring
  have hRef : |nativeRead B.clock j true z - b| ≤ δ := by
    refine hFra'.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ (Camp : ℝ) / R)).trans_eq ?_)
    dsimp only [δ, e]
    ring
  exact ⟨abs_le.mp hEnergy', abs_le.mp hRef, abs_le.mp hFitted⟩

end Registered

end QG.Scalar.Integration
