import QG.Scalar.Geometry.CalibrationNative.PhysicalSharpFractionOrbit
import QG.Scalar.Geometry.CalibrationNative.PhysicalAngularSymbol
import QG.Scalar.Geometry.CalibrationNative.PhysicalFractionLegGraph
import QG.Scalar.Fields.Energy.Traces.RegularCoherentFree
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows

/-! Ordinary number graph bounds for the transported active-energy fit.
The two diagonal cutoffs and the free part have no graph loss. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalFitOrdinaryOrbit
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair NativeTranslatedPairFit PhysicalFractionNumberPhase
open PhysicalNumberOrbitGraph PhysicalSharpFractionOrbit PhysicalAngularSymbol
open private phase_wave from QG.Scalar.Geometry.CalibrationNative.PhysicalFractionNumberPhase
open private phase_symm from QG.Scalar.Geometry.CalibrationNative.PhysicalSharpFractionOrbit
open private graph_wave from QG.Scalar.Geometry.CalibrationNative.PhysicalFractionLegGraph
open private regularFitFreeObservable regularFitFreeSymbol regularFitFreeSymbol_borel from
  QG.Scalar.Fields.Energy.Traces.RegularCoherentFree

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

private theorem shell_graph {X : Type} [MeasurableSpace X] (D : ShellObservable X)
    {q : X → ℂ} (hq : IsBoundedBorel q) {g : ℝ → ℂ} (hg : Measurable g)
    {v w : H.E} (hv : Graph (F.number.mult g) v w) :
    let T := (D.spectral (NativeAntiWickOperator.sectors F)).bounded q
    Graph (F.number.mult g) (T v) (T w) := by
  intro T
  apply (graph_wave F hg _ _).mpr
  intro n
  let S := NativeAntiWickOperator.sectors F
  filter_upwards [(graph_wave F hg _ _).mp hv n,
    D.spectral_bounded S hq n v, D.spectral_bounded S hq n w] with k hw hv₁ hw₁
  change F.wave n (T v) k = q (D.value n k) • F.wave n v k at hv₁
  change F.wave n (T w) k = q (D.value n k) • F.wave n w k at hw₁
  rw [hw₁, hv₁, hw, smul_comm]

private theorem shell_phase {X : Type} [MeasurableSpace X] (D : ShellObservable X)
    {q : X → ℂ} (hq : IsBoundedBorel q) (t : ℝ) (v : H.E) :
    let T := (D.spectral (NativeAntiWickOperator.sectors F)).bounded q
    T (numberPhase F t v) = numberPhase F t (T v) := by
  intro T
  let S := NativeAntiWickOperator.sectors F
  apply S.ext
  intro n
  filter_upwards [D.spectral_bounded S hq n (numberPhase F t v), D.spectral_bounded S hq n v,
    phase_wave F t n v, phase_wave F t n (T v)] with k ha hb hc hd
  change F.wave n (T (numberPhase F t v)) k = F.wave n (numberPhase F t (T v)) k
  change F.wave n (T (numberPhase F t v)) k =
    q (D.value n k) • F.wave n (numberPhase F t v) k at ha
  change F.wave n (T v) k = q (D.value n k) • F.wave n v k at hb
  rw [ha, hd, hc, hb, smul_comm]

private theorem wide_pair_orbit {ι : Type*} [Fintype ι]
    {r₀ : ℝ} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    {T : Op H} (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    (hT : ∀ t v, T (numberPhase F t v) = numberPhase F t (T v))
    {M C : Op H} (hM : HasDerivAt (fun t => conjugate (numberPhase F t) M) C 0) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let P := pairMiddle U (spatialTranslation_cont S hbar) A
    HasDerivAt (fun t => conjugate (numberPhase F t) (P M)) (P C) 0 := by
  intro S U P
  have hD := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hM
  change HasDerivAt (fun t => P (conjugate (numberPhase F t) M)) (P C) 0 at hD
  have he (t : ℝ) : conjugate (numberPhase F t) (P M) = P (conjugate (numberPhase F t) M) := by
    have h := fraction_pair_number_conj F T hA hT M (-t)
    change (numberPhase F (-t)).symm.toContinuousLinearEquiv.toContinuousLinearMap *
      fractionPairOperator M U (spatialTranslation_cont S hbar) A *
        (numberPhase F (-t)).toContinuousLinearEquiv.toContinuousLinearMap =
      fractionPairOperator ((numberPhase F (-t)).symm.toContinuousLinearEquiv.toContinuousLinearMap * M *
        (numberPhase F (-t)).toContinuousLinearEquiv.toContinuousLinearMap) U
        (spatialTranslation_cont S hbar) A at h
    rw [phase_symm, neg_neg, ← phase_symm F t] at h
    exact h
  rwa [← funext he] at hD

/-- The installed scalar fit with its literal wide pair and narrow outer
sandwich preserves each ordinary integer number graph. The only orbit
derivatives needed are those of the scalar anti-Wick middle. -/
theorem physical_fit_ordinary_graph (c : Constants) (band scale : ℝ) (h : ℝ → ℝ)
    (hh : Measurable h) (small wide : Plateau) (j m : ℕ)
    {ι : Type*} [Fintype ι] {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    {M : ℕ → Op H} {C : ℝ} (hM : ∀ k ≤ m, ‖M k‖ ≤ C)
    (hD : ∀ k < m, HasDerivAt (fun t => conjugate (numberPhase F t) (M k)) (M (k+1)) 0)
    {v w : H.E} (hv : Graph (F.number.power m) v w) :
    let S := NativeAntiWickOperator.sectors F
    let E := (activeObservable c band scale).spectral S
    let U := spatialTranslation S hbar
    let P := pairMiddle U (spatialTranslation_cont S hbar) A
    let free := regularCoherentFitFree S c band scale h hh wide j
    let T := small.window E j 1
    CountPairRealizes S (wide.window E j 1) scale probe A →
    F.number.graphBound m ((T * (free + P (M 0)) * T) v)
      ((‖free‖ + 2^m * (C * (∑ i, ∑ k, ‖A i k‖ ^ 2))) * ‖w‖) := by
  intro S E U P free T hA
  have hT : ‖T‖ ≤ 1 := (plateauWindow_spec small E j 1).2.2.1
  have hTg {v w : H.E} (hG : Graph (F.number.power m) v w) :
      Graph (F.number.power m) (T v) (T w) :=
    shell_graph F (activeObservable c band scale) (plateauWindow_borel small j 1) (powerMeas m) hG
  have hFree : Graph (F.number.power m) (free (T v)) (free (T w)) :=
    shell_graph F (regularFitFreeObservable c band scale h hh)
      (regularFitFreeSymbol_borel wide j) (powerMeas m) (hTg hv)
  have hPhase : ∀ t z, wide.window E j 1 (numberPhase F t z) =
      numberPhase F t (wide.window E j 1 z) :=
    shell_phase F (activeObservable c band scale) (plateauWindow_borel wide j 1)
  obtain ⟨z, hz, hZ⟩ := physical_number_graph_of_orbit_derivatives F m (B := fun k => P (M k))
    (C := C * (∑ i, ∑ k, ‖A i k‖ ^ 2))
    (fun k hk => by
      calc
        ‖P (M k)‖ ≤ ‖M k‖ * (∑ i, ∑ k, ‖A i k‖ ^ 2) := by
          change ‖fractionPairOperator (M k) U (spatialTranslation_cont S hbar) A‖ ≤ _
          simpa only [← Finset.mul_sum] using fractionPairOperator_norm_le (M k) U
            (spatialTranslation_cont S hbar) A
        _ ≤ _ := mul_le_mul_of_nonneg_right (hM k hk) (by positivity))
    (fun k hk => wide_pair_orbit F hA hPhase (hD k hk)) (hTg hv)
  have hSum : Graph (F.number.power m) ((free + P (M 0)) (T v)) (free (T w) + z) :=
    graphMem.mpr ((F.number.power m).graph.add_mem (graphMem.mp hFree) (graphMem.mp hz))
  refine ⟨T (free (T w) + z), hTg hSum, ?_⟩
  have hTW : ‖T w‖ ≤ ‖w‖ := (T.le_of_opNorm_le hT w).trans_eq (one_mul _)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hM 0 (Nat.zero_le _))
  calc
    _ ≤ ‖free (T w) + z‖ := (T.le_of_opNorm_le hT _).trans_eq (one_mul _)
    _ ≤ ‖free (T w)‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖free‖ * ‖T w‖ + (2^m * (C * (∑ i, ∑ k, ‖A i k‖ ^ 2))) * ‖T w‖ :=
      add_le_add (free.le_opNorm _) hZ
    _ = (‖free‖ + 2^m * (C * (∑ i, ∑ k, ‖A i k‖ ^ 2))) * ‖T w‖ := by rw [add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hTW (by positivity)

/-- The two exact spatial wave contracts use the same probe kernel and
normalization. In either one the incoming cutoff is the wide energy window. -/
private theorem regularCutPair_countPair {ι : Type*} (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) (A : RegularCutPairAnalysis H ι)
    (hA : RegularCutPairRealizes (NativeAntiWickOperator.sectors F) c s j wide probe A) :
    let S := NativeAntiWickOperator.sectors F
    let E := (activeObservable c (s.band j) (r j)).spectral S
    CountPairRealizes S (wide.window E j 1) (r j) probe A := by
  intro S E i k v
  filter_upwards [hA i k v] with y hy
  intro n
  filter_upwards [hy n] with q hq
  exact funext hq

private theorem transported_pair_eq {ι : Type*} [Fintype ι]
    (hhbar : 0 < hbar) (M : Op H) (A : RegularCutPairAnalysis H ι) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    (∑ i, ∑ k, regularTransportedPairOperator S hbar hhbar M (A i k) (A i k)) =
      fractionPairOperator M U (spatialTranslation_cont S hbar) A := by
  intro S U
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  simp only [sum_apply, inner_sum, regularTransportedPairOperator_entry,
    fractionPairOperator_entry]
  rfl

/-- Exact ordinary graph estimate for the wide transported fit in the
narrow energy sandwich. The given middle jet starts with the coherent
integral of the installed local symbol. -/
theorem transported_fit_ordinary_graph (hhbar : 0 < hbar) (c : Constants) (s : Schedule)
    (j m : ℕ) (h : ℝ → ℝ) (hh : Measurable h) (small wide : Plateau)
    (Q : DS.Modes) (B : NativeAntiWickCoherent.MeshSpace Q → ℝ)
    (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    {ι : Type*} [Fintype ι] {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    {M : ℕ → Op H} {C : ℝ}
    (hM₀ : M 0 = regularCoherentIntegral (NativeAntiWickOperator.sectors F) Q _
      (regularFitLocalSymbol_integrable Q (by unfold r; positivity : r j ≠ 0) hB hcomp))
    (hM : ∀ k ≤ m, ‖M k‖ ≤ C)
    (hD : ∀ k < m, HasDerivAt (fun t => conjugate (numberPhase F t) (M k)) (M (k+1)) 0)
    {v w : H.E} (hv : Graph (F.number.power m) v w) :
    let S := NativeAntiWickOperator.sectors F
    let E := (activeObservable c (s.band j) (r j)).spectral S
    let T := small.window E j 1
    let K := regularTransportedEnergyFitSeed S Q c s j hbar hhbar h hh wide B hB hcomp A
    let free := regularCoherentFitFree S c (s.band j) (r j) h hh wide j
    RegularCutPairRealizes S c s j wide probe A →
      F.number.graphBound m ((T * K * T) v)
        ((‖free‖ + 2^m * (C * (∑ i, ∑ k, ‖A i k‖ ^ 2))) * ‖w‖) := by
  intro S E T K free hA
  have hK : K = free + fractionPairOperator (M 0) (spatialTranslation S hbar)
      (spatialTranslation_cont S hbar) A := by
    rw [show K = regularTransportedEnergyFitSeed S Q c s j hbar hhbar h hh wide B hB hcomp A from rfl,
      regularTransportedEnergyFitSeed_eq, ← hM₀, transported_pair_eq F hhbar]
  rw [hK]
  exact physical_fit_ordinary_graph F c (s.band j) (r j) h hh small wide j m hM hD hv
    (regularCutPair_countPair F c s j wide probe A hA)

/-- The symbol read in the unscaled coherent coordinates of the middle. -/
def fitSymbol (Q : DS.Modes) (scale : ℝ)
    (B : NativeAntiWickCoherent.MeshSpace Q → ℝ) (f : Amp) : ℝ :=
  regularFitLocalSymbol Q scale B (scale⁻¹ • NativeAntiWickCoherent.label Q f)

/-- For the installed coherent middle, the quantities to estimate are
the angular derivatives of its exact scaled deconvolved symbol. -/
theorem fitted_middle_angular_orbit (Q : DS.Modes) {scale : ℝ} (hscale : scale ≠ 0)
    (B : NativeAntiWickCoherent.MeshSpace Q → ℝ) (hB : ContDiff ℝ 2 B)
    (hcomp : HasCompactSupport B)
    (hSmooth : ∀ k : ℕ, ContDiff ℝ k (fun z => fitSymbol Q scale B (Q.vector z)))
    (hSupport : HasCompactSupport (fun z => fitSymbol Q scale B (Q.vector z))) :
    ∃ M : ℕ → Op H,
      M 0 = regularCoherentIntegral (NativeAntiWickOperator.sectors F) Q _
        (regularFitLocalSymbol_integrable Q hscale hB hcomp) ∧
      (∀ k, HasDerivAt (fun t => conjugate (numberPhase F t) (M k)) (M (k+1)) 0) ∧
      ∀ k C, 0 ≤ C → (∀ z, |angularSymbols Q (fitSymbol Q scale B) k (Q.vector z)| ≤ C) →
        ‖M k‖ ≤ C := by
  let S := NativeAntiWickOperator.sectors F
  let f := fitSymbol Q scale B
  let g := fun z => f (Q.vector z)
  have hg := (hSmooth 0).continuous
  have hW := NativeAntiWickOperator.exact_entries (S.fock 1) Q g hg hSupport f (fun _ => rfl)
  have hEq : NativeAntiWickOperator.operator (S.fock 1) Q g hg hSupport =
      regularCoherentIntegral S Q _ (regularFitLocalSymbol_integrable Q hscale hB hcomp) := by
    unfold NativeAntiWickOperator.operator
    have hw : regularCoherentWeight Q 1 g =
        regularCoherentWeight Q scale (regularFitLocalSymbol Q scale B) := by
      funext z
      simp [regularCoherentWeight, g, f, fitSymbol, NativeAntiWickCoherent.label_vector]
    simp only [hw]
    rfl
  rw [hEq] at hW
  obtain ⟨M, hM, _, hD, hNorm⟩ := quantized_angular_orbit F Q hW hSmooth hSupport
  exact ⟨M, hM, hD, hNorm⟩

end QG.Scalar.Geometry.PhysicalFitOrdinaryOrbit
