import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
import QG.Scalar.Geometry.CalibrationNative.NativeCountPairInstalled
import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedPairFit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Number-phase covariance of the exact two-leg translated fraction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.PhysicalFractionNumberPhase

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Removal
open NativeCountPair NativeFractionPairOperator NativeTranslatedPairFit
open QG.Scalar.Fields
open private number_bounded_wave from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private expVec_eq from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator

variable {H : Hilbert} {hbar : ℝ}

def numberPhase (F : Fock H hbar) (t : ℝ) : Unitary H H :=
  unitaryPhase F.number (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem phase_wave (F : Fock H hbar) (t : ℝ) (n : ℕ) (v : H.E) :
    F.wave n (numberPhase F t v) =ᵐ[volume] fun k => wave t n • F.wave n v k :=
  number_bounded_wave F (waveBB t) n v

/-- Every physical count multiplier commutes with the number phase. -/
theorem count_multiplier_phase (F : Fock H hbar) {s : ℝ → ℂ} (hs : IsBoundedBorel s)
    (t : ℝ) (v : H.E) :
    F.number.bounded s (numberPhase F t v) = numberPhase F t (F.number.bounded s v) := by
  change F.number.bounded s (F.number.bounded (wave t) v) =
    F.number.bounded (wave t) (F.number.bounded s v)
  rw [boundedMul _ hs (waveBB t), boundedMul _ (waveBB t) hs, mul_comm]

/-- This discharges the commutation premise for the installed sharp count cap. -/
theorem count_projection_phase (F : Fock H hbar) {B : Set ℝ} (hB : MeasurableSet B)
    (t : ℝ) (v : H.E) :
    F.number.P B (numberPhase F t v) = numberPhase F t (F.number.P B v) := by
  rw [← boundedInd _ hB]
  exact count_multiplier_phase F (indBB hB) t v

/-- Rotation preserves the installed number graph at every real order. -/
theorem numberPhase_graphBound (F : Fock H hbar) (t p : ℝ) (v : H.E) (C : ℝ) :
    F.number.graphBound p (numberPhase F t v) C ↔ F.number.graphBound p v C := by
  have h : Transported F.number F.number (numberPhase F t) := by
    intro B hB w
    exact (count_projection_phase F hB t w).symm
  exact (transportBound h p v C).symm

private theorem wave_add_value (t a b : ℝ) : wave t (a+b) = wave t a * wave t b := by
  unfold wave
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem pair_phase (t : ℝ) (u v : Amp) :
    pairAmp (wave t 1 • u) (wave t 1 • v) = pairAmp u v := by
  rw [pair_smul_left, pair_smul_right, ← mul_assoc, Complex.conj_mul',
    waveNorm, Complex.ofReal_one, one_pow, one_mul]

/-- The phase rotates the one-particle label on the original exponential vectors. -/
theorem numberPhase_expVec (F : Fock H hbar) (t : ℝ) {g : Amp} (hg : Amplitude g) :
    numberPhase F t (F.expVec g) = F.expVec (wave t 1 • g) := by
  have hPow (n : ℕ) : wave t n = (wave t 1)^n := by
    induction n with
    | zero => simp [wave]
    | succ n ih => rw [Nat.cast_succ, wave_add_value, ih, pow_succ]
  apply (NativeAntiWickOperator.sectors F).ext
  intro n
  filter_upwards [phase_wave F t n (F.expVec g), F.exponential g hg n,
    F.exponential _ (amplitude_smul (wave t 1) hg) n] with k hPhase hLeft hRight
  change F.wave n (numberPhase F t (F.expVec g)) k =
    F.wave n (F.expVec (wave t 1 • g)) k
  rw [hPhase, hLeft, hRight]
  funext i
  simp only [hPow, Pi.smul_apply, smul_eq_mul, exponentialSector, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

/-- Number rotation conjugates the original Weyl displacement by rotating its label. -/
theorem numberPhase_displacement (F : Fock H hbar) (t : ℝ) {f : Amp} (hf : Amplitude f)
    (v : H.E) :
    numberPhase F t (F.D f v) = F.D (wave t 1 • f) (numberPhase F t v) := by
  let L (U : Unitary H H) : Op H := U.toContinuousLinearEquiv.toContinuousLinearMap
  let e := fun g : {g : Amp // Amplitude g} => F.expVec g.1
  have hTotal : Total e := by
    apply (totalSpan e).mpr
    rw [show Set.range e = F.expVec '' {f | Amplitude f} by
      ext z
      exact ⟨fun ⟨g, h⟩ => ⟨g.1, g.2, h⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩]
    exact F.total
  have hOp : L (numberPhase F t) * L (F.D f) =
      L (F.D (wave t 1 • f)) * L (numberPhase F t) := by
    apply onTotal hTotal
    intro g
    change numberPhase F t (F.D f (F.expVec g.1)) =
      F.D (wave t 1 • f) (numberPhase F t (F.expVec g.1))
    rw [F.ordinary _ _ hf g.2, map_smul, numberPhase_expVec F t (amplitude_add hf g.2),
      numberPhase_expVec F t g.2,
      F.ordinary _ _ (amplitude_smul _ hf) (amplitude_smul _ g.2), smul_add]
    rw [pair_phase, pair_phase]
  exact congrArg (fun M : Op H => M v) hOp

/-- The exact physical pair analysis has charge minus two. The phase of
the incoming occupation is the outgoing phase times the two-leg phase. -/
theorem countPair_number_phase (F : Fock H hbar) (T : Op H)
    {r₀ : ℝ} {ι : Type*} [Fintype ι] {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    (hT : ∀ t v, T (numberPhase F t v) = numberPhase F t (T v))
    (t : ℝ) (i k : ι) (v : H.E) :
    ∀ᵐ y : Space3 ∂volume,
      A i k (numberPhase F t v) y = wave t 2 • numberPhase F t (A i k v y) := by
  let S := NativeAntiWickOperator.sectors F
  let Q := numberPhase F t
  filter_upwards [hA i k (Q v), hA i k v] with y hy' hy
  apply S.ext
  intro n
  have hWave : S.wave (2+n) (T (Q v)) =ᵐ[volume]
      fun q => wave t (2+n) • S.wave (2+n) (T v) q := by
    rw [hT]
    have h := phase_wave F t (2+n) (T v)
    change S.wave (2+n) (Q (T v)) =ᵐ[volume]
      fun q => wave t (↑(2+n : ℕ)) • S.wave (2+n) (T v) q at h
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  have hRows := countContract_ae (d := 2) (n := n) (P := fun a x =>
    S.wave (2+n) (T (Q v)) (join a x).1 (join a x).2 =
      (wave t (2+n) • S.wave (2+n) (T v) (join a x).1) (join a x).2)
    (ae_join (d := 2) (n := n) hWave)
  have hQ : S.wave n (Q (A i k v y)) =ᵐ[volume]
      fun q => wave t n • S.wave n (A i k v y) q := phase_wave F t n (A i k v y)
  filter_upwards [hy' n, hy n, hRows, hQ,
    S.wave_smul n (wave t 2) (Q (A i k v y))] with q hIn hOut hR hV hS
  simp only [Pi.smul_apply] at hS
  change S.wave n (A i k v y) q = _ at hOut
  rw [hS, hIn, hV, hOut]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← wave_add_value, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hR p] with a ha
  simp only [Removal.raw, Pi.smul_apply, smul_eq_mul] at ha ⊢
  rw [ha]
  ring

/-- Spatial translation and the original number phase commute on every
wave, with no restriction to coherent vectors. -/
theorem spatialTranslation_number_phase (F : Fock H hbar) (t : ℝ) (y : Space3) (v : H.E) :
    spatialTranslation (NativeAntiWickOperator.sectors F) hbar y (numberPhase F t v) =
    numberPhase F t (spatialTranslation (NativeAntiWickOperator.sectors F) hbar y v) := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar y
  let Q := numberPhase F t
  apply S.ext
  intro n
  have hU₁ := S.charge_bounded (hbar := hbar) (charBB hbar (0,y)) n (Q v)
  have hU₂ := S.charge_bounded (hbar := hbar) (charBB hbar (0,y)) n v
  have hQ₁ : S.wave n (Q v) =ᵐ[volume] fun q => wave t n • S.wave n v q := phase_wave F t n v
  have hQ₂ : S.wave n (Q (U v)) =ᵐ[volume] fun q => wave t n • S.wave n (U v) q := phase_wave F t n (U v)
  change S.wave n (U (Q v)) =ᵐ[volume] _ at hU₁
  change S.wave n (U v) =ᵐ[volume] _ at hU₂
  change S.wave n (U (Q v)) =ᵐ[volume] S.wave n (Q (U v))
  filter_upwards [hU₁, hU₂, hQ₁, hQ₂] with q h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂, smul_comm]

/-- Conjugating the full translated fraction by the physical number phase
conjugates only its middle. The two scalar charge factors cancel in the
actual spatial pairing. -/
theorem fraction_pair_number_phase (F : Fock H hbar) (T : Op H)
    {r₀ : ℝ} {ι : Type*} [Fintype ι] {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    (hT : ∀ t v, T (numberPhase F t v) = numberPhase F t (T v))
    (M : Op H) (t : ℝ) (u v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let Q := numberPhase F t
    let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
    let L' := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ⟪Q u, fractionPairOperator M U (spatialTranslation_cont S hbar) A (Q v)⟫_ℂ =
      ⟪u, fractionPairOperator (L' * M * L) U (spatialTranslation_cont S hbar) A v⟫_ℂ := by
  dsimp only
  rw [fractionPairOperator_entry, fractionPairOperator_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards [countPair_number_phase F T hA hT t i k u,
    countPair_number_phase F T hA hT t i k v] with y hU hV
  rw [hU, hV, map_smul, map_smul,
    spatialTranslation_number_phase, spatialTranslation_number_phase,
    map_smul, inner_smul_left, inner_smul_right]
  have hCharge : conj (wave t 2) * wave t 2 = 1 := by
    rw [Complex.conj_mul', waveNorm, Complex.ofReal_one, one_pow]
  rw [← mul_assoc, hCharge, one_mul]
  let Q := numberPhase F t
  let l := spatialTranslation (NativeAntiWickOperator.sectors F) hbar y (A i k u y)
  let r := spatialTranslation (NativeAntiWickOperator.sectors F) hbar y (A i k v y)
  change ⟪Q l, M (Q r)⟫_ℂ = ⟪l, Q.symm (M (Q r))⟫_ℂ
  rw [← Q.inner_map_map l (Q.symm (M (Q r))), Q.apply_symm_apply]

/-- The covariance identity as an equality of bounded operators. -/
theorem fraction_pair_number_conj (F : Fock H hbar) (T : Op H)
    {r₀ : ℝ} {ι : Type*} [Fintype ι] {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    (hT : ∀ t v, T (numberPhase F t v) = numberPhase F t (T v))
    (M : Op H) (t : ℝ) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let Q := numberPhase F t
    let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
    let L' := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    L' * fractionPairOperator M U (spatialTranslation_cont S hbar) A * L =
      fractionPairOperator (L' * M * L) U (spatialTranslation_cont S hbar) A := by
  dsimp only
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  let Q := numberPhase F t
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let w := fractionPairOperator M U (spatialTranslation_cont S hbar) A (Q v)
  change ⟪u, Q.symm w⟫_ℂ = _
  rw [← Q.inner_map_map u (Q.symm w), Q.apply_symm_apply]
  exact fraction_pair_number_phase F T hA hT M t u v

/-- The number orbit on the displaced carrier rotates the displacement label
backward and conjugates the middle by the original number phase. -/
theorem displaced_fraction_pair_number_phase (F : Fock H hbar) (T : Op H)
    {r₀ : ℝ} {ι : Type*} [Fintype ι] {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    (hT : ∀ t v, T (numberPhase F t v) = numberPhase F t (T v))
    (M : Op H) (t : ℝ) {f : Amp} (hf : Amplitude f) (u v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let Q := numberPhase F t
    let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
    let L' := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let D := F.D (wave (-t) 1 • f)
    ⟪F.D f (Q u), fractionPairOperator M U (spatialTranslation_cont S hbar) A (F.D f (Q v))⟫_ℂ =
      ⟪D u, fractionPairOperator (L' * M * L) U (spatialTranslation_cont S hbar) A (D v)⟫_ℂ := by
  have hRotate (w : H.E) :
      numberPhase F t (F.D (wave (-t) 1 • f) w) = F.D f (numberPhase F t w) := by
    have hPhase : wave t 1 * wave (-t) 1 = 1 := by
      have h := congrFun (waveAdd t (-t)) 1
      rwa [add_neg_cancel, waveZero, Pi.mul_apply, Pi.one_apply, eq_comm] at h
    rw [numberPhase_displacement F t (amplitude_smul _ hf), smul_smul,
      hPhase, one_smul]
  dsimp only
  rw [← hRotate u, ← hRotate v]
  exact fraction_pair_number_phase F T hA hT M t _ _

/-- Transport of a displaced number-graph bound under number rotation.
The constants and order are preserved when both the centre and middle
are transformed. -/
theorem displaced_fraction_pair_graph_iff (F : Fock H hbar) (T : Op H)
    {r₀ : ℝ} {ι : Type*} [Fintype ι] {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    (hT : ∀ t v, T (numberPhase F t v) = numberPhase F t (T v))
    (M : Op H) (t p : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) (C : ℝ) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let Q := numberPhase F t
    let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
    let L' := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let D := F.D (wave (-t) 1 • f)
    F.number.graphBound p ((F.D f).symm
      (fractionPairOperator M U (spatialTranslation_cont S hbar) A (F.D f (Q v)))) C ↔
    F.number.graphBound p (D.symm
      (fractionPairOperator (L' * M * L) U (spatialTranslation_cont S hbar) A (D v))) C := by
  dsimp only
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let Q := numberPhase F t
  let Z := fractionPairOperator M U (spatialTranslation_cont S hbar) A
  let L : Op H := Q
  let L' : Op H := Q.symm
  let Z' := fractionPairOperator (L' * M * L) U (spatialTranslation_cont S hbar) A
  let D := F.D (wave (-t) 1 • f)
  have hOp : (F.D f).symm (Z (F.D f (Q v))) = Q (D.symm (Z' (D v))) := by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨w, rfl⟩ := Q.surjective u
    rw [Q.inner_map_map, ← (F.D f).inner_map_map (Q w), (F.D f).apply_symm_apply,
      ← D.inner_map_map w, D.apply_symm_apply]
    exact displaced_fraction_pair_number_phase F T hA hT M t hf w v
  change F.number.graphBound p ((F.D f).symm (Z (F.D f (Q v)))) C ↔
    F.number.graphBound p (D.symm (Z' (D v))) C
  rw [hOp, numberPhase_graphBound F]

/-- Conjugation of the native anti-Wick middle rotates its symbol on the
same mesh, preserving the Gaussian normalization and Lebesgue measure. -/
theorem antiWick_number_phase (F : Fock H hbar) (P : DS.Modes)
    {B : Amp → ℝ} {M : Op H} (hM : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P B M)
    (t : ℝ) :
    let Q := numberPhase F t
    let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
    let L' := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P (fun z => B (wave t 1 • z))
      (L' * M * L) := by
  let G := (NativeAntiWickOperator.sectors F).fock 1
  let Q := numberPhase F t
  let L : Op H := Q
  let L' : Op H := Q.symm
  change DS.antiWick G P _ (L' * M * L)
  have hL : star L = L' := Q.star_eq_symm
  refine ⟨hL ▸ hM.1.conjugate' L, ?_⟩
  intro f g hf hg
  let V := EuclideanSpace ℂ (Fin P.d)
  let a := wave t 1
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  let R : V ≃ₗᵢ[ℝ] V :=
    { (LinearEquiv.smulOfNeZero ℂ V a ha).restrictScalars ℝ with
      norm_map' := fun z => by change ‖a • z‖ = ‖z‖; rw [norm_smul, waveNorm, one_mul] }
  have hVector (z : V) : P.vector (R z) = a • P.vector z := by
    change P.vector (a • z) = _
    simp only [DS.Modes.vector, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a • z i) • P.b i = a • (z i • P.b i)
    exact smul_assoc a (z i) (P.b i)
  have hProject : P.project (a • g) = a • P.project g := by
    simp only [DS.Modes.project, pair_smul_right, mul_smul, Finset.smul_sum]
  have hSpectator : pairAmp (a • f) (a • g - P.project (a • g)) =
      pairAmp f (g - P.project g) := by
    rw [hProject, ← smul_sub]
    exact pair_phase t f (g - P.project g)
  let K (z : V) : ℂ := (B (P.vector z) : ℂ) * Complex.exp
    (pairAmp (a • f) (P.vector z) + pairAmp (P.vector z) (a • g) - (‖z‖ ^ 2 : ℝ)) /
      (Real.pi : ℂ) ^ P.d
  have hKernel (z : V) : K (R z) =
      (B (a • P.vector z) : ℂ) * Complex.exp
        (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ)) /
        (Real.pi : ℂ) ^ P.d := by
    unfold K
    rw [hVector, R.norm_map, pair_phase, pair_phase]
  obtain ⟨hInt, hEntry⟩ := hM.2 (a • f) (a • g) (amplitude_smul _ hf) (amplitude_smul _ hg)
  change Integrable K at hInt
  change ⟪G.expVec (a • f), M (G.expVec (a • g))⟫_ℂ =
    Complex.exp (pairAmp (a • f) (a • g - P.project (a • g))) * ∫ z, K z at hEntry
  have hRot {w : Amp} (hw : Amplitude w) : Q (G.expVec w) = G.expVec (a • w) := by
    change Q ((NativeAntiWickOperator.sectors F).expVec w) =
      (NativeAntiWickOperator.sectors F).expVec (a • w)
    rw [expVec_eq F hw, expVec_eq F (amplitude_smul _ hw), numberPhase_expVec F t hw]
  let Krot (z : V) := (B (a • P.vector z) : ℂ) * Complex.exp
    (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ)) /
      (Real.pi : ℂ) ^ P.d
  change Integrable Krot ∧
    ⟪G.expVec f, Q.symm (M (Q (G.expVec g)))⟫_ℂ =
      Complex.exp (pairAmp f (g - P.project g)) * ∫ z, Krot z
  rw [show Krot = K ∘ R from funext fun z => (hKernel z).symm]
  refine ⟨R.measurePreserving.integrable_comp_of_integrable hInt, ?_⟩
  rw [← Q.inner_map_map (G.expVec f) (Q.symm (M (Q (G.expVec g)))), Q.apply_symm_apply,
    hRot hf, hRot hg, hEntry, hSpectator]
  congr 1
  exact (R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding K).symm

end QG.Scalar.Geometry.PhysicalFractionNumberPhase
