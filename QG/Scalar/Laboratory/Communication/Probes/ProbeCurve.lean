import QG.Scalar.Laboratory.Communication.Probes.ProbeOrbit
import QG.Scalar.Laboratory.Communication.Probes.QuadraticContinuity
import QG.Scalar.Laboratory.Communication.Probes.GraphCurve
import QG.Scalar.Laboratory.Communication.Apertures.CoherentLine

/-! Holomorphic coherent input in the maximal graph of each
summand of a split probe. The diagonal norm comes from the three
orthogonal components on the displaced vacuum. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

theorem continuous_parts (X : ProbeTerm) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    Continuous (fun z : ℂ => pairAmp (X.direction (a + z • b)) (X.direction (a + z • b))) ∧
      Continuous (fun z : ℂ => X.amount (a + z • b)) := by
  cases X with
  | ordinary d hd =>
    simp only [direction]
    refine ⟨continuous_const, ?_⟩
    simp only [amount, pair_add_left ha (amplitude_smul _ hb) hd, pair_smul_left]
    exact continuous_const.mul (Complex.continuous_im.comp
      (continuous_const.add (Complex.continuous_conj.mul continuous_const)))
  | wick P => exact quadratic_continuous P ha hb

theorem curve {X : ProbeTerm} {A : Shear c} {S : Sectors H} {B : WhiteBasis}
    {q : H.E} (ho : X.HasOrbit A S B q) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    ∃ U : ℂ → H.E, Differentiable ℂ U ∧
      ∀ z : ℂ, Graph (X.spectrum A S B).operator (S.expVec (a + z • b)) (U z) ∧
        OrbitColumn S (a + z • b) (X.direction (a + z • b)) (X.amount (a + z • b)) q (U z) := by
  have hk (z : ℂ) := amplitude_add ha (amplitude_smul z hb)
  choose U hG hO using fun z => ho (a + z • b) (hk z)
  refine ⟨U, ?_, fun z => ⟨hG z, hO z⟩⟩
  have hE := coherent_line S ha hb
  refine differentiable_graph (X.spectrum A S B) hE ?_ hG
  have hNorm (z : ℂ) : ‖U z‖ ^ 2 =
      ((⟪q,q⟫_ℂ + pairAmp (X.direction (a + z • b)) (X.direction (a + z • b)) +
        (X.amount (a + z • b) : ℂ) * X.amount (a + z • b)) *
        ⟪S.expVec (a + z • b), S.expVec (a + z • b)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), (hO z).gram (hO z), S.coherent_pair (hk z) (hk z)]
    rfl
  simp_rw [hNorm]
  obtain ⟨hd, hm⟩ := X.continuous_parts ha hb
  have hm' := Complex.continuous_ofReal.comp hm
  exact Complex.continuous_re.comp (((continuous_const.add hd).add (hm'.mul hm')).mul
    (hE.continuous.inner (𝕜 := ℂ) hE.continuous))

end QG.Scalar.Measurements.Laboratory.ProbeTerm
