import QG.Scalar.Measurements.Stations.Writing.StationFlagLevels
import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy
import QG.Boson.Products

/-! Lift the returned quadratics and their domains to the equipment and the retained writer. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.Recognition QG.Spectral QG.Witness QG.Canonical.StationFlags
open QG.Scalar.Laboratory (faceCombinedEnergy_exists)
open MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

variable {H K Y : Hilbert} {c : Constants} {x : Realized c} {w : Field x}

/-- The zero Hamiltonian is used solely for the spectator in a single
quadrature. The installed free spectrum of the equipment is independent. -/
theorem stationSpectrumOnLeft (J : Split H K Y) (A : Spectrum H) :
    ∃ B : Spectrum Y, (∀ t, B.bounded (wave t) = J.left.pull (A.bounded (wave t))) ∧
      ∀ a b z, Graph A.operator a z → Graph B.operator (J.pair a b) (J.pair z b) := by
  obtain ⟨ι, d, _⟩ := exists_hilbertBasis ℂ K.E
  let O := basisSpectrum d (fun _ => 0)
  have hO (t : ℝ) : O.bounded (wave t) = 1 := by
    apply onTotal (basisTotal d)
    intro i
    rw [(basisDiagonal d (fun _ => (0 : ℝ))).boundedAt (waveBB t) i]
    simp [wave]
  obtain ⟨B, _, hB⟩ := faceCombinedEnergy_exists J A O
  have h (t : ℝ) : B.bounded (wave t) = J.left.pull (A.bounded (wave t)) := by
    apply onTotal (pairTotal J)
    rintro ⟨a,b⟩
    rw [hB, hO, one_apply_eq_self, J.first]
  let U (C : Hilbert) (S : Spectrum C) (t : ℝ) := unitaryPhase S (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hA : Stone A (U H A) := stoneOfGroup _ (fun _ _ => rfl)
  have hY : Stone B (U Y B) := stoneOfGroup _ (fun _ _ => rfl)
  refine ⟨B, h, fun a b z ha => (hY.2 _ _).mp ?_⟩
  have hd := ((pairWith J b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hA.2 _ _).mpr ha)
  change HasDerivAt (fun t => pairWith J b (U H A t a)) (pairWith J b (Complex.I • z)) 0 at hd
  rw [map_smul] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change B.bounded (wave t) (J.pair a b) = J.pair (A.bounded (wave t) a) b
  rw [h, J.first]

variable {ι : Type} [Fintype ι] {lab : Apparatus x} {G : ℝ → AxisIndex ι → Amp}

/-- Use the same matrices before and after adding the writer equipment. -/
def stationCentralIdle (Q : Central (w := w) lab G) (S : Split lab.H K Y) : Q.Idle S where
  field i := (stationSpectrumOnLeft S (Q.field i)).choose
  weyl i := (stationSpectrumOnLeft S (Q.field i)).choose_spec.1
  onPair i := (stationSpectrumOnLeft S (Q.field i)).choose_spec.2

/-- Build the actual generator graphs from a symplectic coordinate frame
for the centre and the strong derivative, on the given laboratory. -/
def stationCentral (w : Field x) (lab : Apparatus x) (G : ℝ → AxisIndex ι → Amp)
    {n : ℕ} (f : AxisIndex (Fin n) → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (A D : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ)
    (hA : ∀ j, G 0 j =ᵐ[volume] ∑ i, A i j • f i)
    (hD : ∀ j, L2Limit (𝓝[≠] (0 : ℝ)) (fun s => s⁻¹ • (G s j - G 0 j))
      (∑ i, D i j • f i)) : Central (w := w) lab G where
  modes := n
  ambient := f
  symplectic := hf
  position := A
  velocity := D
  central := hA
  derivative := hD
  field i := (stationSpectrumOnLeft lab.split (w.freeΦ (Real.sqrt 2 • f i))).choose
  weyl i t := by
    have hi : Amplitude (f i) := by
      rcases i with ⟨i,_|_⟩
      · exact (hf.1 i).1
      · exact (hf.1 i).2
    have hs : Amplitude (Real.sqrt 2 • f i) :=
      Complex.coe_smul (Real.sqrt 2) (f i) ▸ QG.Boson.amplitude_smul _ hi
    have he : (w.freeΦ (Real.sqrt 2 • f i)).bounded (wave t) =
        unitaryOp (x.F.D ((Real.sqrt 2*t) • f i)) := by
      rw [mul_comm (Real.sqrt 2) t, mul_smul]
      exact ContinuousLinearMap.ext fun v => ((w.ordinary _ hs).1 t v).symm
    exact ((stationSpectrumOnLeft lab.split (w.freeΦ (Real.sqrt 2 • f i))).choose_spec.1 t).trans
      (congrArg lab.split.left.pull he)
  onProduct i := (stationSpectrumOnLeft lab.split (w.freeΦ (Real.sqrt 2 • f i))).choose_spec.2

end QG.Scalar.Measurements.Stations
