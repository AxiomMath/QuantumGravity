import QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedEmbedding
import QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedFock
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveSupport

/-! The original physical Fock space embeds isometrically in the literal
tagged symmetric Fock space. The original one-body symbols are pulled
back along the momentum projection, so their spectral cuts transport. -/

noncomputable section

open Filter MeasureTheory Set Finsupp
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.TaggedCubes

open QG.ScalarModel QG.Boson QG.Recognition

variable {ι : Type} (C : TaggedCubes ι) [Countable ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

abbrev fock : Hilbert := TaggedFock.hilbert C.momentumMeasure

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

private abbrev ValidAmp := {f : Amp // Amplitude f}

private def taggedCoherent (f : ValidAmp) : C.fock.E :=
  TaggedFock.coherent C.momentumMeasure (C.scalarCopy_memLp f.property)

private theorem originalCoherent_total : Total (fun f : ValidAmp => F.expVec f) := by
  apply (totalSpan _).mpr
  suffices Set.range (fun f : ValidAmp => F.expVec f) = F.expVec '' {f | Amplitude f} by
    rw [this]
    exact F.total
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, f.property, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩

private theorem coherent_gram :
    Matrix.gram ℂ (fun f : ValidAmp => F.expVec f) = Matrix.gram ℂ C.taggedCoherent := by
  ext f g
  change ⟪F.expVec f, F.expVec g⟫_ℂ = ⟪C.taggedCoherent f, C.taggedCoherent g⟫_ℂ
  rw [faceFock_exp_pair F f.property g.property]
  have h := TaggedFock.coherent_inner C.momentumMeasure
    (C.scalarCopy_memLp f.property) (C.scalarCopy_memLp g.property)
  rw [C.scalarCopy_pair f.property g.property] at h
  exact h.symm

/-- The passive enlargement of the original Fock space by the cube copies. -/
def fockEmbed : Iso H C.fock :=
  (linearCombination ℂ C.taggedCoherent).extendOfIsometry (originalCoherent_total F)
    fun a => (QG.Registration.combination_norm (C.coherent_gram F) a).symm

theorem fockEmbed_coherent {f : Amp} (hf : Amplitude f) :
    C.fockEmbed F (F.expVec f) =
      TaggedFock.coherent C.momentumMeasure (C.scalarCopy_memLp hf) := by
  have h := LinearMap.extendOfIsometry_eq (e := linearCombination ℂ (fun g : ValidAmp => F.expVec g))
    (linearCombination ℂ C.taggedCoherent) (originalCoherent_total F)
    (fun a => (QG.Registration.combination_norm (C.coherent_gram F) a).symm)
    (single (⟨f, hf⟩ : ValidAmp) (1 : ℂ))
  change C.fockEmbed F (F.expVec f) = C.taggedCoherent ⟨f, hf⟩
  simpa only [linearCombination_single, one_smul, fockEmbed] using h

/-- On coherent waves every particle has the literal copied amplitude and
its original momentum, with the standard Fock factorial. -/
theorem fockEmbed_coherent_rep {f : Amp} (hf : Amplitude f) (n : ℕ) :
    TaggedFock.coordinates C.momentumMeasure n (C.fockEmbed F (F.expVec f)) =ᵐ[
      TaggedFock.shellMeasure C.momentumMeasure n] TaggedFock.expShell (C.scalarCopy f) n := by
  rw [C.fockEmbed_coherent F hf]
  exact TaggedFock.coherent_rep C.momentumMeasure (C.scalarCopy_memLp hf) n

/-- A physical symbol is evaluated at the original momentum of every tag. -/
def copySymbol (b : Space3 → ℝ) (x : Point ι) : ℝ := b x.2

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem measurable_copySymbol {b : Space3 → ℝ} (hb : Measurable b) :
    Measurable (copySymbol (ι := ι) b) :=
  hb.comp measurable_snd

def copiedSpectrum {b : Space3 → ℝ} (hb : Measurable b) : Spectrum C.fock :=
  TaggedFock.spectrum C.momentumMeasure (measurable_copySymbol hb)

theorem fockEmbed_phase {b : Space3 → ℝ} (hb : Measurable b) (t : ℝ) (v : H.E) :
    (C.copiedSpectrum hb).bounded (wave t) (C.fockEmbed F v) =
      C.fockEmbed F ((faceStepEnergy F hb).bounded (wave t) v) := by
  let E := (C.fockEmbed F).toContinuousLinearMap
  let L := (C.copiedSpectrum hb).bounded (wave t)
  let R := (faceStepEnergy F hb).bounded (wave t)
  have he : L.comp E = E.comp R := by
    apply onTotal (originalCoherent_total F)
    intro f
    change (C.copiedSpectrum hb).bounded (wave t) (C.fockEmbed F (F.expVec f)) =
      C.fockEmbed F ((faceStepEnergy F hb).bounded (wave t) (F.expVec f))
    rw [C.fockEmbed_coherent F f.property, faceStepEnergy_exp F hb t f.property,
      C.fockEmbed_coherent F (faceStepPhase_valid hb t f.property),
      copiedSpectrum, TaggedFock.coherent_phase]
    apply TaggedFock.ext C.momentumMeasure
    intro n
    filter_upwards [TaggedFock.coherent_rep C.momentumMeasure
        (TaggedFock.phase_valid C.momentumMeasure (measurable_copySymbol hb) t
          (C.scalarCopy_memLp f.property)) n,
      TaggedFock.coherent_rep C.momentumMeasure (C.scalarCopy_memLp
        (faceStepPhase_valid hb t f.property)) n] with x hx hy
    rw [hx, hy]
    congr 1
    funext p
    exact (C.copy_phase b t f p.1.1 p.2 p.1.2).symm
  exact DFunLike.congr_fun he v

theorem fockEmbed_cut {b : Space3 → ℝ} (hb : Measurable b) {s : Set ℝ} (hs : MeasurableSet s)
    (v : H.E) (hv : (faceStepEnergy F hb).P s v = v) :
    (C.copiedSpectrum hb).P s (C.fockEmbed F v) = C.fockEmbed F v :=
  oneDateSpectralCut_lift_fixed (C.fockEmbed F) _ _ (C.fockEmbed_phase F hb) hs v hv

/-- A cube step is constant in momentum and polarization at a fixed tag. -/
def cubeSymbol (q : ι → ℝ) (x : Point ι) : ℝ := q x.1.1

private theorem measurable_cubeSymbol (q : ι → ℝ) : Measurable (cubeSymbol q) := by
  exact (measurable_of_countable q).comp (measurable_fst.comp measurable_fst)

def cubeSpectrum (q : ι → ℝ) : Spectrum C.fock :=
  TaggedFock.spectrum C.momentumMeasure (measurable_cubeSymbol q)

/-- The cube minimum and the exceptional-cube indicator use this same
domination transport. It needs the comparison only on each physical cube. -/
theorem fockEmbed_cubeCut {b : Space3 → ℝ} (hb : Measurable b) (q : ι → ℝ)
    (hq : ∀ Q k, k ∈ C.cube Q → q Q ≤ b k) (W : ℝ)
    (v : H.E) (hv : (faceStepEnergy F hb).P (Iic W) v = v) :
    (C.cubeSpectrum q).P (Iic W) (C.fockEmbed F v) = C.fockEmbed F v := by
  apply TaggedFock.spectrum_cut_mono C.momentumMeasure
    (measurable_cubeSymbol q) (measurable_copySymbol hb) _ W _ (C.fockEmbed_cut F hb measurableSet_Iic v hv)
  filter_upwards [C.ae_onCube] with x hx
  exact hq x.1.1 x.2 hx

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The physical cube minimum compares to frequency throughout the cube. -/
theorem cubeMinimum_le (Q : ι) {k : Space3} (hk : k ∈ C.cube Q) :
    sInf ((fun p : Space3 => ‖p‖) '' C.cube Q) ≤ ‖k‖ :=
  csInf_le ⟨0, by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg p⟩ ⟨k, hk, rfl⟩

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- An exceptional tag can fire only when its copied physical momentum
passes the same threshold. The tag's assigned lower bound may be the
cube minimum or a smaller frequency floor. -/
theorem exceptional_le {q : ι → ℝ} (hq : ∀ Q k, k ∈ C.cube Q → q Q ≤ ‖k‖)
    (D : ℝ) (Q : ι) {k : Space3} (hk : k ∈ C.cube Q) :
    (if D < q Q then (1 : ℝ) else 0) ≤ if D < ‖k‖ then 1 else 0 := by
  by_cases h : D < q Q
  · rw [ite_eq_left h, ite_eq_left (h.trans_le (hq Q k hk))]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

section Modes

variable {I : Type} [Fintype I] (tag : I → ι × Fin 3) (g : I → Space3 → ℂ)

def modeWave (c : I → ℂ) (x : Point ι) : ℂ :=
  ∑ i, c i * taggedMode (tag i) (g i) x

theorem modeWave_memLp
    (hg : ∀ i, MemLp (g i) 2 ((volume : Measure Space3).restrict (C.cube (tag i).1)))
    (c : I → ℂ) : MemLp (modeWave tag g c) 2 C.momentumMeasure :=
  memLp_finsetSum _ fun i _ => (C.taggedMode_memLp (tag i) (hg i)).const_mul (c i)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem modeWave_phase (q : ι → ℝ) (t : ℝ) (c : I → ℂ) :
    TaggedFock.phase (cubeSymbol q) t (modeWave tag g c) =
      modeWave tag g (fun i => wave t (q (tag i).1) * c i) := by
  funext x
  simp only [TaggedFock.phase, modeWave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x.1 = tag i
  · simp only [taggedMode, h, cubeSymbol, mul_assoc]
  · simp [taggedMode, h]

/-- Every selected mode keeps its tagged cube price under the full Fock
phase, even when two selected cubes overlap in physical momentum. -/
theorem modeWave_coherent_phase
    (hg : ∀ i, MemLp (g i) 2 ((volume : Measure Space3).restrict (C.cube (tag i).1)))
    (q : ι → ℝ) (t : ℝ) (c : I → ℂ) :
    (C.cubeSpectrum q).bounded (wave t) (TaggedFock.coherent C.momentumMeasure
      (C.modeWave_memLp tag g hg c)) =
      TaggedFock.coherent C.momentumMeasure
        (C.modeWave_memLp tag g hg (fun i => wave t (q (tag i).1) * c i)) := by
  rw [cubeSpectrum, TaggedFock.coherent_phase]
  apply TaggedFock.ext C.momentumMeasure
  intro n
  filter_upwards [TaggedFock.coherent_rep C.momentumMeasure
      (TaggedFock.phase_valid C.momentumMeasure (measurable_cubeSymbol q) t
        (C.modeWave_memLp tag g hg c)) n,
    TaggedFock.coherent_rep C.momentumMeasure (C.modeWave_memLp tag g hg
      (fun i => wave t (q (tag i).1) * c i)) n] with x hx hy
  rw [hx, hy, modeWave_phase]

end Modes


end QG.Scalar.Laboratory.TaggedCubes
