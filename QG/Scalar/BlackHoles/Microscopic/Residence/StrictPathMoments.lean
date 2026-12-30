import Mathlib.Topology.Homeomorph.Lemmas
import QG.Scalar.BlackHoles.Microscopic.Residence.HaarTwoCopy

/-! Partial integration at one source of a strict energy path. -/

noncomputable section

open MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic

section Coordinate

variable {Level : Type*} [Fintype Level] {dimension : Level → ℕ}

private abbrev MixerComplement (s : Level) :=
  MixerTuple (fun j : {j // j ≠ s} => dimension j)

private def mixerSplitAt (s : Level) :
    MixerTuple dimension ≃ₜ LevelMixer (dimension s) × MixerComplement (dimension := dimension) s :=
  Homeomorph.piSplitAt s (fun j => LevelMixer (dimension j))

private theorem mixerSplitAt_measurePreserving (s : Level) :
    MeasurePreserving (mixerSplitAt (dimension := dimension) s)
      (mixerTupleHaar dimension)
      ((levelMixerHaar (dimension s)).prod (mixerTupleHaar (fun j : {j // j ≠ s} => dimension j))) := by
  let : Fintype {j : Level // j ∈ ({s} : Set Level)} := Subtype.fintype _
  have he := measurePreserving_piEquivPiSubtypeProd
    (fun j => levelMixerHaar (dimension j)) (fun j : Level => j ∈ ({s} : Set Level))
  have ha := measurePreserving_piUnique (fun j : ({s} : Set Level) => levelMixerHaar (dimension j))
  exact (ha.prod (MeasurePreserving.id _)).comp he

/-- Under product Haar, independently redrawing one source and integrating
its draw first leaves the full expectation unchanged. -/
theorem mixerTupleHaar_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : MixerTuple dimension → E} (hf : Continuous f) (s : Level) :
    (∫ z, f z ∂mixerTupleHaar dimension) =
      ∫ z, ∫ u, f (Function.update z s u) ∂levelMixerHaar (dimension s)
        ∂mixerTupleHaar dimension := by
  let e := mixerSplitAt (dimension := dimension) s
  let g (x : LevelMixer (dimension s) × MixerComplement (dimension := dimension) s) := f (e.symm x)
  let ν := levelMixerHaar (dimension s)
  let μ := mixerTupleHaar (fun j : {j // j ≠ s} => dimension j)
  have he : MeasurePreserving e.toMeasurableEquiv (mixerTupleHaar dimension) (ν.prod μ) :=
    mixerSplitAt_measurePreserving s
  have hg : Integrable g (ν.prod μ) :=
    (hf.comp e.symm.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hupdate (z : MixerTuple dimension) (u : LevelMixer (dimension s)) :
      e.symm (u, (e z).2) = Function.update z s u := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · exact (Function.update_self s u z).symm
    · funext j
      exact (Function.update_of_ne j.property u z).symm
  calc
    _ = ∫ x, g x ∂ν.prod μ := by
      have h := he.integral_comp' g
      change (∫ z, f (e.symm (e z)) ∂mixerTupleHaar dimension) = _ at h
      simpa only [e.symm_apply_apply] using h
    _ = ∫ z, ∫ u, g (u, z) ∂ν ∂μ := integral_prod_symm g hg
    _ = ∫ z, ∫ u, g (u, (e z).2) ∂ν ∂mixerTupleHaar dimension := by
      have hs : MeasurePreserving (fun z => (e z).2) (mixerTupleHaar dimension) μ :=
        measurePreserving_snd.comp he
      have hint := hg.swap.integral_prod_left
      have hmeas : AEStronglyMeasurable (fun z => ∫ u, g (u, z) ∂ν)
          (Measure.map (fun z => (e z).2) (mixerTupleHaar dimension)) := by
        rw [hs.map_eq]
        exact hint.aestronglyMeasurable
      rw [← integral_map hs.measurable.aemeasurable hmeas, hs.map_eq]
    _ = _ := by simp only [g, hupdate, ν]

end Coordinate

section Paths

variable {Level : Type*} [Preorder Level]
variable {Edge : Level → Level → Type*} {dimension : Level → ℕ}

/-- A path of nonzero words indexed by its initial and final energies. Its
last edge has strictly lower target energy than its source. -/
inductive StrictMixerPath (Edge : Level → Level → Type*) (start : Level) : Level → Type _
  | nil : StrictMixerPath Edge start start
  | snoc {s t : Level} (prior : StrictMixerPath Edge start s) (h : t < s) (edge : Edge s t) :
      StrictMixerPath Edge start t

namespace StrictMixerPath

variable (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)

/-- The actual path amplitude reuses the one mixer associated to each energy. -/
def amplitude {start finish : Level} (path : StrictMixerPath Edge start finish)
    (u : MixerTuple dimension) : Matrix (Fin (dimension finish)) (Fin (dimension start)) ℂ :=
  match path with
  | .nil => 1
  | .snoc (s := s) prior _ edge => A _ _ edge * (u s).val * amplitude prior u

/-- Product of the normalized traces of the word effects. The complex
codomain allows the same construction to be used for bilinear tests. -/
def numericalWeight {start finish : Level} (path : StrictMixerPath Edge start finish) : ℂ :=
  match path with
  | .nil => 1
  | .snoc (s := s) prior _ edge =>
      (Matrix.trace ((A _ _ edge)ᴴ * A _ _ edge) / (dimension s : ℂ)) * numericalWeight prior

theorem continuous_amplitude {start finish : Level} (path : StrictMixerPath Edge start finish) :
    Continuous (amplitude A path) := by
  induction path with
  | nil => exact continuous_const
  | @snoc s t prior h edge ih =>
    have hu : Continuous (fun z : MixerTuple dimension => (z s).val) :=
      continuous_subtype_val.comp (continuous_apply s)
    exact (continuous_const.matrix_mul hu).matrix_mul ih

/-- All variables at and below a prefix's endpoint are fresh for that prefix. -/
theorem amplitude_update_of_le {start finish : Level} (path : StrictMixerPath Edge start finish)
    {r : Level} (hr : r ≤ finish) (z : MixerTuple dimension) (u : LevelMixer (dimension r)) :
    amplitude A path (Function.update z r u) = amplitude A path z := by
  induction path with
  | nil => rfl
  | @snoc s t prior h edge ih =>
    simp only [amplitude, Function.update_of_ne (ne_of_gt (lt_of_le_of_lt hr h)), ih (hr.trans h.le)]

private theorem trace_last_edge {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (V : Matrix k m ℂ) (U : Matrix m m ℂ) (K : Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    Matrix.trace (V * U * K * ρ * (V * U * K)ᴴ) =
      Matrix.trace (Uᴴ * (Vᴴ * V) * U * (K * ρ * Kᴴ)) := by
  simp only [Matrix.conjTranspose_mul]
  rw [show V * U * K * ρ * (Kᴴ * (Uᴴ * Vᴴ)) =
    V * (U * K * ρ * Kᴴ * Uᴴ * Vᴴ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  rw [show U * K * ρ * Kᴴ * Uᴴ * Vᴴ * V =
    (U * (K * ρ * Kᴴ)) * (Uᴴ * (Vᴴ * V)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The diagonal strict-path expectation is its numerical probability
times the incoming trace. The incoming matrix is fixed before all draws. -/
theorem integral_trace [Fintype Level] {start finish : Level}
    (path : StrictMixerPath Edge start finish)
    (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ) :
    (∫ u, Matrix.trace (amplitude A path u * ρ * (amplitude A path u)ᴴ)
      ∂mixerTupleHaar dimension) = numericalWeight A path * Matrix.trace ρ := by
  induction path with
  | nil => simp [amplitude, numericalWeight, probReal_univ]
  | @snoc s t prior h edge ih =>
    let g (u : MixerTuple dimension) :=
      Matrix.trace (amplitude A (.snoc prior h edge) u * ρ *
        (amplitude A (.snoc prior h edge) u)ᴴ)
    have hc : Continuous g := by
      exact (((continuous_amplitude A (.snoc prior h edge)).matrix_mul continuous_const).matrix_mul
        (continuous_amplitude A (.snoc prior h edge)).matrix_conjTranspose).matrix_trace
    change (∫ u, g u ∂mixerTupleHaar dimension) = _
    rw [mixerTupleHaar_integral_update hc s]
    have hmean (z : MixerTuple dimension) :
        (∫ v, g (Function.update z s v) ∂levelMixerHaar (dimension s)) =
          (Matrix.trace ((A _ _ edge)ᴴ * A _ _ edge) / (dimension s : ℂ)) *
            Matrix.trace (amplitude A prior z * ρ * (amplitude A prior z)ᴴ) := by
      simp only [g, amplitude, Function.update_self, amplitude_update_of_le A prior le_rfl,
        trace_last_edge]
      exact mixerHaarTrace_mean ((A _ _ edge)ᴴ * A _ _ edge)
        (amplitude A prior z * ρ * (amplitude A prior z)ᴴ)
    simp_rw [hmean]
    rw [integral_const_mul, ih]
    exact (mul_assoc _ _ _).symm

end StrictMixerPath
end Paths

end QG.Scalar.Microscopic
