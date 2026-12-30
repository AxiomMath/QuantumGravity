import QG.Scalar.Geometry.Normalization.Difference
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Finite complex support of the Gaussian correction at a fixed prior stage. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open DifferenceProof

namespace PriorGaussian

variable {p : Prior} {n : ℕ} {S : Tangent}

/-- Use the complex span of the actual signed covariance directions in the
physical amplitude Hilbert space. -/
def carrier (D : Difference p n S) : Submodule ℂ RealFrameAmbient :=
  Submodule.span ℂ (Set.range fun i => ampLp (D.dir i))

instance (D : Difference p n S) : FiniteDimensional ℂ (carrier D) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem carrier_finrank (D : Difference p n S) :
    Module.finrank ℂ (carrier D) ≤ 4 * p.count n := by
  calc
    _ ≤ Fintype.card (Fin D.size) := by
      unfold carrier
      exact finrank_range_le_card (R := ℂ) (fun i => ampLp (D.dir i))
    _ = D.size := Fintype.card_fin _
    _ ≤ _ := D.rank

private theorem signal_vanishes (D : Difference p n S) {v : Amp} (hv : Amplitude v)
    (hvC : ampLp v ∈ (carrier D)ᗮ) (i : Fin D.size) :
    signal (D.dir i) v = 0 := by
  have h := (Submodule.mem_orthogonal _ _).mp hvC _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [ampLp_inner (D.regular i).1 hv] at h
  simp [signal, h]

/-- Orthogonal displacements outside the carrier contribute exactly their
vacuum variance, including when added to a displacement in the carrier. -/
theorem gaussian_add_orthogonal (D : Difference p n S) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) (huC : ampLp u ∈ carrier D)
    (hvC : ampLp v ∈ (carrier D)ᗮ) :
    gaussian p n S (u + v) = gaussian p n S u + normAmp v ^ 2 := by
  have hUv : pairAmp u v = 0 :=
    (ampLp_inner hu hv).symm.trans ((Submodule.mem_orthogonal _ _).mp hvC _ huC)
  have hnorm : normAmp (u + v) ^ 2 = normAmp u ^ 2 + normAmp v ^ 2 := by
    rw [← ampLp_norm (amplitude_add hu hv), ampLp_add hu hv,
      ← ampLp_norm hu, ← ampLp_norm hv]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (ampLp u) (ampLp v)
      (by rw [ampLp_inner hu hv, hUv])
  have hG := D.square (u + v) (amplitude_add hu hv)
  have hsig (i : Fin D.size) : signal (D.dir i) (u + v) = signal (D.dir i) u := by
    have he := signal_vanishes D hv hvC i
    unfold signal at he ⊢
    rw [pair_add_right hu hv (D.regular i).1, Complex.add_im, mul_add, he, add_zero]
  simp only [hsig] at hG
  linarith only [hG, D.square u hu, hnorm]

/-- Every point of the carrier has an amplitude representative of smooth
energy. This keeps the physical screen and all Fourier weights. -/
theorem carrier_regular_rep (D : Difference p n S) {u : RealFrameAmbient}
    (hu : u ∈ carrier D) : ∃ f ∈ regularDirections, ampLp f = u := by
  induction hu using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨D.dir i,mem_regular.mpr (D.regular i),rfl⟩
  | zero => exact ⟨0,regularDirections.zero_mem,ampLp_zero⟩
  | add x y _ _ hX hY =>
    obtain ⟨f,hf,rfl⟩ := hX
    obtain ⟨g,hg,rfl⟩ := hY
    exact ⟨f+g,regularDirections.add_mem hf hg,
      ampLp_add (mem_regular.mp hf).1 (mem_regular.mp hg).1⟩
  | smul c x _ hX =>
    obtain ⟨f,hf,rfl⟩ := hX
    exact ⟨c • f,regularDirections.smul_mem c hf,ampLp_smul c (mem_regular.mp hf).1⟩

/-- The actual finite-prior characteristic factors under the orthogonal
projection onto the covariance directions. -/
theorem characteristic_factors (D : Difference p n S) {f : Amp} (hf : Amplitude f) :
    ∃ u ∈ regularDirections, ampLp u = (carrier D).starProjection (ampLp f) ∧
      gaussian p n S f = gaussian p n S u + normAmp (f-u) ^ 2 ∧
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ) =
        Complex.exp (-(gaussian p n S u / 2 : ℝ) : ℂ) *
          Complex.exp (-(normAmp (f-u) ^ 2 / 2 : ℝ) : ℂ) := by
  let C := carrier D
  let w : C := C.orthogonalProjectionOnto (ampLp f)
  obtain ⟨u,hu,hU⟩ := carrier_regular_rep D w.property
  let v := f - u
  have huv := (mem_regular.mp hu).1
  have hv : Amplitude v := amplitude_sub hf huv
  have hvC : ampLp v ∈ Cᗮ := by
    rw [show ampLp v = ampLp f - ampLp u from ampLp_sub hf huv, hU]
    exact C.sub_starProjection_mem_orthogonal (ampLp f)
  have huC : ampLp u ∈ carrier D := hU.symm ▸ w.property
  have hsum : u + v = f := by simp [v, add_sub_cancel]
  have hG := gaussian_add_orthogonal D huv hv huC hvC
  rw [hsum] at hG
  refine ⟨u,hu,hU,hG,?_⟩
  rw [hG, ← Complex.exp_add]
  push_cast
  congr 1
  ring

end PriorGaussian

end QG.Scalar.Geometry
