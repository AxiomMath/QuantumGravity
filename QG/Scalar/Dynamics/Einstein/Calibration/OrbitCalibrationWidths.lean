import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedFirst
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Volume I · Choice of widths. For the order-zero inverse it suffices to select widths
for the first j elements of a dense sequence with a moving unit test. The bounds hold for
every sufficiently large width at each fixed stage. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

private theorem first_eventually (c : Constants) (j : ℕ) (x : E) (hx : orbitCovered j x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (hℓ : 0 < ℓ) (v : E), ‖v‖ ≤ 1 →
      |fderiv ℝ (orbitUnit c j hℓ) x v - 3 * orbitProjected c j (orbitSlot x 2 v)| ≤ ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose ℓ hL hPos v hv hBad using h
  have ht : Tendsto (fun n : ℕ => ℓ n) atTop atTop :=
    tendsto_atTop_mono (fun n => hL n) tendsto_natCast_atTop_atTop
  have hT := orbit_first_limit c j x hx (fun n : ℕ => hPos n) ht (fun n => v n) (fun n => hv n)
  obtain ⟨n,hn⟩ := (hT.abs.eventually_lt_const (show |(0:ℝ)| < ε by simpa)).exists
  exact (not_lt_of_ge hn.le) (hBad n)

def OrbitWidths (c : Constants) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) : Prop :=
  ∃ u : ℕ → E, DenseRange u ∧ ∀ j k : ℕ, k ≤ j → orbitCovered j (u k) →
    ∀ v : E, ‖v‖ ≤ 1 →
    |fderiv ℝ (orbitUnit c j (hw j)) (u k) v -
      3 * orbitProjected c j (orbitSlot (u k) 2 v)| ≤ ((j:ℝ)+1)⁻¹

theorem orbit_width_threshold (c : Constants) :
    ∃ b : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ b j) ∧
      ∀ (w : ℕ → ℝ) (hw : ∀ j, 0 < w j), (∀ j, b j ≤ w j) → OrbitWidths c hw := by
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let : TopologicalSpace.SeparableSpace E := Topology.IsEmbedding.subtypeVal.separableSpace
  let u := TopologicalSpace.denseSeq E
  let P (j k : ℕ) (ℓ : ℝ) := orbitCovered j (u k) →
    ∀ (hl : 0 < ℓ) (v : E), ‖v‖ ≤ 1 →
    |fderiv ℝ (orbitUnit c j hl) (u k) v -
      3 * orbitProjected c j (orbitSlot (u k) 2 v)| ≤ ((j:ℝ)+1)⁻¹
  have hP (j k : ℕ) : ∀ᶠ ℓ : ℝ in atTop, P j k ℓ := by
    by_cases h : orbitCovered j (u k)
    · exact (first_eventually c j _ h (by positivity : 0 < ((j:ℝ)+1)⁻¹)).mono fun _ he _ => he
    · exact .of_forall fun _ hc => (h hc).elim
  have hB (j : ℕ) : ∃ B : ℝ, ∀ ℓ ≥ B, ∀ k ∈ Finset.Iic j, P j k ℓ :=
    eventually_atTop.mp ((Finset.eventually_all _).mpr fun k _ => hP j k)
  choose b hb using hB
  refine ⟨fun j => max ((j:ℝ)+1) (b j),fun _ => le_max_left _ _,fun w hw h => ?_⟩
  exact ⟨u,TopologicalSpace.denseRange_denseSeq E,fun j k hk hC =>
    hb j (w j) ((le_max_right _ _).trans (h j)) k (Finset.mem_Iic.mpr hk) hC (hw j)⟩

end QG.Scalar.Dynamics.Einstein
