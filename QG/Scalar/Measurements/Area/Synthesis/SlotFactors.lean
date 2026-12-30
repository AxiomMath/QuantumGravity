import QG.Scalar.Measurements.Area.Synthesis.SlotPhysical
import QG.Scalar.Measurements.Area.Synthesis.ConditionalFactors

/-! Factorization of the cut physical vertex through the full exterior
coordinates, retaining only the finite centre in the mesh support. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition
open scoped Topology

namespace QG.Scalar.Measurements.Area.Synthesis

/-- The finite centre cells are measurable cylinders in any exterior
coordinate family containing the centre labels. The corrected Wick
approximation may use other coordinates from that larger family. -/
theorem slot_vertex_symbol_of_wick_limit
    {ι κ : Type} [Fintype ι] {N k n : ℕ} {c : Constants}
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (ρ P : ℝ)
    (u : ι → realFrameSpace) (ex : κ → realFrameSpace) (index : ι → κ)
    (hIndex : ∀ i, u i = ex (index i))
    (iU iCorrected : SlotMeshLabel ι N k n → κ)
    (uV : SlotMeshLabel ι N k n → realFrameSpace)
    (Q : SlotMeshLabel ι N k n → WickForm)
    (g : SlotMeshLabel ι N k n → ℕ → Lp ℝ 2 Gaussian.law)
    (hg : ∀ ℓ, Tendsto (g ℓ) atTop (𝓝 ((Q ℓ).quadraticPart.random b)))
    (φ : SlotMeshLabel ι N k n → ℕ → (κ → ℝ) → ℝ)
    (hφ : ∀ ℓ m, Measurable (φ ℓ m))
    (hRep : ∀ ℓ m, ∀ᵐ y ∂Gaussian.law, g ℓ m y = φ ℓ m (whiteVariables b ex y)) :
    ∃ ψ : SlotMeshLabel ι N k n → (κ → ℝ) → ℂ, (∀ ℓ, Measurable (ψ ℓ)) ∧
      ∀ ℓ, ∀ᵐ y ∂Gaussian.law, ψ ℓ (whiteVariables b ex y) =
        conditionalLeftMultiplier A hL b (ex (iU ℓ)) (uV ℓ) (ex (iCorrected ℓ)) (Q ℓ)
          (meshCell N ρ (whiteVariables b u) ℓ.1 ∩ whiteVariables b u ⁻¹' slotCentreBox P) y := by
  classical
  let centre (a : κ → ℝ) (i : ι) := a (index i)
  have hCentre : Measurable centre := Measurable.of_eval fun i => measurable_pi_apply (index i)
  let D (ℓ : SlotMeshLabel ι N k n) :=
    meshCell N ρ centre ℓ.1 ∩ centre ⁻¹' slotCentreBox P
  have hD (ℓ : SlotMeshLabel ι N k n) : MeasurableSet (D ℓ) := by
    exact (meshCell_measurable N ρ (fun i => (measurable_pi_apply i).comp hCentre) ℓ.1).inter
      ((slotCentreBox_measurable P).preimage hCentre)
  have hCoord (y : ℕ → ℝ) : centre (whiteVariables b ex y) = whiteVariables b u y := by
    funext i
    simp only [centre, whiteVariables, hIndex]
  have hCell (ℓ : SlotMeshLabel ι N k n) :
      whiteVariables b ex ⁻¹' D ℓ =
        meshCell N ρ (whiteVariables b u) ℓ.1 ∩ whiteVariables b u ⁻¹' slotCentreBox P := by
    ext y
    simp only [D, mem_preimage, mem_inter_iff, meshCell, mem_ofPred_eq, hCoord]
  have hEach (ℓ : SlotMeshLabel ι N k n) := conditionalLeftMultiplier_factors A hL b ex
    (iU ℓ) (iCorrected ℓ) (uV ℓ) (Q ℓ) (D ℓ) (hD ℓ) (g ℓ) (hg ℓ) (φ ℓ) (hφ ℓ) (hRep ℓ)
  choose ψ hψ hψRep using hEach
  exact ⟨ψ, hψ, fun ℓ => by simpa only [hCell ℓ] using hψRep ℓ⟩

end QG.Scalar.Measurements.Area.Synthesis
