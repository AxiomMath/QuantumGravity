import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
import QG.Scalar.Dynamics.Einstein.Opening.OpeningDirection
import QG.Scalar.Dynamics.Einstein.Opening.OpeningScaled

/-! Uniform opening support on the unit directions of a finite label plane. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Canonical.RadialDelay QG.Geometry
open Fields (isCompact_freeEnergyUnitPlane)
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private labelEnergyAmplitude from QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

set_option autoImplicit false

/-- A displacement near a unit direction of the given finite plane has a
normalized label and an approximation supported off both exceptional sets. -/
theorem opening_unit_support (c : Constants) {H : Hilbert} (S : Sectors H)
    (W : Windows) (start : ℝ) {m : ℕ} (z : Fin m → Label) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ u ∈ Submodule.span ℝ (range z),
      freeEnergy u = 1 → ∀ {b : ℝ}, 0 < b → b ≤ 1/2 → L^(-1/10000 : ℝ) ≤ (b/2)^2 →
      ∀ {g : Amp}, Amplitude g → (∀ j, Amplitude (weightAmp (labelWeight j) g)) →
      2/b * normAmp (weightAmp (labelWeight 17) g) ≤ L^(1/10000 : ℝ) →
      normAmp (toEnergy c g - energyData c (b • u)) ≤ δ*b →
      let t := normAmp (toEnergy c g)
      b/2 ≤ t ∧ t ≤ 2*b ∧ ∃ f : Amp, t • f = g ∧ Amplitude f ∧
        (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧ normAmp (toEnergy c f)^2 = 1 ∧
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/10000 : ℝ) ∧
        ∀ {v : H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let a := S.scaling L (S.displacement (L • g) v)
          ∃ y, ‖a-y‖ ≤ (L^12)⁻¹*N ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c W n ∧ ¬Canonical.CellRegion.carrier c W start k ∧ 5 ≤ n := by
  let P := Submodule.span ℝ (range z)
  let U : Set Label := {u | u ∈ P ∧ freeEnergy u = 1}
  let Q := energyData c '' U
  have hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p := by
    rintro p ⟨u, hu, rfl⟩
    have hNorm : normAmp (energyData c u) = 1 := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      change normAmp (energyData c u)^2 = 1^2
      rw [← freeEnergy_eq_normAmp_sq c, one_pow]
      exact hu.2
    exact ⟨energyData_amplitude c u, hNorm.symm ▸ zero_lt_one⟩
  have hCompact : IsCompact (ampLp '' Q) := by
    have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite _ (finite_range z)
    let A := (labelEnergyAmplitude c).comp P.subtype
    let V := (Subtype.val : P → Label) ⁻¹' U
    have hImage : (Subtype.val : P → Label) '' V = U := by
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hu
        exact ⟨⟨u, hu.1⟩, hu, rfl⟩
    have hV : IsCompact V := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hImage.symm ▸ isCompact_freeEnergyUnitPlane c z)
    change IsCompact (ampLp '' (energyData c '' U))
    rw [image_image, ← hImage, image_image]
    let : NormedSpace ℝ RealFrameAmbient := NormedSpace.restrictScalars ℝ ℂ RealFrameAmbient
    have hA : Continuous A :=
      LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := P) (F' := RealFrameAmbient) A
    exact hV.image hA
  obtain ⟨ρ, hρ, hExclude⟩ := opening_scaled_exclusion (c := c) S W start hQ hCompact
  obtain ⟨δ, hδ, hNormalize⟩ := opening_normalized_direction c hρ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hExclude, eventually_ge_atTop (1 : ℝ)] with L hExcludeL hL
  intro u hu hUnit b hb hbHalf hbScale g hg hgW hgNorm hNear t
  obtain ⟨htLo, htHi, f, hfEq, hf, hfW, hfE, hfUnit, hfNear, hfNorm⟩ :=
    hNormalize hb hUnit hg hgW hNear
  have ht : 0 < t := (half_pos hb).trans_le htLo
  have ht₁ : t ≤ 1 := by linarith only [htHi, hbHalf]
  have hp : energyData c u ∈ Q := mem_image_of_mem _ ⟨hu, hUnit⟩
  have hW : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/10000 : ℝ) := hfNorm.trans hgNorm
  have hW' : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/64 : ℝ) :=
    hW.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have htScale : L^(-1/1000 : ℝ) ≤ t^2 :=
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)).trans
      (hbScale.trans (pow_le_pow_left₀ (half_pos hb).le htLo 2))
  refine ⟨htLo, htHi, f, hfEq, hf, hfW, hfUnit, hW, ?_⟩
  intro v N hv
  rw [← hfEq]
  exact hExcludeL (energyData c u) hp hfE hfNear hf hfW hfUnit hW' ht ht₁ htScale hv

end QG.Scalar.Dynamics.Einstein
