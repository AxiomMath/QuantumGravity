import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRotation

/-! Uniform eventual tests along the normalized opening directions. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry
open QG.Scalar.Geometry (energyData_smul)
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq xNorm_zero_eq_normAmp)
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private labelEnergyAmplitude from QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- A test that holds eventually in a neighborhood of each nonzero energy
label holds eventually along the opening rotation on any fixed finite plane. -/
theorem OpeningRotation.plane_tests {c : Constants} {A : Shear c} {L b : ℕ → ℝ}
    {u : ℕ → Label} {f : ℕ → Amp} {hp : ∀ n, 0 < L n}
    (h : OpeningRotation A hp b u (fun n => toEnergy c (f n))) {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (Q : ℝ → ℝ → Amp → Prop)
    (test : ∀ y : Amp, Amplitude y → 0 < normAmp y → ∃ η > (0 : ℝ),
      ∀ᶠ l : ℝ in atTop, ∀ {a : ℝ}, 0 < a → ∀ {g : Amp}, Amplitude (toEnergy c g) →
        normAmp (toEnergy c (a⁻¹ • g) - y) ≤ η → Q l a g) :
    ∀ᶠ n in atTop, Q (L n) (b n) (f n) := by
  let P := Submodule.span ℝ (range z)
  let U : Set Label := {v | v ∈ P ∧ freeEnergy v = 1}
  let E := energyData c '' U
  have hE : ∀ y ∈ E, Amplitude y ∧ 0 < normAmp y := by
    rintro y ⟨v, hv, rfl⟩
    have hNorm : normAmp (energyData c v) = 1 := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      change normAmp (energyData c v)^2 = 1^2
      rw [← freeEnergy_eq_normAmp_sq c, one_pow]
      exact hv.2
    exact ⟨energyData_amplitude c v, hNorm.symm ▸ zero_lt_one⟩
  have hCompact : IsCompact (ampLp '' E) := by
    have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite _ (finite_range z)
    let F := (labelEnergyAmplitude c).comp P.subtype
    let V := (Subtype.val : P → Label) ⁻¹' U
    have hImage : (Subtype.val : P → Label) '' V = U := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hv
        exact ⟨⟨v, hv.1⟩, hv, rfl⟩
    have hV : IsCompact V := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hImage.symm ▸ isCompact_freeEnergyUnitPlane c z)
    change IsCompact (ampLp '' (energyData c '' U))
    rw [image_image, ← hImage, image_image]
    let : NormedSpace ℝ RealFrameAmbient := NormedSpace.restrictScalars ℝ ℂ RealFrameAmbient
    have hF : Continuous F :=
      LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := P) (F' := RealFrameAmbient) F
    exact hV.image hF
  let Valid (l : ℝ) (x : Amp) :=
    ∀ (a : ℝ) (g : Amp), 0 < a → a⁻¹ • g = x → Amplitude (toEnergy c g) → Q l a g
  have hLocal : ∀ y ∈ E, ∃ η > (0 : ℝ),
      ∀ᶠ l : ℝ in atTop, ∀ {x : Amp}, Amplitude (toEnergy c x) →
        normAmp (toEnergy c x - y) ≤ η → Valid l x := by
    intro y hy
    obtain ⟨η, hη, hTest⟩ := test y (hE y hy).1 (hE y hy).2
    refine ⟨η, hη, hTest.mono ?_⟩
    intro l hTest x _ hx a g ha he hg
    exact hTest ha hg (by rw [he]; exact hx)
  obtain ⟨η, hη, hCover⟩ := newton_energy_cover c (fun y hy => (hE y hy).1) hCompact Valid hLocal
  filter_upwards [hL.eventually hCover, h.close z hb hu 0 η hη] with n hTest hNear
  have hb₀ := (hu n).2.2
  have hf : Amplitude (toEnergy c (f n)) := by
    have hZero := h.1 n 0
    change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • toEnergy c (f n) k) at hZero
    simpa only [pow_zero, one_smul] using hZero
  let x := (b n)⁻¹ • f n
  have hx : toEnergy c x = (b n)⁻¹ • toEnergy c (f n) := by
    funext k
    simp only [x, toEnergy, weightedAmp, Pi.smul_apply]
    exact smul_comm _ _ _
  have hy : energyData c (u n) ∈ E := mem_image_of_mem _ ⟨(hu n).1, (hu n).2.1⟩
  refine hTest (energyData c (u n)) hy (show Amplitude (toEnergy c x) by rw [hx]; exact line_valid hf _)
    ?_ (b n) (f n) hb₀ rfl hf
  have hDiff : toEnergy c x - energyData c (u n) =
      (b n)⁻¹ • (toEnergy c (f n) - energyData c (b n • u n)) := by
    rw [hx, energyData_smul, smul_sub, smul_smul, inv_mul_cancel₀ hb₀.ne', one_smul]
  rw [hDiff, normAmp_real_smul _ (amplitude_sub hf (energyData_amplitude c _)),
    abs_of_pos (inv_pos.mpr hb₀)]
  rw [xNorm_zero_eq_normAmp] at hNear
  exact (mul_le_mul_of_nonneg_left hNear (inv_nonneg.mpr hb₀.le)).trans_eq (by
    rw [← mul_assoc, mul_comm (b n)⁻¹ η, mul_assoc, inv_mul_cancel₀ hb₀.ne', mul_one])

end QG.Scalar.Dynamics.Einstein
