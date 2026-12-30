import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalWeyl
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionVectorDisplacement

/-! The weighted row on the capped physical input and its two vector pairings. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionCappedWeyl
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open NativeAntiWickCoherent PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct
open PhysicalCorrectionWeightedLabel PhysicalCorrectionRemovalWeyl
open PhysicalCorrectionVectorCoherent PhysicalCorrectionVectorDisplacement
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private lpWave_ext from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalWeyl

variable {H : Hilbert}

private theorem projection_displacement (S : Sectors H) (h : ℝ) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) (z : MeshSpace P) (v : H.E) :
    S.displacement f (regularCoherentProjection S P (z - label P f) v) =
      regularCoherentProjection S P z (S.displacement f v) := by
  let D := S.displacement f
  apply D.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply ext_inner_left ℂ
  intro a
  rw [← D.inner_map_map a (D.symm _), D.apply_symm_apply]
  exact (coherent_projection_displacement_entry (S.fock h) P hf z a v).symm

/-- On a vector already inside the physical cap the original bounded row
has the exact recentered matrix entries on its first number graph. -/
theorem capped_removal_weyl_entry (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {W : ℝ} (hwW : ∀ k, w k ≤ W)
    {f : Amp} (hf : Amplitude f) (R B : H.E →L[ℂ] RemovalSpace)
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n)
    (u z : H.E) (hu : Graph ((S.fock h).number.power (2 : ℕ)) u z)
    (hB : ∀ n, (B (S.displacement f u) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (S.displacement f u) n) :
    ∀ x v, ⟪pure S x (S.displacement f v), B (S.displacement f u)⟫_ℂ =
      ⟪pure S x v, R (graphInverse (S.fock h).number 1 z) + pure S (weightedLabel hw hwW hf) u⟫_ℂ := by
  intro x v
  obtain ⟨t, ht, he⟩ := uncut_removal_weyl_entry S hh hw hwW hf R hR x u z v hu
  have hi := (graphInverse_iff (number_nonnegative (S.fock h)) 1 _ _).mp
    (by simpa only [Nat.cast_one] using ht)
  have hEq : R t = B (S.displacement f u) := by
    apply lpWave_ext
    intro n
    exact ((hi.symm ▸ hR t n) : (R t n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (S.displacement f u) n).trans (hB n).symm
  simpa only [hEq] using he

/-- The exact mixed term with the original vector middle on a physical
cut-and-transported input. Its adjoint pairing is the conjugate entry. -/
theorem capped_removal_vector_entries (S : Sectors H) {h : ℝ} (hh : 0 < h) (P : DS.Modes)
    {w : Space3 → ℝ} (hw : Measurable w) {W : ℝ} (hwW : ∀ k, w k ≤ W)
    {f : Amp} (hf : Amplitude f) (R B : H.E →L[ℂ] RemovalSpace)
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n)
    (u z v : H.E) (hu : Graph ((S.fock h).number.power (2 : ℕ)) u z)
    (hB : ∀ n, (B (S.displacement f u) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (S.displacement f u) n)
    {g : MeshSpace P → OneParticleLabel} (hg : Integrable g) :
    let g' := fun a => g (a + label P f)
    let hg' : Integrable g' := (measurePreserving_add_right volume _).integrable_comp_of_integrable hg
    let b := B (S.displacement f u)
    let a := R (graphInverse (S.fock h).number 1 z) + pure S (weightedLabel hw hwW hf) u
    let t := vectorIntegral S P g hg (S.displacement f v)
    let t' := vectorIntegral S P g' hg' v
    ⟪b, t⟫_ℂ = ⟪a, t'⟫_ℂ ∧ ⟪t, b⟫_ℂ = ⟪t', a⟫_ℂ := by
  intro g' hg' b a t t'
  have hRow := capped_removal_weyl_entry S hh hw hwW hf R B hR u z hu hB
  have he : ⟪b, t⟫_ℂ = ⟪a, t'⟫_ℂ := by
    change ⟪b, vectorIntegral S P g hg (S.displacement f v)⟫_ℂ =
      ⟪a, vectorIntegral S P g' hg' v⟫_ℂ
    rw [vectorIntegral_entry, vectorIntegral_entry]
    congr 1
    let k (q : MeshSpace P) := ⟪a, pure S (g q)
      (regularCoherentProjection S P (q - label P f) v)⟫_ℂ
    calc
      _ = ∫ q, k q := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          change ⟪b, pure S (g q) (regularCoherentProjection S P q (S.displacement f v))⟫_ℂ = k q
          rw [← projection_displacement S h P hf]
          unfold k
          rw [← inner_conj_symm b _, ← inner_conj_symm a _]
          exact congrArg star (hRow (g q) (regularCoherentProjection S P (q - label P f) v))
      _ = ∫ q, k (q + label P f) := (integral_add_right_eq_self k _).symm
      _ = _ := by simp only [k, column, g', insertLabel_apply, add_sub_cancel_right]
  refine ⟨he, ?_⟩
  rw [← inner_conj_symm t b, ← inner_conj_symm t' a]
  exact congrArg star he

end QG.Scalar.Geometry.PhysicalCorrectionCappedWeyl
