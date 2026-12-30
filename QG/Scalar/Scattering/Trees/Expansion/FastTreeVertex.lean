import QG.Scalar.Scattering.Trees.Expansion.FastTreeMoving
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWhiteLaw
import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearPort
import QG.Scalar.Scattering.Trees.Expansion.FastTreeGapPort

/-! The two kinds of dated cubic. At each scale a colour can be
approximated by its own finite prefix. The three choices may vary
independently of one another, and of the external packets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields


inductive FastTreeVertex where
  | shear
  | gap (I : ℕ → Finset ℕ)

namespace FastTreeVertex
variable (V : FastTreeVertex) (c : Constants) (cut : ShearCut) (D : RareGapCut)

/-- The upward coefficient after scaling to a fixed annulus. -/
def value (j : ℕ) (a : ℝ) (x y d : Component) (z : Space3 × Space3) : ℂ :=
  match V with
  | .shear => (rareShearFilter cut a⁻¹ z : ℂ) * fastTreeShear c x y d z
  | .gap I => (fastTreeFilter cut D (I j) a z : ℂ) * fastTreeGap c x y d z

theorem scale (j : ℕ) {a : ℝ} (ha : 0 < a) (x y d : Component)
    (z : Space3 × Space3) (hz : ∀ i, planeTriple z i ≠ 0) :
    (Real.sqrt a : ℂ) * V.value c cut D j 1 x y d (a • z) =
      V.value c cut D j a x y d z := by
  cases V with
  | shear =>
    simp only [value, rareShearFilter, inv_one, one_smul, inv_inv]
    rw [mul_left_comm, fastTreeShear_scale c x y d ha z hz]
  | gap I =>
    simp only [value, fastTreeFilter, one_smul]
    rw [mul_left_comm, fastTreeGap_scale c x y d ha]

theorem even (j : ℕ) (a : ℝ) (x y d : Component) (z : Space3 × Space3)
    (hz : ∀ i, planeTriple z i ≠ 0) (h : V.value c cut D j a x y d z ≠ 0) :
    ((if x = sc then 1 else 0 : ℕ) + (if y = sc then 1 else 0) +
      (if d = sc then 1 else 0)) % 2 = 0 := by
  cases V
  · exact fastTreeShear_even c x y d z hz (right_ne_zero_of_mul h)
  · exact fastTreeGap_even c x y d z (right_ne_zero_of_mul h)

theorem port {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ B ≥ (0 : ℝ), ∀ (V : FastTreeVertex) (j : ℕ) (a : ℝ) {m leaf x y z},
      FastTreePort δ R m leaf x y z →
      ∀ d, ‖V.value c cut D j a x y d z‖ ≤ B * fastTreeCost leaf m := by
  obtain ⟨A,hA,hs⟩ := fastTreeShear_port c hδ hR
  obtain ⟨B,_,hg⟩ := fastTreeGap_port c hδ hR
  refine ⟨max A B,hA.trans (le_max_left _ _),fun V j a m leaf x y z h d => ?_⟩
  have hm := fastTreeCost_nonneg leaf h.positive
  cases V with
  | shear =>
    rw [value, norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rareShearFilter_contract cut a⁻¹ z)).trans
      ((hs h d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm))
  | gap I =>
    rw [value, norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fastTreeFilter_contract cut D (I j) a z)).trans
      ((hg h d).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm))

theorem moving {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (x y d : Component) {Z : Shell 4 → Space3 × Space3}
    (hZ : Measure.QuasiMeasurePreserving Z volume volume) :
    FastTreeMoving (fun j k => V.value c cut D j (a j) x y d (Z k)) := by
  cases V with
  | shear =>
    refine ⟨fun j => ?_, fun s hs => ?_⟩
    · exact (((rareShearFilter_measurable cut (a j)⁻¹).complex_ofReal.mul
        (fastTreeShear_measurable c x y d)).comp hZ.measurable).aemeasurable
    · refine ⟨id,strictMono_id,fun k => (1 : ℂ) * fastTreeShear c x y d (Z k),?_⟩
      have ht := rareShearFilter_tendsto_ae cut _ (tendsto_inv_nhdsGT_zero.comp ha)
      filter_upwards [hZ.ae ht] with k hk
      exact ((Complex.continuous_ofReal.tendsto 1).comp (hk.comp hs.tendsto_atTop)).mul_const _
  | gap I =>
    refine ⟨fun j => ?_, fun s hs => ?_⟩
    · exact (((fastTreeFilter_measurable cut D (I j) (a j)).complex_ofReal.aemeasurable.mul
        (fastTreeGap_measurable c x y d)).comp_quasiMeasurePreserving hZ)
    · obtain ⟨r,hr,g,hg⟩ := fastTreeFilter_subseq cut D (I ∘ s) (ha.comp hs.tendsto_atTop)
      refine ⟨r,hr,fun k => (g (Z k) : ℂ) * fastTreeGap c x y d (Z k),?_⟩
      filter_upwards [hZ.ae hg] with k hk
      exact ((Complex.continuous_ofReal.tendsto _).comp hk).mul_const _

end FastTreeVertex

end QG.Scalar.Scattering
