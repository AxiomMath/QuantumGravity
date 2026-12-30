import QG.Scalar.Scattering.Trees.Expansion.FastTreeVertex
import QG.Scalar.Scattering.Trees.Expansion.FastTreeBounds

/-! An upward arrow contributes the creation row and the downward
arrow its complex conjugate. All choices obey one local L¹ bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

structure FastTreeArrow where
  vertex : FastTreeVertex
  adjoint : Bool

namespace FastTreeArrow

variable (A : FastTreeArrow) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (neg : Fin 7 → Bool) (s : Spins 7) (F : FastTreeFork)

def value (j : ℕ) (a : ℝ) (k : Shell 4) : ℂ :=
  let v := A.vertex.value c cut D j a (s F.fst) (s F.snd) (s F.parent) (F.pair neg k)
  if A.adjoint then conj v else v

theorem norm (j : ℕ) (a : ℝ) (k : Shell 4) :
    ‖A.value c cut D neg s F j a k‖ =
      ‖A.vertex.value c cut D j a (s F.fst) (s F.snd) (s F.parent) (F.pair neg k)‖ := by
  simp only [value]
  split <;> simp

theorem moving {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (h : F.fst ≠ F.snd) :
    FastTreeMoving (fun j k => A.value c cut D neg s F j (a j) k) := by
  have hm := A.vertex.moving c cut D ha (s F.fst) (s F.snd) (s F.parent) (F.pull neg h)
  by_cases h' : A.adjoint
  · simpa only [value,ite_eq_left h'] using hm.star
  · simpa only [value,ite_eq_right h'] using hm

end FastTreeArrow

namespace FastTreeLayout

variable (L : FastTreeLayout) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (s : Spins 7) (X Y Z : FastTreeArrow)

/-- Two endpoint rows, then the central row. -/
def product (j : ℕ) (a : ℝ) (k : Shell 4) : ℂ :=
  X.value c cut D L.neg s L.left j a k *
    Y.value c cut D L.neg s L.right j a k *
    Z.value c cut D L.neg s L.middle j a k

variable {L s}

theorem Fits.moving (h : L.Fits s) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    FastTreeMoving (fun j k => L.product c cut D s X Y Z j (a j) k) :=
  ((X.moving c cut D L.neg s L.left ha h.left.distinct).mul
    (Y.moving c cut D L.neg s L.right ha h.right.distinct)).mul
    (Z.moving c cut D L.neg s L.middle ha h.middle.distinct)

theorem Fits.bound (h : L.Fits s) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ B ≥ (0 : ℝ), ∀ j a, ∀ᵐ k ∂volume,
      (∀ i, ‖fastTreePacket L.neg L.input k i‖ ∈ Icc δ R) →
      (∀ i, ‖fastTreePacket L.neg L.output k i‖ ∈ Icc δ R) →
      ‖L.product c cut D s X Y Z j a k‖ ≤
        (Metric.closedBall (0 : Shell 4) (2*R)).indicator (fun q => B * fastTree_envelope q) k := by
  obtain ⟨C,hC,hport⟩ := FastTreeVertex.port c cut D hδ hR
  obtain ⟨B,hB,hprice⟩ := fastTree_majorant (half_pos hδ) hC
  refine ⟨B,hB,fun j a => ?_⟩
  have hn (i : Fin 4) : ∀ᵐ k : Shell 4 ∂volume, k i ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure Space3)) i 0
  filter_upwards [hn 0,hn 1] with k hk₀ hk₁ hU hV
  obtain ⟨hk,hm,hx,hy,hz⟩ := h.ports hR hU hV (norm_pos_iff.mpr hk₀) (norm_pos_iff.mpr hk₁)
  rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hk)]
  unfold product
  apply hprice hx.positive hy.positive hm
  · rw [FastTreeArrow.norm]
    exact hport X.vertex j a hx _
  · rw [FastTreeArrow.norm]
    exact hport Y.vertex j a hy _
  · rw [FastTreeArrow.norm]
    exact hport Z.vertex j a hz _

end FastTreeLayout

end QG.Scalar.Scattering
