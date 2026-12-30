import QG.Scalar.Scattering.Trees.Expansion.FastTreeIntegral
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! Scaling of the three creation or adjoint coefficients, both
Cartesian test densities and the free phase on the intermediate cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

open private planeTriple_ne_zero_ae from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

theorem fastTreeMomentum_smul (neg : Fin 7 → Bool) (e : Fin 7) (k : Shell 4) (a : ℝ) :
    fastTreeMomentum neg e (a • k) = a • fastTreeMomentum neg e k := by
  simp only [fastTreeMomentum,map_smul]
  split <;> simp

theorem FastTreeArrow.scale (A : FastTreeArrow) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (neg : Fin 7 → Bool) (s : Spins 7) (F : FastTreeFork) (h : F.fst ≠ F.snd)
    (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ k ∂volume, (Real.sqrt a : ℂ) * A.value c cut D neg s F j 1 (a • k) =
      A.value c cut D neg s F j a k := by
  filter_upwards [(F.pull neg h).ae planeTriple_ne_zero_ae] with k hk
  have he : F.pair neg (a • k) = a • F.pair neg k := by
    simp only [FastTreeFork.pair,fastTreeMomentum_smul]
    rfl
  have hscale := A.vertex.scale c cut D j ha (s F.fst) (s F.snd) (s F.parent) _ hk
  simp only [FastTreeArrow.value,he]
  split
  · simpa only [map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hscale
  · exact hscale

theorem fastTreeTrial_scale (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Sector n)
    (neg : Fin 7 → Bool) (U : Fin n → Fin 7) (i : Spins n) {a : ℝ} (ha : 0 < a) (k : Shell 4) :
    fastCubicTrial c σ (rescalePacket a u) (fastTreePacket neg U (a • k)) i =
      (((a⁻¹ * Real.sqrt a⁻¹) ^ n : ℝ) : ℂ) *
        fastCubicTrial c σ u (fastTreePacket neg U k) i := by
  have he : fastTreePacket neg U (a • k) ∘ σ = a • (fastTreePacket neg U k ∘ σ) := by
    funext b
    exact fastTreeMomentum_smul neg _ k a
  rw [fastCubicTrial, cartesian_rescale c a ha, he, dilatedSector, inv_smul_smul₀ ha.ne']
  rfl

theorem fastTreeEnergy_scale (I : Finset (Fin 7)) {a : ℝ} (ha : 0 < a) (k : Shell 4) :
    fastTreeEnergy I (a • k) = a * fastTreeEnergy I k := by
  simp only [fastTreeEnergy,map_smul,norm_smul,Real.norm_of_nonneg ha.le,Finset.mul_sum]

namespace FastTreeLayout
variable (L : FastTreeLayout) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (s : Spins 7) (X Y Z : FastTreeArrow)

theorem phase_scale (C : Finset (Fin 7)) (r r' : ℝ) {a : ℝ} (ha : 0 < a) (k : Shell 4) :
    L.phase C r r' (a • k) = L.phase C (a*r) (a*r') k := by
  simp only [phase,fastTreeEnergy_scale _ ha]
  congr 1
  ring

theorem Fits.product_scale {L : FastTreeLayout} {s : Spins 7}
    (h : L.Fits s) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ k ∂volume, (Real.sqrt a : ℂ)^3 * L.product c cut D s X Y Z j 1 (a • k) =
      L.product c cut D s X Y Z j a k := by
  filter_upwards [X.scale c cut D L.neg s L.left h.left.distinct j ha,
    Y.scale c cut D L.neg s L.right h.right.distinct j ha,
    Z.scale c cut D L.neg s L.middle h.middle.distinct j ha] with k hx hy hz
  unfold product
  rw [← hx,← hy,← hz]
  ring

end FastTreeLayout

end QG.Scalar.Scattering
