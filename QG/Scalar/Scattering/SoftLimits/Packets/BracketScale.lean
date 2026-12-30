import QG.Scalar.Scattering.PhaseSpace.MeasureScale
import QG.Scalar.Scattering.PhaseSpace.MeasureSymmetry
import QG.Scalar.Scattering.Trees.Vertices.TreeScale

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

theorem conservation_dilate_map {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (a : ℝ) (ha : 0 < a) :
    μ.map (fun z => a⁻¹ • z) = ENNReal.ofReal (a ^ (2 * (r + s)) / a ^ 4) • μ := by
  let e : (Shell r × Shell s) ≃ₜ (Shell r × Shell s) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  let J := a ^ (2 * (r + s)) / a ^ 4
  have hJ : 0 < J := by dsimp [J]; positivity
  let U := {z : Shell r × Shell s | massShell z.1 ∧ massShell z.2}
  have hreg : ∀ᵐ z ∂μ, z ∈ U := hμ.1.mono fun _ hz => ⟨hz.1, hz.2.1⟩
  change μ.map e = ENNReal.ofReal J • μ
  refine measure_ext_open (U := U)
    ((isOpen_massShell.preimage continuous_fst).inter (isOpen_massShell.preimage continuous_snd))
    (e.measurableEmbedding.ae_map_iff.mpr ?_) (Measure.ae_smul_measure hreg _) ?_
  · filter_upwards [hreg] with z hz
    exact ⟨(massShell_dilate a⁻¹ (inv_pos.mpr ha) z.1).mpr hz.1,
      (massShell_dilate a⁻¹ (inv_pos.mpr ha) z.2).mpr hz.2⟩
  intro f hc hs ht
  rw [e.measurableEmbedding.integrable_map_iff, e.measurableEmbedding.integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal hJ.le, smul_eq_mul]
  exact ⟨(hμ.2 (f ∘ e) (hc.comp e.continuous) (hs.comp_homeomorph e)
      (tsupport_dilate_regular f a⁻¹ (inv_pos.mpr ha) ht)).1,
    (hμ.2 f hc hs ht).1.smul_measure ENNReal.ofReal_ne_top,
    conservation_dilate_real hμ a ha f hc hs ht⟩

private theorem symmetrize_rescalePacket {n : ℕ} (a : ℝ) (u : Sector n)
    (p : Shell n) (i : Spins n) :
    symmetrize (rescalePacket a u) p i =
      (((a⁻¹ : ℝ) ^ n : ℝ) : ℂ) * symmetrize u (a⁻¹ • p) i := by
  simp only [symmetrize, rescalePacket, ← Finset.mul_sum, mul_div_assoc]
  rfl

private theorem contraction_tree_rescale {c : Constants} {r s : ℕ}
    (u : Sector r) (v : Sector s) (a : ℝ) (ha : 0 < a) (z : Shell r × Shell s) :
    contraction (treeEntry c) (symmetrize (rescalePacket a u))
        (symmetrize (rescalePacket a v)) z =
      (a ^ 2 * (a⁻¹) ^ (r + s) : ℝ) •
        contraction (treeEntry c) (symmetrize u) (symmetrize v) (a⁻¹ • z) := by
  have hentry (i : Spins r) (j : Spins s) :
      treeEntry c z.1 z.2 i j =
        (a ^ 2 : ℝ) • treeEntry c (a⁻¹ • z.1) (a⁻¹ • z.2) i j := by
    simpa only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using
      treeEntry_dilate c a ha (a⁻¹ • z.1) (a⁻¹ • z.2) i j
  simp only [contraction, symmetrize_rescalePacket, hentry, map_mul, Complex.conj_ofReal,
    Prod.smul_fst, Prod.smul_snd, Complex.real_smul, pow_add, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bracketTree_dilate {c : Constants} {x : Realized c} (p : Packets x) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Sector r) (v : Sector s) (a : ℝ) (ha : 0 < a) :
    bracketTree p (rescalePacket a u) (rescalePacket a v) =
      (a ^ (r + s - 2) : ℝ) • bracketTree p u v := by
  let f := contraction (treeEntry c) (symmetrize u) (symmetrize v)
  let B := a ^ 2 * (a⁻¹) ^ (r + s)
  let J := a ^ (2 * (r + s)) / a ^ 4
  have hJ : 0 < J := by dsimp [J]; positivity
  let e : (Shell r × Shell s) ≃ₜ (Shell r × Shell s) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  have hI : (∫ z, f (a⁻¹ • z) ∂p.measure r s) = J • ∫ z, f z ∂p.measure r s := by
    change (∫ z, f (e z) ∂p.measure r s) = _
    rw [← e.measurableEmbedding.integral_map f]
    change (∫ z, f z ∂(p.measure r s).map (fun z => a⁻¹ • z)) = _
    rw [conservation_dilate_map (p.coarea r s hr hs) a ha, integral_smul_measure,
      ENNReal.toReal_ofReal hJ.le]
  have hscale : B * J = a ^ (r + s - 2) := by
    have hpow : a ^ (2 * (r + s)) = a ^ (r + s) * a ^ (r + s - 2) * a ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    dsimp only [B, J]
    rw [hpow, inv_pow]
    field_simp [ha.ne']
  have htest (z : Shell r × Shell s) :
      contraction (treeEntry c) (symmetrize (rescalePacket a u))
          (symmetrize (rescalePacket a v)) z = B • f (a⁻¹ • z) :=
    contraction_tree_rescale u v a ha z
  calc
    _ = (B • ∫ z, f (a⁻¹ • z) ∂p.measure r s) / Real.sqrt (s.factorial * r.factorial : ℝ) := by
      simp only [bracketTree, htest, integral_smul]
    _ = _ := by
      rw [hI, smul_smul, hscale]
      simp only [bracketTree, f, Complex.real_smul, mul_div_assoc]

end QG.Scalar.Scattering
