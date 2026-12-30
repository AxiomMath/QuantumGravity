import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Boson.Products
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Extension of the ordered ends from product packets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

private theorem extendHilbertFamily {ι E G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (p : ι → E) (q : ι → G) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (k : ℕ) (v : Fin k → ι) (z : Fin k → ℂ),
      ‖∑ i, z i • q (v i)‖ ≤ B * ‖∑ i, z i • p (v i)‖) :
    ∃ T : E →L[ℂ] G, (∀ i, T (p i) = q i) ∧ ∀ x, ‖T x‖ ≤ B * ‖x‖ := by
  classical
  let a := Finsupp.linearCombination ℂ p
  let b := Finsupp.linearCombination ℂ q
  let K := (LinearMap.range a).topologicalClosure
  let e := a.codRestrict K fun z => (LinearMap.range a).le_topologicalClosure
    (LinearMap.mem_range_self a z)
  have hDense : DenseRange e := by
    change Dense (Set.range (e : (ι →₀ ℂ) → K))
    rw [Subtype.dense_iff, ← Set.range_comp]
    exact subset_rfl
  have hNorm (z : ι →₀ ℂ) : ‖b z‖ ≤ B * ‖e z‖ := by
    let f := (Fintype.equivFin z.support).symm
    have hSum {V : Type} [AddCommMonoid V] [Module ℂ V] (m : ι → V) :
        Finsupp.linearCombination ℂ m z = ∑ i, z (f i) • m (f i) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
      exact (Equiv.sum_comp f (fun j : ↥z.support => z j • m j)).symm
    change ‖Finsupp.linearCombination ℂ q z‖ ≤ B * ‖Finsupp.linearCombination ℂ p z‖
    rw [hSum q, hSum p]
    exact h _ (fun i => f i) (fun i => z (f i))
  let L := b.extendOfNorm e
  refine ⟨L.comp K.orthogonalProjectionOnto, ?_, ?_⟩
  · intro i
    let z : ι →₀ ℂ := Finsupp.single i 1
    have ha : a z = p i := by simp [a, z]
    have hb : b z = q i := by simp [b, z]
    change L (K.orthogonalProjectionOnto (p i)) = q i
    rw [← ha]
    have hProj : K.orthogonalProjectionOnto (a z) = e z :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self (e z)
    rw [hProj]
    exact (LinearMap.extendOfNorm_eq hDense ⟨B, hNorm⟩ z).trans hb
  · intro x
    change ‖L (K.orthogonalProjectionOnto x)‖ ≤ B * ‖x‖
    exact (LinearMap.norm_extendOfNorm_apply_le hDense B hNorm _).trans
      (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) hB)

private abbrev OrderedLp (n : ℕ) :=
  PiLp 2 (fun _ : Spins n => Lp ℂ 2 (volume : Measure (Shell n)))

private def orderedLp {n : ℕ} (u : Sector n) : OrderedLp n :=
  WithLp.toLp 2 (fun i => sqRep volume (fun k => u k i))

private theorem orderedLp_inner {n : ℕ} {u v : Sector n}
    (hu : ∀ i, MemLp (fun k => u k i) 2 volume)
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume) :
    ⟪orderedLp u, orderedLp v⟫_ℂ = sectorInner u v := by
  rw [PiLp.inner_apply, sectorInner, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => sqInner (hu i) (hv i)
  · exact fun i _ => (hu i).star.integrable_mul (hv i)

private theorem orderedLp_congr {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) (hv : ∀ i, MemLp (fun k => v k i) 2 volume) :
    orderedLp u = orderedLp v := by
  ext i : 1
  change sqRep volume (fun k => u k i) = sqRep volume (fun k => v k i)
  have hi : (fun k => u k i) =ᵐ[volume] (fun k => v k i) :=
    h.mono fun _ hk => congrFun hk i
  exact Lp.ext ((sqCoe (MemLp.ae_eq hi.symm (hv i))).trans (hi.trans (sqCoe (hv i)).symm))

private theorem orderedLp_cartesian_linear {n : ℕ} (c : Constants) {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    orderedLp (cartesian c (a • u + v)) =
      a • orderedLp (cartesian c u) + orderedLp (cartesian c v) := by
  ext i : 1
  let f := fun k => cartesian c u k i
  let g := fun k => cartesian c v k i
  change sqRep volume (fun k => cartesian c (a • u + v) k i) =
    a • sqRep volume f + sqRep volume g
  have he : (fun k => cartesian c (a • u + v) k i) = a • f + g := by
    funext k
    simp [cartesian, f, g, add_div, mul_div_assoc]
  rw [he, sqAdd ((hu.1 i).const_smul a) (hv.1 i), sqSmul a (hu.1 i)]

/-- A bound by the Cartesian Gram matrix on all finite packet combinations
gives a linear extension to ordered sectors with the same norm bound. -/
theorem orderedExtension {n : ℕ} {H : Hilbert} (c : Constants)
    (d : (Fin n → Amp) → H.E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (k : ℕ) (g : Fin k → Fin n → Amp) (z : Fin k → ℂ),
      (∀ i j, Amplitude (g i j)) →
      ‖∑ i, z i • d (g i)‖ ^ 2 ≤ B ^ 2 *
        (∑ i, ∑ l, conj (z i) * z l * ∏ j, pairAmp (g i j) (g l j)).re) :
    ∃ C : Sector n → H.E,
      (∀ g, (∀ i, Amplitude (g i)) → C (invariant c (productLabel g)) = d g) ∧
      ∀ u, Ordered (cartesian c u) →
        ‖C u‖ ≤ B * normSector (cartesian c u) ∧
        ∀ v, Ordered (cartesian c v) → ∀ a : ℂ, C (a • u + v) = a • C u + C v := by
  let A := {g : Fin n → Amp // ∀ i, Amplitude (g i)}
  let p (g : A) := orderedLp (productLabel g.1)
  let q (g : A) := d g.1
  have hPair (f g : A) : ⟪p f, p g⟫_ℂ = ∏ j, pairAmp (f.1 j) (g.1 j) := by
    calc
      _ = sectorInner (productSector f.1) (productSector g.1) :=
        orderedLp_inner (product_mem f.2) (product_mem g.2)
      _ = _ := product_inner f.1 g.1
  have hFinite (k : ℕ) (g : Fin k → A) (z : Fin k → ℂ) :
      ‖∑ i, z i • q (g i)‖ ≤ B * ‖∑ i, z i • p (g i)‖ := by
    have hGram : ‖∑ i, z i • p (g i)‖ ^ 2 =
        (∑ i, ∑ l, conj (z i) * z l * ∏ j, pairAmp ((g i).1 j) ((g l).1 j)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hPair, Finset.mul_sum]
      change (∑ l, ∑ i, z l * (conj (z i) * ∏ j, pairAmp ((g i).1 j) ((g l).1 j))).re = _
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
    rw [mul_pow, hGram]
    exact h k (fun i => (g i).1) z fun i => (g i).2
  obtain ⟨T, hT, hNorm⟩ := extendHilbertFamily p q hB hFinite
  refine ⟨fun u => T (orderedLp (cartesian c u)), ?_, ?_⟩
  · intro g hg
    change T (orderedLp (cartesian c (invariant c (productLabel g)))) = d g
    rw [orderedLp_congr (ae_cartesian_invariant c (productLabel g)) (product_mem hg)]
    exact hT ⟨g, hg⟩
  · intro u hu
    refine ⟨(hNorm _).trans_eq ?_, ?_⟩
    · rw [normSector, ← orderedLp_inner hu.1 hu.1]
      let uLp := orderedLp (cartesian c u)
      change B * ‖uLp‖ = B * Real.sqrt (RCLike.re ⟪uLp, uLp⟫_ℂ)
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _)]
    · intro v hv a
      change T (orderedLp (cartesian c (a • u + v))) =
        a • T (orderedLp (cartesian c u)) + T (orderedLp (cartesian c v))
      rw [orderedLp_cartesian_linear c hu hv a, map_add, map_smul]

end QG.Scalar.Scattering
