import QG.Scalar.Scattering.Trees.Vertices.Normalized
import QG.Scalar.Scattering.Trees.Vertices.Polarization
import QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth
import QG.Scalar.Scattering.Trees.Vertices.Reconstruct
import QG.Scalar.Scattering.Trees.Vertices.TreeExpansion

/-! Ordered packets that reconstruct the chosen scalar and tensor crossing modes. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering

open ScalarModel

open private traceWith_spatial from QG.Scalar.Scattering.Trees.Vertices.Polarization
open private contDiffAt_matrix_iff from QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth

private def crossingFactor : Component → Amp
  | .inr _ => fun _ a => if a = sc then 1 else 0
  | .inl i => fun z a => traceWith (basisMode z a).1 (basisMode z (.inl i)).1

private theorem crossingFactor_real (i : Component) (z : Space3) (a : Component) :
    ((crossingFactor i z a).re : ℂ) = crossingFactor i z a := by
  rcases i with ⟨i, j⟩ | i
  · rcases a with ⟨a, b⟩ | a
    · simp only [crossingFactor, basisMode, traceWith_spatial, Complex.ofReal_re]
    · simp [crossingFactor, basisMode, scalarMode, traceWith]
  · by_cases h : a = sc <;> simp [crossingFactor, h]

private theorem crossingFactor_conj (i : Component) (z : Space3) (a : Component) :
    conj (crossingFactor i z a) = crossingFactor i z a :=
  Complex.conj_eq_iff_re.mpr (crossingFactor_real i z a)

private theorem crossingFactor_smooth (i : Component) (z : Space3) (hz : z ≠ 0) (a : Component)
    (m : ℕ) : ContDiffAt ℝ m (fun q => crossingFactor i q a) z := by
  rcases i with i | i
  · change ContDiffAt ℝ m (fun q => traceWith (basisMode q a).1 (basisMode q (.inl i)).1) z
    have h : ContDiffAt ℝ ∞ (fun q => traceWith (basisMode q a).1 (basisMode q (.inl i)).1) z := by
      unfold traceWith
      exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
        ((contDiffAt_matrix_iff.mp (smooth_basisMode hz a).fst) k l).mul
          ((contDiffAt_matrix_iff.mp (smooth_basisMode hz (.inl i)).fst) k l)
    exact h.of_le (by simp)
  · exact contDiffAt_const

private theorem crossingFactor_screen (i : Component) (z : Space3) (hz : z ≠ 0) :
    Screen z (crossingFactor i z) := by
  rcases i with i | i
  · exact screen_traceWith z hz (basisMode z (.inl i)).1
  · simp [Screen, crossingFactor, tt, sc]

private theorem crossingFactor_reconstruct (z : Space3) (hz : z ≠ 0) (i : Component) :
    ∑ a : Component, (crossingFactor i z a).re • basisMode z a = basisMode z i := by
  rcases i with ⟨i, j⟩ | i
  · let T : Mat3 := TTproject z (symmetricBasis i j)
    have hT (a b : Axis) : T a b = ttBasisCoeff z a b i j := ttBasis_apply z a b i j
    have hScreen := ttBasis_real_screen hz i j
    simp only [← hT] at hScreen
    have hReconstruct := reconstruct_tensor z T hScreen.1 hScreen.2.1 hScreen.2.2
    calc
      _ = ∑ a : Component, conj (traceWith (basisMode z a).1 (spatialPolarization T).1) •
          basisMode z a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact congrArg (fun w : ℂ => w • basisMode z a)
          ((crossingFactor_real (.inl (i, j)) z a).trans (crossingFactor_conj (.inl (i, j)) z a).symm)
      _ = _ := hReconstruct
  · cases i
    simp [crossingFactor, sc, basisMode]

private theorem crossingFactor_zero_of_spin (i a : Component) (z : Space3)
    (h : ¬ (a = sc ↔ i = sc)) : crossingFactor i z a = 0 := by
  rcases i with i | i
  · have ha : a = sc := by
      by_contra ha
      exact h (iff_of_false ha (by simp [sc]))
    subst a
    simp [crossingFactor, sc, basisMode, scalarMode, traceWith]
  · cases i
    have ha : a ≠ sc := fun ha => h (iff_of_true ha rfl)
    simp [crossingFactor, ha]

private theorem crossing_product_contraction {r s : ℕ} (c : Constants) (p : Shell r) (q : Shell s)
    (hp : ∀ l, p l ≠ 0) (hq : ∀ l, q l ≠ 0) (i : Spins r) (j : Spins s)
    (A : Shell r → ℝ) (B : Shell s → ℝ) :
    contraction (treeEntry c) (productPacket A (fun l => crossingFactor (i l)))
        (productPacket B (fun l => crossingFactor (j l))) (p, q) =
      ((A p * B q : ℝ) : ℂ) * treeEntry c p q i j := by
  let a (l : Fin r) (σ : Component) := (crossingFactor (i l) (p l) σ).re
  let b (l : Fin s) (σ : Component) := (crossingFactor (j l) (q l) σ).re
  have hInMode (l : Fin r) :
      (∑ σ : Component, a l σ • basisMode (p l) σ) = basisMode (p l) (i l) :=
    crossingFactor_reconstruct (p l) (hp l) (i l)
  have hOutMode (l : Fin s) :
      (∑ σ : Component, b l σ • basisMode (q l) σ) = basisMode (q l) (j l) :=
    crossingFactor_reconstruct (q l) (hq l) (j l)
  have hExpansion := tree_spin_expansion c p q a b
  simp only [hInMode, hOutMode] at hExpansion
  change treeEntry c p q i j = _ at hExpansion
  rw [hExpansion]
  simp only [contraction, productPacket, map_mul, map_prod, crossingFactor_conj, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_prod, a, b, crossingFactor_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  ac_rfl

/-- A nonzero mixed tree entry admits normalized localized packets whose ordered contraction
is that entry times a nonnegative envelope. -/
theorem crossing_packets {c : Constants} {x : Realized c} (p : Packets x)
    (k : Shell 2) (l : Shell 3) (hk : Function.Injective k) (hl : Function.Injective l)
    (i : Spins 2) (j : Spins 3) (hi : mixedPair i) (ht : treeEntry c k l i j ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (h : Hard (Metric.closedBall k δ) (Metric.closedBall l δ)) :
    ∃ (u : Sector 2) (v : Sector 3), supported (Metric.closedBall k δ) u ∧
      supported (Metric.closedBall l δ) v ∧ (∀ a, Continuous (fun z => u z a)) ∧
      (∀ a, Continuous (fun z => v z a)) ∧
      (∀ᵐ z ∂volume, ∀ a, ¬ mixedPair a → u z a = 0) ∧
      ‖p.inject 2 u‖ = 1 ∧ ‖p.inject 3 v‖ = 1 ∧
      ∃ B : Shell 2 × Shell 3 → ℝ, 0 < B (k, l) ∧
        ∀ z ∈ Metric.closedBall k δ ×ˢ Metric.closedBall l δ,
          0 ≤ B z ∧ contraction (treeEntry c) u v z = (B z : ℂ) * treeEntry c z.1 z.2 i j := by
  obtain ⟨_, _, b, hb, hK, hL, _⟩ := h
  have hK₀ (q : Shell 2) (hq : q ∈ Metric.closedBall k δ) (a : Fin 2) : q a ≠ 0 :=
    norm_pos_iff.mp (hb.trans_le ((hK q hq).1 a))
  have hL₀ (q : Shell 3) (hq : q ∈ Metric.closedBall l δ) (a : Fin 3) : q a ≠ 0 :=
    norm_pos_iff.mp (hb.trans_le ((hL q hq).1 a))
  let f (a : Fin 2) := crossingFactor (i a)
  let g (a : Fin 3) := crossingFactor (j a)
  have hCentral :
      contraction (treeEntry c) (productPacket (fun _ => 1) f) (productPacket (fun _ => 1) g)
        (k, l) ≠ 0 := by
    rw [crossing_product_contraction c k l
      (hK₀ k (Metric.mem_closedBall_self hδ.le)) (hL₀ l (Metric.mem_closedBall_self hδ.le)) i j]
    simpa only [one_mul, Complex.ofReal_one] using ht
  have hF (a : Fin 2) : ∃ σ, f a (k a) σ ≠ 0 := by
    by_contra! ha
    apply hCentral
    have hZero (σ : Spins 2) : productPacket (fun _ => 1) f k σ = 0 := by
      simp only [productPacket, Complex.ofReal_one, one_mul]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (ha (σ a))
    simp only [contraction, hZero, mul_zero, Finset.sum_const_zero]
  have hG (a : Fin 3) : ∃ σ, g a (l a) σ ≠ 0 := by
    by_contra! ha
    apply hCentral
    have hZero (σ : Spins 3) : productPacket (fun _ => 1) g l σ = 0 := by
      simp only [productPacket, Complex.ofReal_one, one_mul]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (ha (σ a))
    simp only [contraction, hZero, map_zero, zero_mul, Finset.sum_const_zero]
  choose i₀ hi₀ using hF
  choose j₀ hj₀ using hG
  obtain ⟨A, hA, hAc, hAs, hAd, hAn⟩ := normalized_product p k hk δ hδ hK₀ f
    (fun a => crossingFactor_smooth (i a)) (fun a => crossingFactor_screen (i a)) i₀ hi₀
  obtain ⟨B, hB, hBc, hBs, hBd, hBn⟩ := normalized_product p l hl δ hδ hL₀ g
    (fun a => crossingFactor_smooth (j a)) (fun a => crossingFactor_screen (j a)) j₀ hj₀
  refine ⟨productPacket A f, productPacket B g, hAs, hBs,
    fun a => (hAd a 0).continuous, fun a => (hBd a 0).continuous, ?_, hAn, hBn,
    fun z => A z.1 * B z.2, mul_pos hAc hBc, ?_⟩
  · apply Eventually.of_forall
    intro q σ hσ
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, ¬ (σ a = sc ↔ i a = sc) := by
      by_contra! hSame
      exact hσ (by simpa only [mixedPair, ne_eq, hSame 0, hSame 1] using hi)
    rw [productPacket, Finset.prod_eq_zero (Finset.mem_univ a)
      (crossingFactor_zero_of_spin (i a) (σ a) (q a) ha), mul_zero]
  · intro z hz
    exact ⟨mul_nonneg (hA z.1) (hB z.2),
      crossing_product_contraction c z.1 z.2 (hK₀ z.1 hz.1) (hL₀ z.2 hz.2) i j A B⟩

end QG.Scalar.Scattering
