import QG.Scalar.Scattering.Collision.Angular.Adjoint

/-! Exact adjoints through the spectator integrals and the finite sector sum. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

def SymmetricBlocks (M : BlockLaw) : Prop :=
  ∀ r s, ∀ k : Shell r, ∀ l : Shell s, ∀ i j, total k = total l →
    M s r l k j i = conj (M r s k l i j)

theorem symmetric_prescription (A : CollisionData) (c : Constants) (full : Bool) :
    SymmetricBlocks (prescribedBlock A c full) :=
  fun _ _ k l i j h => prescribedBlock_adjoint A c full k l i j h

theorem symmetric_ordinaryScale (c : Constants) (A : CollisionData) (d : ℕ) (t : ℝ) :
    SymmetricBlocks (ordinaryScale c A d t) := by
  intro r s k l i j h
  have ht : total (Real.exp t • k) = total (Real.exp t • l) := by
    rw [total_smul _ (Real.exp_pos t).le, total_smul _ (Real.exp_pos t).le, h]
  simp only [ordinaryScale, Nat.add_comm s r, ordinaryBlock_adjoint A c _ _ i j ht,
    apply_ite (starRingEnd ℂ), map_mul, Complex.conj_ofReal, map_zero]

variable {c : Constants} {x : Realized c} {M : BlockLaw}

theorem contraction_swap_integral (p : Packets x) (hM : SymmetricBlocks M)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Sector r) (v : Sector s) :
    (∫ z, contraction (M s r) v u z ∂p.measure s r) =
      conj (∫ z, contraction (M r s) u v z ∂p.measure r s) := by
  have hμ := p.coarea r s hr hs
  have hm := conservation_swap_preserving (p.coarea s r hs hr) hμ
  rw [← hm.integral_comp (Homeomorph.prodComm _ _).measurableEmbedding, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hμ.1] with z hz
  simp only [contraction, Prod.fst_swap, Prod.snd_swap, map_sum, map_mul, Complex.conj_conj,
    fun i j => hM r s z.1 z.2 i j hz.2.2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem lifted_adjoint (p : Packets x) (hM : SymmetricBlocks M) (r s n : ℕ)
    (u v : x.H.E) :
    lifted p M s r n v u = conj (lifted p M r s n u v) := by
  by_cases h : 2 ≤ r ∧ 2 ≤ s
  · simp only [lifted, ite_eq_left h, ite_eq_left h.symm, map_mul, Complex.conj_ofReal, map_sum,
      mul_comm (s.factorial : ℝ) (r.factorial : ℝ),
      mul_comm ((s+n).factorial : ℝ) ((r+n).factorial : ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [contraction_swap_integral p hM h.1 h.2, integral_conj]
  · have hs : ¬(2 ≤ s ∧ 2 ≤ r) := fun h' => h h'.symm
    simp only [lifted, ite_eq_right h, ite_eq_right hs, map_zero]

theorem liftElement_adjoint (p : Packets x) (hM : SymmetricBlocks M)
    (N : ℕ) (u v : x.H.E) : liftElement p M N v u = conj (liftElement p M N u v) := by
  unfold liftElement
  rw [Finset.sum_comm]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [min_comm b a]
  exact Finset.sum_congr rfl fun n _ => lifted_adjoint p hM _ _ n u v

theorem prescribed_lift_adjoint (p : Packets x) (A : CollisionData) (full : Bool)
    (N : ℕ) (u v : x.H.E) :
    liftElement p (prescribedBlock A c full) N v u =
      conj (liftElement p (prescribedBlock A c full) N u v) :=
  liftElement_adjoint p (symmetric_prescription A c full) N u v

end QG.Scalar.Scattering
