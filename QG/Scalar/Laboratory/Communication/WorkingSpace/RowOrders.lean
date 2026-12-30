import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest
import QG.Spectral.Powers

/-! At a fixed programme size, the identity, opened rows and all
adjoint pairs require only two applications of a uniform order bound. -/

noncomputable section
open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Spectral Recognition

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {V : Set (Op H)} {m n p : ℕ}
  {A B : ℝ} {Q R : Op H}

def RowPrice (E : Spectrum H) (n m : ℕ) (C : ℝ) (R : Op H) : Prop :=
  ∀ ⦃v : H.E⦄ ⦃b : ℝ⦄, E.graphBound n v b → E.graphBound m (R v) (C*b)

def RowOrders (E : Spectrum H) (V : Set (Op H)) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ Q ∈ V, RowPrice E n m C Q ∧ RowPrice E n m C Q.adjoint

theorem RowPrice.one (hE : E.nonnegative) (hm : m ≤ n) (hA : 1 ≤ A) :
    RowPrice E n m A 1 := by
  rintro v b ⟨y, hy, hb⟩
  obtain ⟨z, hz, h⟩ := powerMono hE (Nat.cast_le.mpr hm) hy
  exact ⟨z, hz, (h.trans hb).trans (le_mul_of_one_le_left ((norm_nonneg _).trans hb) hA)⟩

theorem RowPrice.mul (hQ : RowPrice E n m B Q) (hR : RowPrice E p n A R) :
    RowPrice E p m (B*A) (Q*R) := by
  intro v b h
  rw [mul_assoc]
  exact hQ (hR h)

theorem RowOrders.returns_price (h : RowOrders E V) (hE : E.nonnegative) (m : ℕ) :
    ∃ p : ℕ, m ≤ p ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ Q ∈ returns V, RowPrice E p m C Q := by
  obtain ⟨n, hmn, B, hB, h₁⟩ := h m
  obtain ⟨p, hnp, A, hA, h₂⟩ := h n
  refine ⟨p, hmn.trans hnp, B*A, one_le_mul_of_one_le_of_one_le hB hA, ?_⟩
  rintro Q (rfl | hQ | ⟨⟨R,T⟩, ⟨hR,hT⟩, rfl⟩)
  · exact RowPrice.one hE (hmn.trans hnp) (one_le_mul_of_one_le_of_one_le hB hA)
  · simpa using ((h₁ Q hQ).1.mul (RowPrice.one hE hnp hA))
  · exact (h₁ R hR).2.mul (h₂ T hT).1

theorem returns_carry (U : Unitary H H) (V : Set (Op H)) :
    returns (carry U '' V) = carry U '' returns V := by
  have hOne : carry U (1 : Op H) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [carryApply]
    exact U.apply_symm_apply u
  have hm (Q R : Op H) : carry U (Q.adjoint * R) = (carry U Q).adjoint * carry U R := by
    rw [← carryAdj]
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨u, rfl⟩ := U.surjective u
    rw [carryAt]
    change U (Q.adjoint (R u)) = carry U Q.adjoint (carry U R (U u))
    rw [carryAt, carryAt]
  ext W
  constructor
  · rintro (rfl | ⟨R, hR, rfl⟩ | ⟨⟨_,_⟩, ⟨⟨Q,hQ,rfl⟩,⟨R,hR,rfl⟩⟩,rfl⟩)
    · exact ⟨1, mem_insert _ _, hOne⟩
    · exact ⟨R, .inr (.inl hR), rfl⟩
    · exact ⟨_, .inr (.inr ⟨(Q,R), ⟨hQ,hR⟩, rfl⟩), hm Q R⟩
  · rintro ⟨_, (rfl | hQ | ⟨⟨Q,R⟩, ⟨hQ,hR⟩, rfl⟩), rfl⟩
    · rw [hOne]
      exact mem_insert _ _
    · exact .inr (.inl (mem_image_of_mem _ hQ))
    · exact .inr (.inr ⟨(carry U Q, carry U R),
        ⟨mem_image_of_mem _ hQ, mem_image_of_mem _ hR⟩, (hm Q R).symm⟩)

end QG.Scalar.Measurements.Laboratory
