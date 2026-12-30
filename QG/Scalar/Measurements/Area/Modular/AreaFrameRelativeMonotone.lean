import QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeOperator
import QG.Witness.Apparatus

/-! Monotonicity of type-I relative entropy on nested physical frame reads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Witness QG.Recognition
open RelativeVariational
private theorem frameLeft_mul {H K E : Hilbert} (S : Split H K E) (A B : Op H) :
    S.left.pull (A * B) = S.left.pull A * S.left.pull B := by
  apply onTotal (pairTotal S)
  rintro ⟨x,y⟩
  simp only [S.first, mul_apply_eq_comp]

private theorem state_exists_ne_zero {H : Hilbert} (ρ : State H) : ∃ v : H.E, v ≠ 0 := by
  by_contra! hz
  have h := ρ.trace_one.tsum_eq
  simp only [hz (ρ.vec _), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] at h
  exact zero_ne_one h

private theorem splitLeft_injective {H K E : Hilbert} (S : Split H K E) (ρ : State E) :
    Function.Injective S.left.pull := by
  obtain ⟨u,hu⟩ := state_exists_ne_zero ρ
  have hk : ∃ v : K.E, v ≠ 0 := by
    by_contra! hz
    have h : (1 : Op E) = 0 := by
      apply onTotal (pairTotal S)
      rintro ⟨p,q⟩
      have hp : S.pair p q = 0 := by
        apply norm_eq_zero.mp
        rw [pairNorm, hz q, norm_zero, mul_zero]
      simp only [hp, map_zero]
    exact hu (by simpa using congrArg (fun A : Op E => A u) h)
  obtain ⟨v,hv⟩ := hk
  intro A B h
  ext a
  have hpair : S.pair (A a) v = S.pair (B a) v := by
    simpa only [S.first] using congrArg (fun C : Op E => C (S.pair a v)) h
  have hzero : S.pair (A a - B a) v = 0 := by
    change pairWith S v (A a - B a) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hpair
  have hn := congrArg norm hzero
  rw [pairNorm, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right (norm_ne_zero_iff.mpr hv)))

/-- Bounded variational tests establish monotonicity under a multiplicative
adjoint-preserving pullback, without imposing finite Hilbert dimension. -/
theorem relative_le_of_star_pull {H K : Hilbert}
    (ρ σ : State H) (r s : State K) (Φ : Op H → Op K)
    (hmul : ∀ A B, Φ (A * B) = Φ A * Φ B)
    (hstar : ∀ A, Φ A.adjoint = (Φ A).adjoint)
    (hρ : ∀ A, ρ.read A = r.read (Φ A)) (hσ : ∀ A, σ.read A = s.read (Φ A)) :
    relative ρ σ ≤ relative r s := by
  refine relative_le_of_optimal_tests ρ σ _ ?_
  intro a b F G I J n
  let Z := optimalTest F G I J n
  have he (A : Op H) (x : ℝ) : operatorTest ρ σ A x = operatorTest r s (Φ A) x := by
    simp only [operatorTest, hρ, hσ, hmul, hstar]
  simpa only [he] using operator_integral_le_relative r s (fun x => Φ (Z x))

/-- The relative entropies are monotone along the literal nested operator
ranges, using restrictions of the same two full-carrier states. -/
theorem frameRelative_monotone {H : Hilbert} {M : Algebra H} (F : Corners H M)
    (ρ σ : State H) (r s : ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hs : Restriction F σ s) :
    Monotone (fun n => relative (r n) (s n)) := by
  intro n m hnm
  let U := (F.view n).left.pull
  let V := (F.view m).left.pull
  have hIncl (A : Op (F.space n)) : U A ∈ range V := F.fill.1 hnm ⟨A,rfl⟩
  let Φ (A : Op (F.space n)) := (hIncl A).choose
  have he (A : Op (F.space n)) : V (Φ A) = U A := (hIncl A).choose_spec
  have hV : Function.Injective V := splitLeft_injective (F.view m) ρ
  refine relative_le_of_star_pull (r n) (s n) (r m) (s m) Φ (fun A B => ?_) (fun A => ?_) ?_ ?_
  · apply hV
    rw [he, show V (Φ A * Φ B) = V (Φ A) * V (Φ B) from frameLeft_mul _ _ _,
      he, he]
    exact frameLeft_mul _ _ _
  · apply hV
    rw [he, show V ((Φ A).adjoint) = (V (Φ A)).adjoint from pullAdjoint _ _, he]
    exact pullAdjoint _ _
  · intro A
    rw [hr n A, hr m (Φ A)]
    exact congrArg ρ.read (he A).symm
  · intro A
    rw [hs n A, hs m (Φ A)]
    exact congrArg σ.read (he A).symm

/-- A comparison valid on every frame bounds the relative limit on that
same sequence. This applies in particular to positive menu weights. -/
theorem frameRelative_tendsto {H : Hilbert} {M : Algebra H} (F : Corners H M)
    (ρ σ : State H) (r s : ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hs : Restriction F σ s) (C : ℝ≥0∞)
    (hC : ∀ n, relative (r n) (s n) ≤ C) :
    ∃ D ≤ C, Tendsto (fun n => relative (r n) (s n)) atTop (𝓝 D) :=
  ⟨⨆ n, relative (r n) (s n), iSup_le hC, tendsto_atTop_iSup (frameRelative_monotone F ρ σ r s hr hs)⟩

end QG.Scalar.Laboratory
