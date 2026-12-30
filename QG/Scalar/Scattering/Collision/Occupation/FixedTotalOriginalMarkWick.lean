import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick

/-! The original reference mark on the common finite-occupation core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

private def originalMarkWickSlot (A : CollisionData) (c : Constants)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) (pq : Shell 2 × Shell 3) : ℂ :=
  match j a with
  | .inl (d,e) => if allScalar i ∧ (∀ b ≠ a, j b = sc) then
      (originalMark A c pq.1 pq.2 a d e : ℂ) else 0
  | .inr _ => 0

private theorem originalMarkBlock_eq_slots (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    originalMarkBlock A c 2 3 p q i j = ∑ a, originalMarkWickSlot A c a i j (p,q) := by
  rw [originalMarkBlock_two_three]
  unfold marked
  apply Finset.sum_congr rfl
  intro a _
  cases hspin : j a with
  | inl d =>
    rcases d with ⟨b,d⟩
    simp only [originalMarkWickSlot, hspin]
    split <;> rfl
  | inr _ => simp only [originalMarkWickSlot, hspin]

private theorem originalMarkWickSlot_eq_zero_or_originalMark (A : CollisionData) (c : Constants)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    originalMarkWickSlot A c a i j = 0 ∨ ∃ d e,
      originalMarkWickSlot A c a i j = fun pq => (originalMark A c pq.1 pq.2 a d e : ℂ) := by
  cases hspin : j a with
  | inl d =>
    rcases d with ⟨b,d⟩
    by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · exact Or.inr ⟨b,d,funext fun pq => by simp only [originalMarkWickSlot, hspin, ite_eq_left h]⟩
    · exact Or.inl (funext fun pq => by simp only [originalMarkWickSlot, hspin, ite_eq_right h, Pi.zero_apply])
  | inr _ => exact Or.inl (funext fun pq => by simp [originalMarkWickSlot, hspin])

/-- Uniform convergence of the full original marked form, on each fixed
finite-occupation input against all finite-occupation tests. -/
theorem eventually_fixedTotalOriginalMarkCore_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (hA : A.ratio = ratio)
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (u : fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in f, ∀ v : fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future,
      ‖fixedTotalOccupationCoreElement (originalMarkBlock A c)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
        fixedTotalOccupationCoreElement (originalMarkBlock A c)
          (fixedTotalQuarticPhysicalCoreVector Q hQ u)
          (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  refine eventually_fixedTotalMarkedCore_formError (originalMarkBlock A c)
    (fixedTotalOriginalMark_support A c) (symmetric_originalMarkBlock A c)
    (originalMarkWickSlot A c) (originalMarkBlock_eq_slots A c) ?_ ?_ hP hQ hPQ ?_ u hη
  · intro a i j
    rcases originalMarkWickSlot_eq_zero_or_originalMark A c a i j with h | ⟨d,e,h⟩
    · rw [h]
      exact measurable_const
    · rw [h]
      exact Complex.continuous_ofReal.measurable.comp (measurable_originalMark A c a d e)
  · intro a i j
    rcases originalMarkWickSlot_eq_zero_or_originalMark A c a i j with h | ⟨d,e,h⟩
    · rw [h]
      exact fun L _ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ => by simp⟩
    · rw [h]
      exact fixedTotalOriginalMark_softBound A c hA a d e
  · intro n a i j k l r
    rcases originalMarkWickSlot_eq_zero_or_originalMark A c a i j with h | ⟨d,e,h⟩
    · rw [h]
      exact Eventually.of_forall fun z => by
        simpa only [fixedTotalMarkedCoeff, Pi.zero_apply, mul_zero, zero_mul] using
          (continuousAt_const (x := Q) (y := (0 : ℂ)))
    · rw [h]
      exact ae_continuousAt_fixedTotalOriginalMarkCoeff A c a d e n i j k l r hQ

end QG.Scalar.Scattering
