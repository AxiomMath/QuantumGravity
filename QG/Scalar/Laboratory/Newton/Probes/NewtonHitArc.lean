import QG.Scalar.Laboratory.Newton.Probes.NewtonHitContractions
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDual
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitIncident
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitInterpolation

/-! Transport of the physical count detector and its commutator along each partial
two-colour orbit. `sp:II:dy:local-test`. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- The detector is extended by the identity on every unused mode
before the auxiliary total cuts are applied. -/
theorem newton_hit_detector {V : Set Space3}
    (hV : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (cap n : ℕ) :
    newtonHitQ n * (1 - newton_hit_occupation_cut completedSectors e he ho cap) *
      newtonHitQ n ∈ newtonHitSpace V n := by
  let S := newtonHitAlgebra V
  obtain ⟨A,hA,h⟩ := newton_hit_occupation_cut_interpolation e he ho S
    (fun i => newtonHitAlgebra_lower (he i) (hV i))
    (fun i => newtonHitAlgebra_raise (he i) (hV i)) n cap
  apply newtonHitSpace_mem (S.sub_mem S.one_mem hA)
  filter_upwards [h] with m hm
  rw [Pi.sub_apply,Pi.one_apply,mul_assoc,mul_assoc,sub_mul,sub_mul,hm]

/-- One list of polynomial matrices at any desired precision suffices
for the full partial-time interval, both the transported projection
and its generator commutator. Both have rapid low output. -/
theorem newton_hit_arc (D : Bool → NewtonLocalGroup c) (q k : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ (i j : Bool) {V W : Set Space3}, V ⊆ W →
      NewtonHitContractions (D i) V → NewtonHitContractions (D j) W →
      ∀ A : Op completedHilbert, IsStarProjection A →
      A * (completedSectors.fock c.hbar).number.P (Iic B) = 0 →
      (∀ m, newtonHitQ m * A * newtonHitQ m ∈ newtonHitSpace V m) →
      ∀ {s : ℝ}, |s| ≤ c.hbar⁻¹ → ∀ n : ℕ, k ≤ n → n+1 ≤ ⌊B^5⌋₊ →
      let P := newtonHitConjugate (D j) (newtonHitConjugate (D i) A s)
      let X := fun t => newtonHitQ n * P t * newtonHitQ n
      let Y := fun t => newtonHitBracket (D j) n (P t)
      IsCompact ((fun t => (X t,Y t)) '' Icc (-c.hbar⁻¹) c.hbar⁻¹) ∧
      ∀ t : ℝ, |t| ≤ c.hbar⁻¹ →
        X t ∈ newtonHitSpace W n ∧ Y t ∈ newtonHitSpace W n ∧
        ‖newtonHitQ k * X t‖ ≤ (B^q)⁻¹ ∧ ‖newtonHitQ k * Y t‖ ≤ (B^q)⁻¹ := by
  filter_upwards [newton_hit_dual D q k,eventually_ge_atTop (0:ℝ)] with B low hB
  intro i j V W hVW h₀ h₁ A hA hKill hV s hs n hn hCap P X Y
  refine ⟨newton_hit_rotation_compact _ _ n isCompact_Icc,?_⟩
  intro t ht
  have hFirst := h₀.rotate hV
  have hBoth := h₁.rotate (A := newtonHitConjugate (D i) A s)
    (fun m => newtonHitSpace_mono hVW m (hFirst m s).1) n t
  refine ⟨hBoth.1,hBoth.2,?_,?_⟩
  all_goals
    have h := low i j hs ht A hA.isSelfAdjoint hA.norm_le
      hKill (n+1)
      (Nat.succ_le_succ hn) hCap
    have hQ (v : completedHilbert.E) : ‖newtonHitQ n v‖ ≤ ‖v‖ :=
      ((newtonHitQ n).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (newtonHitQ_le n))
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    specialize h (newtonHitQ n v)
  · unfold X
    rw [← mul_assoc,← mul_assoc,(newtonHitQ_mul hn).1]
    exact h.1.trans (mul_le_mul_of_nonneg_left (hQ v) (by positivity))
  · unfold Y
    rw [newtonHitBracket_eq (D j) (Nat.lt_succ_self n),← mul_assoc,← mul_assoc,
      (newtonHitQ_mul hn).1]
    exact h.2.trans (mul_le_mul_of_nonneg_left (hQ v) (by positivity))

end QG.Scalar.Laboratory
