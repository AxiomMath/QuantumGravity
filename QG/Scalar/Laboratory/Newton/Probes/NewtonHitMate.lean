import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSymmetries

/-! The Fock mate as conjugation on the clipped finite-mode polynomials. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition
open private wickVertexDyadic_mateConjugate wickVertexDyadic_mateConjugate_norm
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

set_option autoImplicit false

private abbrev hitMateConjugate := wickVertexDyadic_mateConjugate completedSectors

private theorem hitMate_conjugate_apply (T : Op completedHilbert) (v : completedHilbert.E) :
    hitMateConjugate T v = completedSectors.mate (T (completedSectors.mate v)) := rfl

private theorem hitMate_conjugate_involutive : Function.Involutive hitMateConjugate := by
  intro T
  apply ContinuousLinearMap.ext
  intro v
  simp only [hitMate_conjugate_apply]
  rw [completedSectors.mate_sq v, completedSectors.mate_sq (T v)]

private theorem hitMate_conjugate_adjoint (T : Op completedHilbert) :
    (hitMateConjugate T).adjoint = hitMateConjugate T.adjoint := by
  let S := completedSectors
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro u
  rw [(hitMateConjugate T).adjoint_inner_left, hitMate_conjugate_apply, hitMate_conjugate_apply]
  calc
    ⟪v, S.mate (T (S.mate u))⟫_ℂ = conj ⟪S.mate v, T (S.mate u)⟫_ℂ := by
      rw [← S.anti (S.mate v), S.mate_sq]
    _ = conj ⟪T.adjoint (S.mate v), S.mate u⟫_ℂ := by rw [T.adjoint_inner_left]
    _ = ⟪S.mate (T.adjoint (S.mate v)), u⟫_ℂ := by
      rw [← S.anti (T.adjoint (S.mate v)) (S.mate u), S.mate_sq]

/-- Conjugation by the physical antiunitary mate on the original Fock space. -/
def newtonHitMate : Op completedHilbert ≃⋆+* Op completedHilbert where
  toFun := hitMateConjugate
  invFun := hitMateConjugate
  left_inv := hitMate_conjugate_involutive
  right_inv := hitMate_conjugate_involutive
  map_add' T B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [hitMate_conjugate_apply, add_apply, completedSectors.mate_add]
  map_mul' T B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [hitMate_conjugate_apply, mul_apply_eq_comp]
    rw [completedSectors.mate_sq (B (completedSectors.mate v))]
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    exact (hitMate_conjugate_adjoint T).symm

theorem newtonHitMate_eq (T : Op completedHilbert) :
    newtonHitMate T = wickVertexDyadic_mateConjugate completedSectors T := rfl

theorem newtonHitMate_involutive : Function.Involutive newtonHitMate :=
  hitMate_conjugate_involutive

theorem newtonHitMate_symm : newtonHitMate.symm = newtonHitMate := by
  apply StarRingEquiv.ext
  intro T
  apply newtonHitMate.injective
  change newtonHitMate (newtonHitMate.symm T) = newtonHitMate (newtonHitMate T)
  rw [newtonHitMate.apply_symm_apply, newtonHitMate_involutive T]

private theorem hitMate_continuous : Continuous newtonHitMate := by
  have h : LipschitzWith 1 newtonHitMate := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun T B => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact wickVertexDyadic_mateConjugate_norm completedSectors (T - B)
  exact h.continuous

/-- Mate conjugation carries the lowering to the lowering of the reflected,
conjugated one-particle mode at the same input cut. -/
theorem newtonHitMate_lower (n : ℕ) {f : Amp} (hf : Amplitude f) :
    newtonHitMate (newtonHitLower n hf) = newtonHitLower n (mate_valid hf) := by
  cases n with
  | zero => simp [newtonHitLower]
  | succ n =>
    let S := completedSectors
    apply onTotal S.total
    rintro ⟨g, hg⟩
    change S.mate (newtonHitLower (n + 1) hf (S.mate (S.expVec g))) =
      newtonHitLower (n + 1) (mate_valid hf) (S.expVec g)
    have hPair := mate_pair f (realMate g)
    rw [mate_involutive g] at hPair
    rw [S.onMate g hg, newtonHitLower_coherent n hf (mate_valid hg), S.mate_smul,
      (newtonHitQ_symmetries n).2.2, S.onMate (realMate g) (mate_valid hg), mate_involutive g,
      newtonHitLower_coherent n (mate_valid hf) hg, hPair]

/-- Mate conjugation preserves finite-mode approximations in radial bands. -/
theorem newton_hit_mate_action (V : Set Space3)
    (hV : ∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V)) :
    NewtonHitAction V newtonHitMate := by
  let S := completedSectors
  refine ⟨hitMate_continuous, ?_, ?_, ?_⟩
  · intro z
    refine ⟨conj z, ContinuousLinearMap.ext fun v => ?_⟩
    change S.mate (z • S.mate v) = conj z • v
    rw [S.mate_smul, S.mate_sq]
  · intro n
    apply ContinuousLinearMap.ext
    intro v
    change S.mate (newtonHitQ n (S.mate v)) = newtonHitQ n v
    rw [(newtonHitQ_symmetries n).2.2, S.mate_sq]
  · intro f hf hSupp
    refine ⟨realMate f, mate_valid hf, ?_, fun n => newtonHitMate_lower n hf⟩
    have hNeg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
      Measure.measurePreserving_neg volume
    filter_upwards [hNeg.quasiMeasurePreserving.ae hSupp] with k hk hOut
    have hZero : f (-k) = 0 := hk (fun h => hOut ((hV _ _ (norm_neg k)).mp h))
    funext i
    simp [realMate, hZero]

end QG.Scalar.Laboratory
