import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPackedReserve
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral

/-! Keep the original spectral read on the released projection and assign
its orthogonal complement one inactive setting. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
open QG.ScalarModel QG.Recognition

namespace QG.Scalar.Microscopic.InactiveOpeningSpectrum

open private boundedSmul from QG.Spectral.Continuous

variable {H : Hilbert} {X : Type} [MeasurableSpace X]
  (S : Spectral H X) (Q : Op H) (dormant : X)

private def event (E : Set X) : Op H :=
  S.P E * Q + if dormant ∈ E then 1 - Q else 0

variable (hQ : IsStarProjection Q)
  (hComm : ∀ E, MeasurableSet E → Commute Q (S.P E))

private theorem event_apply (E : Set X) (v : H.E) :
    event S Q dormant E v = S.P E (Q v) + if dormant ∈ E then v - Q v else 0 := by
  by_cases hm : dormant ∈ E <;> simp [event, hm]

include hQ hComm in
private def events : Events H X where
  P := event S Q dormant
  unit := by
    ext v
    rw [event_apply, S.unit, one_apply_eq_self, ite_eq_left (mem_univ dormant)]
    abel
  symm E hE := by
    show star (event S Q dormant E) = event S Q dormant E
    have hL : star (S.P E * Q) = S.P E * Q := by
      rw [star_mul, hQ.isSelfAdjoint.star_eq, (S.symm E hE).star_eq, (hComm E hE).eq]
    have hR : star (1 - Q) = 1 - Q := by
      rw [star_sub, star_one, hQ.isSelfAdjoint.star_eq]
    by_cases hm : dormant ∈ E <;> simp [event, hm, hL, hR]
  inter E F hE hF := by
    have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
    have hL : S.P E * Q * (S.P F * Q) = S.P (E ∩ F) * Q := by
      rw [mul_assoc (S.P E), ← mul_assoc Q, (hComm F hF).eq, mul_assoc (S.P F),
        hQQ, ← mul_assoc, ← S.inter E F hE hF]
    have h₁ : S.P E * Q * (1 - Q) = 0 := by
      rw [mul_assoc, mul_sub, mul_one, hQQ, sub_self, mul_zero]
    have h₂ : (1 - Q) * (S.P F * Q) = 0 := by
      rw [sub_mul, one_mul, ← mul_assoc Q, (hComm F hF).eq, mul_assoc (S.P F), hQQ, sub_self]
    have h₃ : (1 - Q) * (1 - Q) = 1 - Q := hQ.one_sub.isIdempotentElem.eq
    by_cases hEd : dormant ∈ E <;> by_cases hFd : dormant ∈ F <;>
      simp only [event, mem_inter_iff, hEd, hFd, true_and, false_and, ite_true, ite_false,
        add_zero, add_mul, mul_add, hL, h₁, h₂, h₃, zero_add]

include hQ hComm in
private theorem events_empty : (events S Q dormant hQ hComm).P ∅ = 0 := by
  ext v
  change event S Q dormant ∅ v = 0
  rw [event_apply, ite_eq_right (notMem_empty dormant), add_zero]
  exact (lawZero S MeasurableSet.empty (Q v)).mp measure_empty

include hQ hComm in
private theorem events_add (D : ℕ → Set X) (hd : ∀ n, MeasurableSet (D n))
    (hp : Pairwise fun i j => Disjoint (D i) (D j)) (v : H.E) :
    HasSum (fun n => (events S Q dormant hQ hComm).P (D n) v)
      ((events S Q dormant hQ hComm).P (⋃ n, D n) v) := by
  have hk : HasSum (fun n => if dormant ∈ D n then v - Q v else 0)
      (if dormant ∈ ⋃ n, D n then v - Q v else 0) := by
    by_cases hm : dormant ∈ ⋃ n, D n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hm
      rw [ite_eq_left hm]
      have hsingle : HasSum (fun i => if dormant ∈ D i then v - Q v else 0)
          (if dormant ∈ D n then v - Q v else 0) := by
        apply hasSum_single n
        intro i hi
        rw [ite_eq_right (fun he => (Set.disjoint_left.mp (hp hi)) he hn)]
      simpa only [ite_eq_left hn] using hsingle
    · have hz (n : ℕ) : dormant ∉ D n := fun he => hm (mem_iUnion.mpr ⟨n,he⟩)
      simp only [ite_eq_right hm, ite_eq_right (hz _)]
      exact hasSum_zero
  simp only [events, event_apply]
  exact (S.add D hd hp (Q v)).add hk

/-- Replace the spectral read on the complement of the released projector
by a single setting and age. -/
def resolution : Spectral H X := by
  let E := events S Q dormant hQ hComm
  have he := events_empty S Q dormant hQ hComm
  have ha := events_add S Q dormant hQ hComm
  let laws := fun v => (scalarLaw E he ha v).choose
  exact PVM.spectral ⟨E, ha, laws, fun v => (scalarLaw E he ha v).choose_spec.1,
    fun v => (scalarLaw E he ha v).choose_spec.2⟩

theorem projection_apply (E : Set X) (v : H.E) :
    (resolution S Q dormant hQ hComm).P E v =
      S.P E (Q v) + if dormant ∈ E then v - Q v else 0 :=
  event_apply S Q dormant E v

theorem projection_released {v : H.E} (hv : Q v = v) (E : Set X) :
    (resolution S Q dormant hQ hComm).P E v = S.P E v := by
  rw [projection_apply, hv, sub_self]
  simp

theorem projection_dormant {v : H.E} (hv : Q v = 0) (E : Set X) :
    (resolution S Q dormant hQ hComm).P E v = (if dormant ∈ E then v else 0) := by
  rw [projection_apply, hv, sub_zero, map_zero, zero_add]

theorem law_released {v : H.E} (hv : Q v = v) :
    (resolution S Q dormant hQ hComm).law v = S.law v := by
  let R := resolution S Q dormant hQ hComm
  let _ := R.finite v
  let _ := S.finite v
  apply Measure.ext
  intro U hU
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, R.mass _ _ hU, S.mass _ _ hU,
    projection_released S Q dormant hQ hComm hv]

theorem reduces {E : Set X} (hE : MeasurableSet E) :
    Commute Q ((resolution S Q dormant hQ hComm).P E) := by
  change Commute Q (event S Q dormant E)
  have hs : Commute Q (S.P E * Q) := (hComm _ hE).mul_right (Commute.refl Q)
  have hd : Commute Q (1 - Q) := (Commute.one_right Q).sub_right (Commute.refl Q)
  by_cases h : dormant ∈ E
  · simpa only [event, ite_eq_left h] using hs.add_right hd
  · simpa only [event, ite_eq_right h, add_zero] using hs

theorem preserves_commutation {T : Op H}
    (hTQ : Commute T Q) {E : Set X} (hTE : Commute T (S.P E)) :
    Commute T ((resolution S Q dormant hQ hComm).P E) := by
  change Commute T (event S Q dormant E)
  have hs := hTE.mul_right hTQ
  have hd := (Commute.one_right T).sub_right hTQ
  by_cases h : dormant ∈ E
  · simpa only [event, ite_eq_left h] using hs.add_right hd
  · simpa only [event, ite_eq_right h, add_zero] using hs

theorem bounded_released {f : X → ℂ} (hf : IsBoundedBorel f) {v : H.E}
    (hv : Q v = v) :
    (resolution S Q dormant hQ hComm).bounded f v = S.bounded f v := by
  let R := resolution S Q dormant hQ hComm
  have hR : Commute Q (R.bounded f) :=
    clockProjection_boundedCommutes R hQ (fun _ hs => reduces S Q dormant hQ hComm hs) hf
  have hS := clockProjection_boundedCommutes S hQ hComm hf
  have he : R.bounded f * Q = S.bounded f * Q := by
    apply operatorDiag
    intro w
    have hw : Q (Q w) = Q w := DFunLike.congr_fun hQ.isIdempotentElem.eq w
    have hr : Q (R.bounded f (Q w)) = R.bounded f (Q w) := by
      rw [show Q (R.bounded f (Q w)) = R.bounded f (Q (Q w)) from DFunLike.congr_fun hR.eq _, hw]
    have hs : Q (S.bounded f (Q w)) = S.bounded f (Q w) := by
      rw [show Q (S.bounded f (Q w)) = S.bounded f (Q (Q w)) from DFunLike.congr_fun hS.eq _, hw]
    change ⟪w, R.bounded f (Q w)⟫_ℂ = ⟪w, S.bounded f (Q w)⟫_ℂ
    rw [← hr, ← hs, ← Q.adjoint_inner_left, ← Q.adjoint_inner_left,
      hQ.isSelfAdjoint.adjoint_eq, boundedDiag R hf, boundedDiag S hf,
      law_released S Q dormant hQ hComm hw]
  simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun he v

theorem bounded_dormant [MeasurableSingletonClass X] {f : X → ℂ}
    (hf : IsBoundedBorel f) {v : H.E} (hv : Q v = 0) :
    (resolution S Q dormant hQ hComm).bounded f v = f dormant • v := by
  let R := resolution S Q dormant hQ hComm
  have hd : ∀ᵐ t ∂(R.law v), t = dormant := by
    have hm := (measurableSet_singleton dormant).compl
    apply ae_iff.mpr
    apply (lawZero R hm v).mpr
    simp [R, projection_dormant S Q dormant hQ hComm hv]
  calc
    R.bounded f v = R.bounded (fun _ => f dormant) v := by
      apply boundedCongr R hf ⟨measurable_const, _, fun _ => le_rfl⟩
      filter_upwards [hd] with t ht
      rw [ht]
    _ = f dormant • v := by
      have he : (fun _ : X => f dormant) = f dormant • (1 : X → ℂ) := by
        funext t
        simp
      rw [he, boundedSmul R _ bbOne, boundedOne]

/-- Commutation with a linear or antilinear additive mate follows from
the same commutation for the original spectral read and released projection. -/
theorem projection_mate {M : H.E →+ H.E}
    (hM : ∀ v, Q (M v) = M (Q v))
    (hS : ∀ E, MeasurableSet E → ∀ v, S.P E (M v) = M (S.P E v))
    {E : Set X} (hE : MeasurableSet E) (v : H.E) :
    (resolution S Q dormant hQ hComm).P E (M v) =
      M ((resolution S Q dormant hQ hComm).P E v) := by
  rw [projection_apply, projection_apply, hM, hS E hE, map_add]
  by_cases hm : dormant ∈ E <;> simp [hm, map_sub]

end QG.Scalar.Microscopic.InactiveOpeningSpectrum
