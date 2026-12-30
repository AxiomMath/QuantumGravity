import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleCount
import QG.Scalar.Scattering.DatedPackets.FieldLocalDefect

/-! Pointwise attachment estimates for the three closed middle ladders. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering

set_option autoImplicit false

variable {H : Hilbert} (S : Sectors H)

private theorem slowMiddle_step_low {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (cap : ℕ) (j : Fin (wickVertexCubeDimension l))
    (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    {r : ℕ} {w : H.E} (hw : w ∈ orderedLow S r) :
    let A := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap j F
    A w ∈ orderedLow S (r+1) ∧ A.adjoint w ∈ orderedLow S (r+1) := by
  intro A
  let e := wickVertexCubeModes C l
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (e i) := C.amplitude _
  have ho := wickVertexCubeModes_pair C l
  have hSum (B : Op H)
      (h : ∀ m ≤ r, B (orderedCount S m w) ∈ orderedLow S (r+1)) :
      B w ∈ orderedLow S (r+1) := by
    rw [← orderedLow_sum S hw, map_sum]
    exact Submodule.sum_mem _ fun m hm => h m (Finset.mem_range_succ_iff.mp hm)
  have hCount (m : ℕ) : orderedCount S m (orderedCount S m w) = orderedCount S m w := by
    rw [orderedCount_count, ite_eq_left rfl]
  refine ⟨hSum A (fun m hm => ?_), hSum A.adjoint (fun m hm => ?_)⟩
  · exact orderedLow_of_count S (Nat.succ_le_succ hm)
      (fieldMiddleCount_create S e he ho cap j F hF (hCount m))
  · cases m with
    | zero =>
      have hz : A.adjoint (orderedCount S 0 w) = 0 :=
        fieldMiddleCount_adjoint_vacuum S e he ho cap j F hF (hCount 0)
      rw [hz]
      exact Submodule.zero_mem _
    | succ m =>
      exact orderedLow_of_count S (by omega : m ≤ r+1)
        (fieldMiddleCount_adjoint S e he ho cap j F hF (hCount (m+1)))

/-- The three factors and their reverse adjoints send a number prefix into
the prefix enlarged by three. -/
theorem slow_middle_low {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (k M : ℕ)
    (q j i : Fin (wickVertexCubeDimension l)) {r : ℕ} {w : H.E} (hw : w ∈ orderedLow S r) :
    let A := slowMiddle (wickVertexCubeColumns C l S) k M q j i
    A w ∈ orderedLow S (r+3) ∧ A.adjoint w ∈ orderedLow S (r+3) := by
  intro A
  dsimp only [A]
  rw [slowMiddle_eq_steps]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  have hq := slowMiddle_step_low S C l (M+2) q (slowMiddleFirstProfile k M)
    (slowMiddleFirstProfile_above k M) hw
  have hj := slowMiddle_step_low S C l (M+2) j (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) hw
  have hForward := slowMiddle_step_low S C l (M+2) i (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) hq.1
  have hReverse := slowMiddle_step_low S C l (M+2) i (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) hj.2
  exact ⟨(slowMiddle_step_low S C l (M+2) j (slowMiddleUnitProfile M)
      (slowMiddleUnitProfile_above M) hForward.1).1,
    (slowMiddle_step_low S C l (M+2) q (slowMiddleFirstProfile k M)
      (slowMiddleFirstProfile_above k M) hReverse.2).2⟩

private theorem slowMiddle_step_attach {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (cap : ℕ) (j : Fin (wickVertexCubeDimension l))
    (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0) {r s R : ℕ} (hR : r+s+1 ≤ R) :
    let A := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap j F
    let D (v : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) v‖
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      (‖A (fieldAttach S R v u) - fieldAttach S R v (A u)‖ ≤ K * ‖u‖ * D v) ∧
      (‖A.adjoint (fieldAttach S R v u) - fieldAttach S R v (A.adjoint u)‖ ≤ K * ‖u‖ * D v) := by
  intro A D
  let e := wickVertexCubeModes C l
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (e i) := C.amplitude _
  obtain ⟨K, hK, hDefect⟩ := fieldModeDerivation_middle_bound S e he (wickVertexCubeModes_pair C l)
    (R := R) (r := r) (s := s) (by omega) cap j F hF
  refine ⟨K, hK, fun u v hu hv => ?_⟩
  have hAttach {n : ℕ} (hn : n ≤ R) {w : H.E} (hw : w ∈ orderedLow S n) :
      fieldAttach S R v w = fieldJoin S n s (orderedPure w v) := by
    rw [fieldAttach_eq S hv hw (by omega : s ≤ R) hn, fieldJoin_comm S hv hw]
  have hLow := slowMiddle_step_low S C l cap j F hF hu
  rw [hAttach (by omega) hu, hAttach (by omega) hLow.1, hAttach (by omega) hLow.2]
  exact hDefect u v hu hv

private theorem slowMiddle_attach_comp {A B J : Op H} {u : H.E} {cA cB D : ℝ}
    (hA : 0 ≤ cA) (hD : 0 ≤ D)
    (ha : ‖A (J (B u)) - J (A (B u))‖ ≤ cA * ‖B u‖ * D)
    (hb : ‖B (J u) - J (B u)‖ ≤ cB * ‖u‖ * D) :
    ‖(A.comp B) (J u) - J ((A.comp B) u)‖ ≤ (‖A‖ * cB + cA * ‖B‖) * ‖u‖ * D := by
  change ‖A (B (J u)) - J (A (B u))‖ ≤ _
  have hSplit :
      A (B (J u)) - J (A (B u)) =
        A (B (J u) - J (B u)) + (A (J (B u)) - J (A (B u))) := by
    rw [map_sub]
    abel
  rw [hSplit]
  calc
    _ ≤ ‖A (B (J u) - J (B u))‖ + ‖A (J (B u)) - J (A (B u))‖ := norm_add_le _ _
    _ ≤ ‖A‖ * (cB * ‖u‖ * D) + cA * (‖B‖ * ‖u‖) * D :=
      add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
        (ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B.le_opNorm _) hA) hD))
    _ = _ := by ring

set_option maxHeartbeats 350000 in
/-- Both the corrected three-creator row and its adjoint have a pointwise
attachment defect controlled by the removals in the three cube modes. -/
theorem slow_middle_attach_bound {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (k M : ℕ)
    (q j i : Fin (wickVertexCubeDimension l)) {r s R : ℕ} (hR : r+s+3 ≤ R) :
    let A := slowMiddle (wickVertexCubeColumns C l S) k M q j i
    let D (v : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) v‖
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      (‖A (fieldAttach S R v u) - fieldAttach S R v (A u)‖ ≤ K * ‖u‖ * D v) ∧
      (‖A.adjoint (fieldAttach S R v u) - fieldAttach S R v (A.adjoint u)‖ ≤ K * ‖u‖ * D v) := by
  intro A D
  let T := wickVertexCubeColumns C l S
  let Q := relativeEntry_countMiddle T (M+2) q (slowMiddleFirstProfile k M)
  let I := relativeEntry_countMiddle T (M+2) i (slowMiddleUnitProfile M)
  let J := relativeEntry_countMiddle T (M+2) j (slowMiddleUnitProfile M)
  obtain ⟨cQ, hcQ, hQ⟩ := slowMiddle_step_attach S C l (M+2) q (slowMiddleFirstProfile k M)
    (slowMiddleFirstProfile_above k M) (R := R) (r := r+2) (s := s) (by omega)
  obtain ⟨cI, hcI, hI⟩ := slowMiddle_step_attach S C l (M+2) i (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) (R := R) (r := r+2) (s := s) (by omega)
  obtain ⟨cJ, hcJ, hJ⟩ := slowMiddle_step_attach S C l (M+2) j (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) (R := R) (r := r+2) (s := s) (by omega)
  let cForward := ‖J‖ * (‖I‖ * cQ + cI * ‖Q‖) + cJ * ‖I.comp Q‖
  let cReverse := ‖Q.adjoint‖ * (‖I.adjoint‖ * cJ + cI * ‖J.adjoint‖) +
    cQ * ‖I.adjoint.comp J.adjoint‖
  let K := max cForward cReverse
  have hForward : 0 ≤ cForward :=
    add_nonneg
      (mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (norm_nonneg _) hcQ)
        (mul_nonneg hcI (norm_nonneg _)))) (mul_nonneg hcJ (norm_nonneg _))
  refine ⟨K, hForward.trans (le_max_left _ _), fun u v hu hv => ?_⟩
  have hu' := orderedLow_mono S (show r ≤ r+2 by omega) hu
  have hDu : 0 ≤ D v := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQu : Q u ∈ orderedLow S (r+1) :=
    (slowMiddle_step_low S C l (M+2) q (slowMiddleFirstProfile k M)
      (slowMiddleFirstProfile_above k M) hu).1
  have hJu : J.adjoint u ∈ orderedLow S (r+1) :=
    (slowMiddle_step_low S C l (M+2) j (slowMiddleUnitProfile M)
      (slowMiddleUnitProfile_above M) hu).2
  have hIQu : I (Q u) ∈ orderedLow S (r+2) :=
    (slowMiddle_step_low S C l (M+2) i (slowMiddleUnitProfile M)
      (slowMiddleUnitProfile_above M) hQu).1
  have hIJu : I.adjoint (J.adjoint u) ∈ orderedLow S (r+2) :=
    (slowMiddle_step_low S C l (M+2) i (slowMiddleUnitProfile M)
      (slowMiddleUnitProfile_above M) hJu).2
  let V := fieldAttach S R v
  have hIQ := slowMiddle_attach_comp (A := I) (B := Q) (J := V) (u := u) (D := D v)
    hcI hDu (hI (Q u) v (orderedLow_mono S (Nat.le_succ _) hQu) hv).1 (hQ u v hu' hv).1
  have hIJ := slowMiddle_attach_comp (A := I.adjoint) (B := J.adjoint) (J := V) (u := u)
    (D := D v) hcI hDu
    (hI (J.adjoint u) v (orderedLow_mono S (Nat.le_succ _) hJu) hv).2 (hJ u v hu' hv).2
  have hF := slowMiddle_attach_comp (A := J) (B := I.comp Q) (J := V) (u := u) (D := D v)
    hcJ hDu (hJ (I (Q u)) v hIQu hv).1 hIQ
  have hB := slowMiddle_attach_comp (A := Q.adjoint) (B := I.adjoint.comp J.adjoint) (J := V)
    (u := u) (D := D v) hcQ hDu (hQ (I.adjoint (J.adjoint u)) v hIJu hv).2 hIJ
  have hEnlarge {c : ℝ} (hc : c ≤ K) : c * ‖u‖ * D v ≤ K * ‖u‖ * D v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) hDu
  have hEq : A = J.comp (I.comp Q) := slowMiddle_eq_steps T k M q j i
  rw [hEq]
  refine ⟨hF.trans (hEnlarge (le_max_left _ _)), ?_⟩
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_assoc]
  exact hB.trans (hEnlarge (le_max_right _ _))

end QG.Scalar.Integration.RegisteredSplitting
