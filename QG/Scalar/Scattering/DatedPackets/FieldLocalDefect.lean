import QG.Scalar.Scattering.DatedPackets.FieldAttach
import QG.Scalar.Scattering.DatedPackets.FieldLocalInput
import QG.Scalar.Scattering.DatedPackets.FieldModeDerivation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation

/-! Pointwise scalar product defects for the cube middle and its adjoint. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

variable {H : Hilbert} (S : Sectors H)

/-- The adjoint of spectator attachment is covariant under simultaneous
spatial translation of the spectator and input. -/
theorem fieldLocalInput_attach_adjoint {ħ : ℝ} (hħ : ħ ≠ 0) (b : Space3)
    (R : ℕ) (v z : H.E) :
    (fieldAttach S R (fieldLocalInput S ħ b v)).adjoint (fieldLocalInput S ħ b z) =
      fieldLocalInput S ħ b ((fieldAttach S R v).adjoint z) := by
  let U := fieldLocalInput S ħ b
  apply ext_inner_left ℂ
  intro w
  obtain ⟨a, rfl⟩ := U.surjective w
  change ⟪U a, (fieldAttach S R (U v)).adjoint (U z)⟫_ℂ =
    ⟪U a, U ((fieldAttach S R v).adjoint z)⟫_ℂ
  calc
    _ = ⟪fieldAttach S R (U v) (U a), U z⟫_ℂ :=
      (fieldAttach S R (U v)).adjoint_inner_right _ _
    _ = ⟪U (fieldAttach S R v a), U z⟫_ℂ := by
      dsimp only [U]
      rw [fieldAttach_apply, fieldAttach_apply, fieldLocalInput_join S hħ]
    _ = ⟪fieldAttach S R v a, z⟫_ℂ := U.inner_map_map _ _
    _ = ⟪a, (fieldAttach S R v).adjoint z⟫_ℂ := ((fieldAttach S R v).adjoint_inner_right _ _).symm
    _ = _ := (U.inner_map_map _ _).symm

private theorem fieldLocalDefect_middle_low {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) {r : ℕ} {w : H.E} (hw : w ∈ orderedLow S r) :
    let M := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    M w ∈ orderedLow S (r+1) ∧ M.adjoint w ∈ orderedLow S (r+1) := by
  intro M
  let e := wickVertexCubeModes C l
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (e i) := C.amplitude _
  have ho := wickVertexCubeModes_pair C l
  let j := wickVertexCubeSlot l 1
  have hSum (B : Op H)
      (h : ∀ m ≤ r, B (orderedCount S m w) ∈ orderedLow S (r+1)) :
      B w ∈ orderedLow S (r+1) := by
    rw [← orderedLow_sum S hw, map_sum]
    exact Submodule.sum_mem _ fun m hm => h m (Finset.mem_range_succ_iff.mp hm)
  have hCount (m : ℕ) : orderedCount S m (orderedCount S m w) = orderedCount S m w := by
    rw [orderedCount_count, ite_eq_left rfl]
  refine ⟨hSum M (fun m hm => ?_), hSum M.adjoint (fun m hm => ?_)⟩
  · exact orderedLow_of_count S (Nat.succ_le_succ hm)
      (fieldMiddleCount_create S e he ho cap j F hF (hCount m))
  · cases m with
    | zero =>
      have hz : M.adjoint (orderedCount S 0 w) = 0 :=
        fieldMiddleCount_adjoint_vacuum S e he ho cap j F hF (hCount 0)
      rw [hz]
      exact Submodule.zero_mem _
    | succ m =>
      exact orderedLow_of_count S (by omega : m ≤ r+1)
        (fieldMiddleCount_adjoint S e he ho cap j F hF (hCount (m+1)))

private theorem fieldLocalDefect_attach_bound {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) {r s R : ℕ} (hR : r+s+1 ≤ R) :
    let M := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    let D (v : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) v‖
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      (‖M (fieldAttach S R v u) - fieldAttach S R v (M u)‖ ≤ K * ‖u‖ * D v) ∧
      (‖M.adjoint (fieldAttach S R v u) - fieldAttach S R v (M.adjoint u)‖ ≤ K * ‖u‖ * D v) := by
  intro M D
  let e := wickVertexCubeModes C l
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (e i) := C.amplitude _
  have ho := wickVertexCubeModes_pair C l
  obtain ⟨K, hK, hDefect⟩ := fieldModeDerivation_middle_bound S e he ho
    (R := R) (r := r) (s := s) (by omega) cap (wickVertexCubeSlot l 1) F hF
  refine ⟨K, hK, fun u v hu hv => ?_⟩
  have hAttach {n : ℕ} (hn : n ≤ R) {w : H.E} (hw : w ∈ orderedLow S n) :
      fieldAttach S R v w = fieldJoin S n s (orderedPure w v) := by
    rw [fieldAttach_eq S hv hw (by omega : s ≤ R) hn, fieldJoin_comm S hv hw]
  have hLow := fieldLocalDefect_middle_low S C l cap F hF hu
  rw [hAttach (by omega) hu, hAttach (by omega) hLow.1, hAttach (by omega) hLow.2]
  exact hDefect u v hu hv

private theorem fieldLocalDefect_scalar {r s R : ℕ} (hR : r+s+2 ≤ R)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (T : Op H)
    (D : H.E → ℝ) {K : ℝ} (u v z : H.E) (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) :
    let A := fieldRemove S R hf
    let B := fieldRemove S R hg
    let J := fieldAttach S R
    let d (w x : H.E) := ⟪A w, T (B x)⟫_ℂ
    T (B u) ∈ orderedLow S (r+1) → T (B v) ∈ orderedLow S (s+1) →
    ‖T (J v (B u)) - J v (T (B u))‖ ≤ K * ‖B u‖ * D v →
    ‖T (J u (B v)) - J u (T (B v))‖ ≤ K * ‖B v‖ * D u →
    ‖d z (J v u) - d ((J v).adjoint z) u - d ((J u).adjoint z) v‖ ≤
      K * ‖A z‖ * (‖B u‖ * D v + ‖B v‖ * D u) := by
  intro A B J d hTu hTv hBu hBv
  have hTransfer {n m : ℕ} {w x : H.E} (hw : w ∈ orderedLow S n)
      (hx : x ∈ orderedLow S m) (h : n+m < R) :
      ⟪A ((J w).adjoint z), x⟫_ℂ = ⟪A z, J w x⟫_ℂ := by
    calc
      _ = ⟪(J w).adjoint z, A.adjoint x⟫_ℂ := (A.adjoint_inner_right _ _).symm
      _ = ⟪z, J w (A.adjoint x)⟫_ℂ := (J w).adjoint_inner_left _ _
      _ = ⟪z, A.adjoint (J w x)⟫_ℂ := by
        rw [show A.adjoint (J w x) = J w (A.adjoint x) from fieldCreate_attach S hf hw hx h]
      _ = _ := A.adjoint_inner_right _ _
  have hB : B (J v u) = J u (B v) + J v (B u) := by
    calc
      _ = J (B v) u + J v (B u) := fieldRemove_attach S hg hv hu (by omega)
      _ = _ := congrArg (fun w => w + J v (B u))
        (fieldAttach_comm S
          (orderedLow_mono S (by omega : s ≤ R) (fieldRemove_low S R hg hv))
          (orderedLow_mono S (by omega : r ≤ R) hu))
  change ‖⟪A z, T (B (J v u))⟫_ℂ - ⟪A ((J v).adjoint z), T (B u)⟫_ℂ -
    ⟪A ((J u).adjoint z), T (B v)⟫_ℂ‖ ≤ _
  rw [hTransfer hv hTu (by omega), hTransfer hu hTv (by omega), hB, map_add]
  have hSum : ⟪A z, T (J u (B v)) + T (J v (B u))⟫_ℂ - ⟪A z, J v (T (B u))⟫_ℂ -
      ⟪A z, J u (T (B v))⟫_ℂ =
      ⟪A z, T (J v (B u)) - J v (T (B u))⟫_ℂ +
      ⟪A z, T (J u (B v)) - J u (T (B v))⟫_ℂ := by
    simp only [inner_add_right, inner_sub_right]
    abel
  rw [hSum]
  calc
    _ ≤ ‖⟪A z, T (J v (B u)) - J v (T (B u))⟫_ℂ‖ +
        ‖⟪A z, T (J u (B v)) - J u (T (B v))⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖A z‖ * (K * ‖B u‖ * D v) + ‖A z‖ * (K * ‖B v‖ * D u) := by
      exact add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBu (norm_nonneg _)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBv (norm_nonneg _)))
    _ = _ := by ring

/-- The scalar contact defect of a finite Bose product is bounded by the
two outer removals and the middle-mode removals of the attached factor.
The same constant bounds the adjoint contact with interchanged outer labels. -/
theorem fieldLocalDefect_bound {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) {r s R : ℕ} (hR : r+s+2 ≤ R) :
    let M := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    let A (f : WickVertexCubeLabel N) := fieldRemove S R (C.amplitude f)
    let J := fieldAttach S R
    let D (v : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) v‖
    let d (z u : H.E) := ⟪A (l 0) z, M (A (l 2) u)⟫_ℂ
    let dAdj (z u : H.E) := ⟪A (l 2) z, M.adjoint (A (l 0) u)⟫_ℂ
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v z : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      (‖d z (J v u) - d ((J v).adjoint z) u - d ((J u).adjoint z) v‖ ≤
        K * ‖A (l 0) z‖ * (‖A (l 2) u‖ * D v + ‖A (l 2) v‖ * D u)) ∧
      (‖dAdj z (J v u) - dAdj ((J v).adjoint z) u - dAdj ((J u).adjoint z) v‖ ≤
        K * ‖A (l 2) z‖ * (‖A (l 0) u‖ * D v + ‖A (l 0) v‖ * D u)) := by
  intro M A J D d dAdj
  obtain ⟨k₁, hk₁, h₁⟩ := fieldLocalDefect_attach_bound S C l cap F hF
    (R := R) (r := r) (s := s) (by omega)
  obtain ⟨k₂, _, h₂⟩ := fieldLocalDefect_attach_bound S C l cap F hF
    (R := R) (r := s) (s := r) (by omega)
  let K := max k₁ k₂
  refine ⟨K, hk₁.trans (le_max_left _ _), fun u v z hu hv => ?_⟩
  have hD (x : H.E) : 0 ≤ D x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hExtend {k : ℝ} (hk : k ≤ K) (w x : H.E) :
      k * ‖w‖ * D x ≤ K * ‖w‖ * D x := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (hD x)
  have hLowU (f : WickVertexCubeLabel N) : A f u ∈ orderedLow S r :=
    fieldRemove_low S R (C.amplitude f) hu
  have hLowV (f : WickVertexCubeLabel N) : A f v ∈ orderedLow S s :=
    fieldRemove_low S R (C.amplitude f) hv
  have hU (f : WickVertexCubeLabel N) :
      M (A f u) ∈ orderedLow S (r+1) ∧ M.adjoint (A f u) ∈ orderedLow S (r+1) :=
    fieldLocalDefect_middle_low S C l cap F hF (hLowU f)
  have hV (f : WickVertexCubeLabel N) :
      M (A f v) ∈ orderedLow S (s+1) ∧ M.adjoint (A f v) ∈ orderedLow S (s+1) :=
    fieldLocalDefect_middle_low S C l cap F hF (hLowV f)
  exact ⟨fieldLocalDefect_scalar S hR (C.amplitude (l 0)) (C.amplitude (l 2))
      M D u v z hu hv (hU (l 2)).1 (hV (l 2)).1
      ((h₁ (A (l 2) u) v (hLowU (l 2)) hv).1.trans (hExtend (le_max_left _ _) _ _))
      ((h₂ (A (l 2) v) u (hLowV (l 2)) hu).1.trans (hExtend (le_max_right _ _) _ _)),
    fieldLocalDefect_scalar S hR (C.amplitude (l 2)) (C.amplitude (l 0))
      M.adjoint D u v z hu hv (hU (l 0)).2 (hV (l 0)).2
      ((h₁ (A (l 0) u) v (hLowU (l 0)) hv).2.trans (hExtend (le_max_left _ _) _ _))
      ((h₂ (A (l 0) v) u (hLowV (l 0)) hu).2.trans (hExtend (le_max_right _ _) _ _))⟩

end QG.Scalar.Scattering
