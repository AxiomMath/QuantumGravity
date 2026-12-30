import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleAttach

/-! Pointwise translated-contact defects of the corrected slow middle. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering

set_option autoImplicit false

variable {H : Hilbert} (S : Sectors H)

private theorem slowMiddle_scalar {r s R shift : ℕ} (hR : r+s+shift+1 ≤ R)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (T : Op H)
    (D : H.E → ℝ) {K : ℝ} (u v z : H.E) (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) :
    let A := fieldRemove S R hf
    let B := fieldRemove S R hg
    let J := fieldAttach S R
    let d (w x : H.E) := ⟪A w, T (B x)⟫_ℂ
    T (B u) ∈ orderedLow S (r+shift) → T (B v) ∈ orderedLow S (s+shift) →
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

/-- The pointwise scalar contact defect, including the adjoint with the two
outer cube labels exchanged. The same removal sum and constant serve both. -/
theorem slow_middle_defect {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (a d : WickVertexCubeLabel N) (k M : ℕ)
    (q j i : Fin (wickVertexCubeDimension l)) {r s R : ℕ} (hR : r+s+4 ≤ R) :
    let T := slowMiddle (wickVertexCubeColumns C l S) k M q j i
    let A (f : WickVertexCubeLabel N) := fieldRemove S R (C.amplitude f)
    let J := fieldAttach S R
    let D (v : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) v‖
    let form (z u : H.E) := ⟪A a z, T (A d u)⟫_ℂ
    let adjForm (z u : H.E) := ⟪A d z, T.adjoint (A a u)⟫_ℂ
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v z : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      (‖form z (J v u) - form ((J v).adjoint z) u - form ((J u).adjoint z) v‖ ≤
        K * ‖A a z‖ * (‖A d u‖ * D v + ‖A d v‖ * D u)) ∧
      (‖adjForm z (J v u) - adjForm ((J v).adjoint z) u - adjForm ((J u).adjoint z) v‖ ≤
        K * ‖A d z‖ * (‖A a u‖ * D v + ‖A a v‖ * D u)) := by
  intro T A J D form adjForm
  obtain ⟨k₁, hk₁, h₁⟩ := slow_middle_attach_bound S C l k M q j i
    (R := R) (r := r) (s := s) (by omega)
  obtain ⟨k₂, _, h₂⟩ := slow_middle_attach_bound S C l k M q j i
    (R := R) (r := s) (s := r) (by omega)
  let K := max k₁ k₂
  refine ⟨K, hk₁.trans (le_max_left _ _), fun u v z hu hv => ?_⟩
  have hD (x : H.E) : 0 ≤ D x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hExtend {c : ℝ} (hc : c ≤ K) (w x : H.E) :
      c * ‖w‖ * D x ≤ K * ‖w‖ * D x := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (hD x)
  have hLowU (f : WickVertexCubeLabel N) : A f u ∈ orderedLow S r :=
    fieldRemove_low S R (C.amplitude f) hu
  have hLowV (f : WickVertexCubeLabel N) : A f v ∈ orderedLow S s :=
    fieldRemove_low S R (C.amplitude f) hv
  have hU (f : WickVertexCubeLabel N) :
      T (A f u) ∈ orderedLow S (r+3) ∧ T.adjoint (A f u) ∈ orderedLow S (r+3) :=
    slow_middle_low S C l k M q j i (hLowU f)
  have hV (f : WickVertexCubeLabel N) :
      T (A f v) ∈ orderedLow S (s+3) ∧ T.adjoint (A f v) ∈ orderedLow S (s+3) :=
    slow_middle_low S C l k M q j i (hLowV f)
  exact ⟨slowMiddle_scalar S (shift := 3) hR (C.amplitude a) (C.amplitude d)
      T D u v z hu hv (hU d).1 (hV d).1
      ((h₁ (A d u) v (hLowU d) hv).1.trans (hExtend (le_max_left _ _) _ _))
      ((h₂ (A d v) u (hLowV d) hu).1.trans (hExtend (le_max_right _ _) _ _)),
    slowMiddle_scalar S (shift := 3) hR (C.amplitude d) (C.amplitude a)
      T.adjoint D u v z hu hv (hU a).2 (hV a).2
      ((h₁ (A a u) v (hLowU a) hv).2.trans (hExtend (le_max_left _ _) _ _))
      ((h₂ (A a v) u (hLowV a) hu).2.trans (hExtend (le_max_right _ _) _ _))⟩

end QG.Scalar.Integration.RegisteredSplitting
