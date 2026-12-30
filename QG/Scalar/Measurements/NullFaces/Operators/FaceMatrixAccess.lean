import QG.Scalar.Measurements.NullFaces.Operators.FaceWeakLimit
import QG.Scalar.BlackHoles.Records.Memory.Units

/-! The return direction through a fixed finite register. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Witness QG.Scalar.Records

variable {H : Hilbert} {n : ℕ} {r a : Type} [Fintype r] {l : Filter a}

private theorem face_matrixEntry_le (T : Op (Register r)) (hT : ‖T‖ ≤ 1) (p q : r) :
    ‖⟪ket p, T (ket q)⟫_ℂ‖ ≤ 1 := by
  have hUnit (p : r) : ‖ket p‖ = 1 := (EuclideanSpace.basisFun r ℂ).norm_eq_one p
  calc
    _ ≤ ‖(ket p : (Register r).E)‖ * (1 * ‖(ket q : (Register r).E)‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT _) (norm_nonneg _))
    _ = 1 := by rw [hUnit, hUnit, mul_one, mul_one]

private theorem face_matrixEntryGap (B B' : Channel H (Register r))
    (u v : H.E) (T : Op (Register r)) (hT : ‖T‖ ≤ 1) {η : ℝ}
    (h : ∀ p q : r, ‖⟪u, (B'.pull (mu p q) - B.pull (mu p q)) v⟫_ℂ‖ ≤ η) :
    ‖⟪u, (B'.pull T - B.pull T) v⟫_ℂ‖ ≤ (Fintype.card r : ℝ)^2 * η := by
  calc
    _ = ‖∑ p, ∑ q, ⟪ket p, T (ket q)⟫_ℂ *
          ⟪u, (B'.pull (mu p q) - B.pull (mu p q)) v⟫_ℂ‖ := by
      let D := B'.pull - B.pull
      change ‖⟪u, D T v⟫_ℂ‖ = _
      conv_lhs => rw [expand_mu T]
      simp only [map_sum, map_smul, sum_apply, smul_apply, inner_sum, inner_smul_right, D, sub_apply]
    _ ≤ ∑ p, ∑ q, ‖⟪ket p, T (ket q)⟫_ℂ *
          ⟪u, (B'.pull (mu p q) - B.pull (mu p q)) v⟫_ℂ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _p : r, ∑ _q : r, η := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (face_matrixEntry_le T hT p q)).trans (h p q)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two]; ring

/-- Matrix-unit convergence of the recovered finite-register channel gives
one simulator on the entire unit ball of the common algebra. -/
theorem compressedFaceAccess_of_matrix_return (I : Iso (Dits n) H)
    (M : Algebra H) (N : a → Algebra H) (A : Channel (Register r) H)
    (B : Channel H (Register r)) (B' : a → Channel H (Register r))
    {ε δ : ℝ} (hδ : ε < δ)
    (hApprox : ∀ (i j : Fin n) (T : Op H), T ∈ M → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (B.pull (A.pull T) - T) (I (ket j))⟫_ℂ‖ ≤ ε)
    (hAccess : ∀ᶠ t in l, Accessible (N t) (B' t).pull)
    (hEntries : ∀ (i j : Fin n) (p q : r),
      Tendsto (fun t => ⟪I (ket i), (B' t).pull (mu p q) (I (ket j))⟫_ℂ) l
        (𝓝 ⟪I (ket i), B.pull (mu p q) (I (ket j))⟫_ℂ)) :
    ∀ᶠ t in l, CompressedFaceAccess I (N t) M δ := by
  let η := (δ - ε) / ((Fintype.card r : ℝ)^2 + 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hδ) (by positivity)
  have hBudget : (Fintype.card r : ℝ)^2 * η + ε ≤ δ := by
    have h := (div_mul_cancel₀ (δ - ε) (by positivity : (Fintype.card r : ℝ)^2 + 1 ≠ 0))
    change η * ((Fintype.card r : ℝ)^2 + 1) = δ - ε at h
    nlinarith
  have hSmall (i j : Fin n) (p q : r) : ∀ᶠ t in l,
      ‖⟪I (ket i), ((B' t).pull (mu p q) - B.pull (mu p q)) (I (ket j))⟫_ℂ‖ ≤ η := by
    have h := ((hEntries i j p q).sub_const ⟪I (ket i), B.pull (mu p q) (I (ket j))⟫_ℂ).norm
    rw [sub_self, norm_zero] at h
    simpa only [sub_apply, inner_sub_right] using h.eventually (ge_mem_nhds hη)
  have hAll := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun p => eventually_all.mpr (hSmall i j p)
  filter_upwards [hAccess, hAll] with t hMem hEntry
  refine ⟨postChannel (B' t) A, fun T _ => hMem (A.pull T), fun i j T hT hNorm => ?_⟩
  rw [postChannel_pull, ← sub_add_sub_cancel ((B' t).pull (A.pull T)) (B.pull (A.pull T)) T,
    add_apply, inner_add_right]
  exact (norm_add_le _ _).trans ((add_le_add
    (face_matrixEntryGap B (B' t) _ _ (A.pull T) ((pullNorm A.toOperation T).trans hNorm) (hEntry i j))
    (hApprox i j T hT hNorm)).trans hBudget)

/-- One finite-register approximation supplies the two directions once the
commutant unitaries and the finite-register return maps converge. -/
theorem compressedFaceAccess_both_of_matrix_limits (I : Iso (Dits n) H)
    (S : Set (Unitary H H)) (N : a → Algebra H) (A : Channel (Register r) H)
    (B : Channel H (Register r)) (B' : a → Channel H (Register r))
    {ε δ : ℝ} (hδ : ε < δ)
    (hRange : Accessible (commutant (unitaryOp '' S)) B.pull)
    (hApprox : ∀ (i j : Fin n) (T : Op H), T ∈ commutant (unitaryOp '' S) → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (B.pull (A.pull T) - T) (I (ket j))⟫_ℂ‖ ≤ ε)
    (hComm : ∀ U ∈ S, ∃ U' : a → Unitary H H,
      (∀ᶠ t in l, unitaryOp (U' t) ∈ commutant (N t)) ∧
        ∀ v, Tendsto (fun t => U' t v) l (𝓝 (U v)))
    (hAccess : ∀ᶠ t in l, Accessible (N t) (B' t).pull)
    (hEntries : ∀ (i j : Fin n) (p q : r),
      Tendsto (fun t => ⟪I (ket i), (B' t).pull (mu p q) (I (ket j))⟫_ℂ) l
        (𝓝 ⟪I (ket i), B.pull (mu p q) (I (ket j))⟫_ℂ)) :
    ∀ᶠ t in l, CompressedFaceAccess I (commutant (unitaryOp '' S)) (N t) δ ∧
      CompressedFaceAccess I (N t) (commutant (unitaryOp '' S)) δ := by
  have hForward := compressedFaceAccess_of_commutant_limits I (unitaryOp '' S) N
    (postChannel B A) hδ (fun T => hRange (A.pull T)) hApprox (by
      rintro _ ⟨U, hU, rfl⟩
      obtain ⟨U', hMem, hStrong⟩ := hComm U hU
      exact ⟨fun t => unitaryOp (U' t), hMem, hStrong, face_unitary_adjoint_tendsto hStrong⟩)
  exact hForward.and <|
    compressedFaceAccess_of_matrix_return I _ N A B B' hδ hApprox hAccess hEntries

end QG.Scalar.Laboratory
