import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauSeries

/-! The physical cube chart has the uniform affine norm needed by the cosine estimate. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

open private wickVertexCubeFamily_cell_subset
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation

private def wickVertexCubeLegLinear (w : Fin 3 → ℝ) (j : Fin 3) :
    (Fin 9 → ℝ) →L[ℝ] Space3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Axis => w j • ContinuousLinearMap.proj (wickVertexCubeAxis (j, a)))

private def wickVertexCubeChartLinear (w : Fin 3 → ℝ) :
    (Fin 9 → ℝ) →L[ℝ] WickVertexMomenta :=
  (wickVertexCubeLegLinear w 0).prod ((wickVertexCubeLegLinear w 1).prod (wickVertexCubeLegLinear w 2))

private theorem wickVertexCubeChart_affine (s : ℝ) (w : Fin 3 → ℝ) (i : Fin 3 → Axis → ℤ)
    (x : Fin 9 → ℝ) :
    s • wickVertexCubeChart w i x =
      s • wickVertexCubeChart w i 0 + wickVertexCubeChartLinear (fun j => s * w j) x := by
  have h (j : Fin 3) :
      s • (WithLp.toLp 2 (fun a : Axis => w j * ((i j a : ℝ) + x (wickVertexCubeAxis (j, a)))) : Space3) =
        s • (WithLp.toLp 2 (fun a : Axis => w j * ((i j a : ℝ) + 0)) : Space3) +
          wickVertexCubeLegLinear (fun j => s * w j) j x := by
    ext a
    change s * (w j * ((i j a : ℝ) + x (wickVertexCubeAxis (j, a)))) =
      s * (w j * ((i j a : ℝ) + 0)) + (s * w j) * x (wickVertexCubeAxis (j, a))
    ring
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

private theorem wickVertexCubeChartLinear_norm (w : Fin 3 → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (hw : ∀ j, |w j| ≤ W) : ‖wickVertexCubeChartLinear w‖ ≤ 3 * W := by
  refine (wickVertexCubeChartLinear w).opNorm_le_bound (show 0 ≤ 3 * W from mul_nonneg (by norm_num) hW) ?_
  intro x
  have h (j : Fin 3) : ‖wickVertexCubeLegLinear w j x‖ ≤ 3 * W * ‖x‖ := by
    have hcoord (a : Axis) : |(wickVertexCubeLegLinear w j x).ofLp a| ≤ W * ‖x‖ := by
      change |w j * x (wickVertexCubeAxis (j, a))| ≤ W * ‖x‖
      rw [abs_mul]
      exact mul_le_mul (hw j) (norm_le_pi_norm x _) (abs_nonneg _) hW
    have hsq (a : Axis) : ((wickVertexCubeLegLinear w j x).ofLp a)^2 ≤ (W * ‖x‖)^2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hcoord a)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [hsq 0, hsq 1, hsq 2, sq_nonneg (W * ‖x‖)]
  change max ‖wickVertexCubeLegLinear w 0 x‖ (max ‖wickVertexCubeLegLinear w 1 x‖
    ‖wickVertexCubeLegLinear w 2 x‖) ≤ 3 * W * ‖x‖
  exact max_le (h 0) (max_le (h 1) (h 2))

/-- A physical cube meeting the shell's outer momentum ball has scaled
width at most the fixed template subdivision width. -/
theorem wickVertexPlateauPhysical_width {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    (d : ℤ) (i : {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) {k : Space3}
    (hk : k ∈ wickVertexHalfOpenCube ((2 : ℝ)^d * (1 / (N : ℝ))) i.val)
    (hBall : ‖k‖ ≤ s⁻¹) : s * ((2 : ℝ)^d * (1 / (N : ℝ))) ≤ 1 / (N : ℝ) := by
  have hr := wickVertexCubeFamily_cell_subset hN d i hk
  obtain ⟨a, ha⟩ := hr.2
  have hn : (2 : ℝ)^d ≤ ‖k‖ := by
    apply le_trans _ (PiLp.norm_apply_le k a)
    rw [Real.norm_eq_abs]
    rcases ha with ha | ha
    · exact (le_neg.mpr ha.le).trans (neg_le_abs _)
    · exact ha.trans (le_abs_self _)
  have hscaled : s * (2 : ℝ)^d ≤ 1 := by
    calc
      _ ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left (hn.trans hBall) hs.le
      _ = 1 := mul_inv_cancel₀ hs.ne'
  rw [← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hscaled
    (show 0 ≤ 1 / (N : ℝ) by positivity)

/-- Uniform nine-index decay on physical cubes with bounded scaled widths.
The constant is independent of the integer cube positions, shell radius,
and frame multiplier. The supplied frame jet cost appears explicitly. -/
theorem wickVertexPlateauPhysicalCoeff_bound {N : ℕ} (hN : 0 < N)
    (c : Constants) (a₀ a₁ a₂ : Component) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {W : ℝ} (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ s : ℝ}, 1 ≤ ℓ → 0 < s →
      ∀ (d : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}),
      (∀ j, s * ((2 : ℝ) ^ d j * (1 / (N : ℝ))) ≤ W) →
      ∀ {P : (Fin 9 → ℝ) → ℝ} {A : ℝ} {a : ℕ}, 0 ≤ A → ContDiff ℝ ∞ P →
      (∀ k ≤ 18, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) → ‖iteratedFDeriv ℝ k P x‖ ≤ A * ℓ^a) →
      let w := wickVertexCubeWidths (fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ)))
      ∀ n, ‖relativeEntry_wickShell_normalizedCoeff w
        (wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P) n‖ ≤
          C * A * ℓ^(111+a) * (∏ j, Real.sqrt (w j)) *
            ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  let D : ℝ := 1 + 3 * W
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨C, hC, hBound⟩ := relativeEntry_wickShell_physicalGapCoeff_bound c a₀ a₁ a₂ R hρ hρ₀ hρ₁ hD
  refine ⟨C, hC, ?_⟩
  intro ℓ s hℓ hs d i hWidth P A a hA hP hJet w n
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let v (j : Fin 3) : ℝ := (2 : ℝ) ^ d j * (1 / (N : ℝ))
  have hv (j : Fin 3) : 0 < v j := by unfold v; positivity
  let L := wickVertexCubeChartLinear (fun j => s * v j)
  have hL : ‖L‖ ≤ D := (wickVertexCubeChartLinear_norm _ hW fun j => by
    rw [abs_of_pos (mul_pos hs (hv j))]
    exact hWidth j).trans (by dsimp [D]; linarith)
  have hEq : (fun x => s • wickVertexCubeChart v (fun j => (i j).val) x) =
      fun x => s • wickVertexCubeChart v (fun j => (i j).val) 0 + L x :=
    funext (wickVertexCubeChart_affine s v (fun j => (i j).val))
  unfold wickVertexPlateauPhysicalSymbol
  change ‖relativeEntry_wickShell_normalizedCoeff w
    (relativeEntry_wickShell_physicalGapSymbol c a₀ a₁ a₂ R ρ ℓ
      (fun x => s • wickVertexCubeChart v (fun j => (i j).val) x) P) n‖ ≤ _
  rw [hEq]
  exact hBound hℓ _ L hL hA hP hJet w (fun j => hv _) n

end QG.Scalar.Fields
