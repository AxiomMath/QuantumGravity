import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickFiniteJets

/-! The finite mesh Wirtinger Laplacian in the Lebesgue Gaussian normalization. -/

noncomputable section
open scoped ContDiff NNReal InnerProductSpace

namespace QG.Scalar.Geometry.NativeHeatCorrection
open ScalarModel NativeAntiWickCoherent

variable (P : DS.Modes)

private def hessian (B : MeshSpace P → ℝ) (z : MeshSpace P) :
    MeshSpace P →L[ℝ] MeshSpace P →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ B) z

/-- The contraction `∑ ∂uᵢ ∂ūᵢ` is one quarter of the real Hessian trace.
Both coordinate vectors have unit norm in the original complex mesh. -/
def delta (B : MeshSpace P → ℝ) (z : MeshSpace P) : ℝ :=
  (1 / 4 : ℝ) • ∑ i : Fin P.d,
    (hessian P B z (PiLp.single 2 i 1) (PiLp.single 2 i 1) +
      hessian P B z (PiLp.single 2 i Complex.I) (PiLp.single 2 i Complex.I))

/-- The symbol used for the finite-stage real anti-Wick operator. -/
def corrected (B : MeshSpace P → ℝ) (ε : ℝ) (z : MeshSpace P) : ℝ :=
  B z - ε ^ 2 * delta P B z

private theorem hessian_contDiff {B : MeshSpace P → ℝ} {k : ℕ}
    (hB : ContDiff ℝ (k + 2 : ℕ) B) : ContDiff ℝ k (hessian P B) :=
  (hB.fderiv_right (m := ((k + 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (le_rfl : (k + 1) + 1 ≤ k + 2))).fderiv_right
    (by exact_mod_cast (le_rfl : k + 1 ≤ k + 1))

theorem delta_contDiff {B : MeshSpace P → ℝ} {k : ℕ}
    (hB : ContDiff ℝ (k + 2 : ℕ) B) : ContDiff ℝ k (delta P B) := by
  have hTerm (v : MeshSpace P) : ContDiff ℝ k (fun z => hessian P B z v v) :=
    ((hessian_contDiff P hB).clm_apply contDiff_const).clm_apply contDiff_const
  exact (ContDiff.sum fun i _ => (hTerm (PiLp.single 2 i 1)).add
    (hTerm (PiLp.single 2 i Complex.I))).const_smul _

theorem delta_compactSupport {B : MeshSpace P → ℝ} (hB : HasCompactSupport B) :
    HasCompactSupport (delta P B) := by
  have hH : HasCompactSupport (hessian P B) :=
    (hB.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  apply hH.mono'
  intro z hz
  contrapose! hz
  have hz' := image_eq_zero_of_notMem_tsupport hz
  rw [Function.notMem_support]
  simp [delta, hz']

/-- The Gaussian correction costs at most half the complex dimension
times the next two Fréchet derivatives. -/
theorem norm_iteratedFDeriv_delta_le {B : MeshSpace P → ℝ} {k : ℕ}
    (hB : ContDiff ℝ (k + 2 : ℕ) B) (z : MeshSpace P) :
    ‖iteratedFDeriv ℝ k (delta P B) z‖ ≤
      (P.d : ℝ) / 2 * ‖iteratedFDeriv ℝ (k + 2) B z‖ := by
  have hH := hessian_contDiff P hB
  have hTerm (v : MeshSpace P) : ContDiff ℝ k (fun x => hessian P B x v v) :=
    (hH.clm_apply contDiff_const).clm_apply contDiff_const
  have hBound (v : MeshSpace P) (hv : ‖v‖ = 1) :
      ‖iteratedFDeriv ℝ k (fun x => hessian P B x v v) z‖ ≤
        ‖iteratedFDeriv ℝ (k + 2) B z‖ := by
    refine (norm_iteratedFDeriv_clm_apply_const
      (hH.clm_apply (contDiff_const (c := v))).contDiffAt le_rfl).trans ?_
    rw [hv, one_mul]
    refine (norm_iteratedFDeriv_clm_apply_const (c := v) hH.contDiffAt le_rfl).trans_eq ?_
    rw [hv, one_mul]
    unfold hessian
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  let term (i : Fin P.d) (z : MeshSpace P) :=
    hessian P B z (PiLp.single 2 i 1) (PiLp.single 2 i 1) +
      hessian P B z (PiLp.single 2 i Complex.I) (PiLp.single 2 i Complex.I)
  have hTermSum (i : Fin P.d) : ContDiff ℝ k (term i) :=
    (hTerm (PiLp.single 2 i 1)).add (hTerm (PiLp.single 2 i Complex.I))
  change ‖iteratedFDeriv ℝ k ((1 / 4 : ℝ) • fun z => ∑ i, term i z) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (ContDiff.sum fun i _ => hTermSum i).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun i _ => (hTermSum i).contDiffAt), norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ : Fin P.d => ‖iteratedFDeriv ℝ (k + 2) B z‖ +
      ‖iteratedFDeriv ℝ (k + 2) B z‖) fun i _ => ?_) (by norm_num)).trans_eq ?_
  · unfold term
    rw [fun_iteratedFDeriv_add_apply (hTerm _).contDiffAt (hTerm _).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add
      (hBound (PiLp.single 2 i 1) (by simp [PiLp.norm_single]))
      (hBound (PiLp.single 2 i Complex.I) (by simp [PiLp.norm_single])))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem corrected_compactSupport {B : MeshSpace P → ℝ} (hB : HasCompactSupport B) (ε : ℝ) :
    HasCompactSupport (corrected P B ε) :=
  hB.sub ((delta_compactSupport P hB).smul_left (f := fun _ => ε ^ 2))

theorem corrected_contDiff {B : MeshSpace P → ℝ} {k : ℕ}
    (hB : ContDiff ℝ (k + 2 : ℕ) B) (ε : ℝ) : ContDiff ℝ k (corrected P B ε) :=
  (hB.of_le (by exact_mod_cast (Nat.le_add_right k 2))).sub
    ((delta_contDiff P hB).const_smul (ε ^ 2))

/-- The exact finite-stage coherent comparison after constructing the prescribed
correction from the same symbol. -/
theorem coherent_bias {H : Hilbert} (F : Fock H 1) {T : Op H}
    {B : MeshSpace P → ℝ} {k : ℕ} {M : ℕ → ℝ≥0} {ε : ℝ} (hε : ε ≠ 0)
    (hT : DS.antiWick F P (fun w => corrected P B ε (ε • label P w)) T)
    (hB : ContDiff ℝ (k + 2 : ℕ) B)
    (hM : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i B z‖ ≤ M i) :
    let Q := fun z : MeshSpace P =>
      let u := F.D (P.vector (ε⁻¹ • z)) F.o
      (⟪u, T u⟫_ℂ).re
    ContDiff ℝ k Q ∧ ∀ z, ‖iteratedFDeriv ℝ k (fun w => Q w - B w) z‖ ≤
      ε ^ 2 * ((M (k + 2) : ℝ) * P.d + (P.d : ℝ) / 2 * M (k + 2)) := by
  have hC (i : ℕ) (hi : i ≤ k) (z : MeshSpace P) :
      ‖iteratedFDeriv ℝ i (delta P B) z‖ ≤ (P.d : ℝ) / 2 * M (i + 2) := by
    have hi' := Nat.add_le_add_right hi 2
    refine (norm_iteratedFDeriv_delta_le P (hB.of_le (by exact_mod_cast hi')) z).trans ?_
    exact mul_le_mul_of_nonneg_left (hM _ hi' _) (by positivity)
  have h := fun z => NativeAntiWickJets.middle_iteratedFDeriv_bias_le_finite F P k
    B (delta P B) hε hT hB (delta_contDiff P hB) hM hC z
  exact ⟨(h 0).1, fun z => (h z).2⟩

end QG.Scalar.Geometry.NativeHeatCorrection
