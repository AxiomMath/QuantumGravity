import QG.Recognition.Amplification
import QG.Recognition.Readings
import QG.Recognition.Truncation

/-! Diagonal blocks and joint cost. Absolute convergence justifies both summation orders. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {R : Type}

theorem diagonalSeries (σ : Density (Idle H R)) (T : Op H) :
    Summable (Function.uncurry fun n j => ⟪σ.vec n j, T (σ.vec n j)⟫_ℂ) := by
  have hs : Summable (fun p : ℕ × R => ‖σ.vec p.1 p.2‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun n => (idleSquare (σ.vec n)).summable, ?_⟩
    simp only [(idleSquare _).tsum_eq]
    exact σ.trace_one.summable
  exact Summable.of_norm_bounded (hs.mul_left ‖T‖) fun p =>
    diagonalBound (T := T) le_rfl (σ.vec p.1 p.2)

theorem sumBlocks (σ : Density (Idle H R)) (T : Op H) :
    HasSum (fun j => block σ j j T) (σ.read (amplify R T)) := by
  have hs := diagonalSeries σ T
  have he : (∑' j, block σ j j T) = σ.read (amplify R T) := by
    unfold block
    rw [hs.tsum_comm]
    exact tsum_congr fun n => (lp.hasSum_inner (𝕜 := ℂ) (σ.vec n)
      (amplify R T (σ.vec n))).tsum_eq
  rw [← he]
  exact hs.prod_symm.prod.hasSum

theorem realBlocks (σ : Density (Idle H R)) (T : Op H)
    (hp : ∀ v, 0 ≤ (⟪v, T v⟫_ℂ).re) :
    (∑' j, ENNReal.ofReal (block σ j j T).re) =
      ENNReal.ofReal (σ.read (amplify R T)).re := by
  have hs := Complex.hasSum_re (sumBlocks σ T)
  have he (j : R) : 0 ≤ (block σ j j T).re :=
    (Complex.hasSum_re ((diagonalSeries σ T).prod_symm.prod_factor j).hasSum).nonneg
      fun n => hp (σ.vec n j)
  rw [← ENNReal.ofReal_tsum_of_nonneg he hs.summable, hs.tsum_eq]

theorem costDiag (B : Spectrum H) {b : ℝ} (hb : 0 ≤ b) (v : H.E) :
    (⟪v, B.bounded (cost b) v⟫_ℂ).re = ∫ e, clip b e ∂B.law v := by
  rw [boundedDiag B (costBB hb)]
  simp only [cost, integral_complex_ofReal, Complex.ofReal_re]

theorem costPositive (B : Spectrum H) {b : ℝ} (hb : 0 ≤ b) (v : H.E) :
    0 ≤ (⟪v, B.bounded (cost b) v⟫_ℂ).re := by
  rw [costDiag B hb]
  exact integral_nonneg (clipNonneg b)

theorem meanRead (σ : Density (Idle H R)) (B : Spectrum H) :
    jointMean σ B = ⨆ b : {r : ℝ // 0 < r},
      ENNReal.ofReal (σ.read (amplify R (B.bounded (cost b.val)))).re :=
  iSup_congr fun b => realBlocks _ _ (costPositive B b.property.le)

def jointCarry (R : Type) (J : Unitary K H) (B : Spectrum K) (f : ℝ → ℂ) :
    Idle H R →L[ℂ] Idle H R := amplify R (carry J (B.bounded f))

theorem jointBound (R : Type) (J : Unitary K H) (B : Spectrum K) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) {M : ℝ} (hm : 0 ≤ M) (h : ∀ e, ‖f e‖ ≤ M) :
    ‖jointCarry R J B f‖ ≤ M :=
  (amplifyBound _ _).trans ((carryBound _ _).trans (boundedNorm B hf hm h))

theorem meanIncluded {J : Unitary K H} {ρ : Density (Idle K R)} {σ : Density (Idle H R)}
    (h : Included J.toLinearIsometry ρ σ) (B : Spectrum K) :
    jointMean ρ B = ⨆ b : {r : ℝ // 0 < r},
      ENNReal.ofReal (σ.read (jointCarry R J B (cost b.val))).re := by
  apply iSup_congr
  intro b
  change (∑' j, ENNReal.ofReal (block ρ j j (B.bounded (cost b.val))).re) = _
  simp only [includedBlock h]
  exact realBlocks _ _ fun v => by
    rw [carryInner]
    exact costPositive B b.property.le _

end QG.Recognition
