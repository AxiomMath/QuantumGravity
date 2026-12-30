import QG.Scalar.Measurements.Area.IntervalRelative
import QG.Scalar.Measurements.Area.PairedDensity
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet

/-! Every exhaustion has the same relative cost, including infinite limits. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel Recognition QG.Scalar.Laboratory QG.Scalar.Laboratory.RelativeVariational
open private faceWriter_norm_sq from QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter
open private mem_generated_of_mem from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private generatedStarAlgebra generatedStarAlgebra_coe from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet

variable {H : Hilbert} {M : Algebra H}

private theorem read_column (ρ : State H) (A : Op H) :
    ρ.read A = ⟪faceDensityVector ρ, amplify ℕ A (faceDensityVector ρ)⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) (faceDensityVector ρ) (amplify ℕ A (faceDensityVector ρ))).tsum_eq

private def columnTest (u v : Idle H ℕ) (x : ℝ) (w : DensityPair H) : ℝ :=
  (1-x) * (2 * (⟪w.snd, u⟫_ℂ - ⟪v, w.fst⟫_ℂ).re -
    x * ‖w.snd‖^2 - (1-x) * ‖w.fst‖^2)

private theorem columnTest_eq (ρ σ : State H) (x : ℝ) (A : Op H) :
    columnTest (faceDensityVector ρ) (faceDensityVector σ) x
      (pairedColumns (faceDensityVector σ) (faceDensityVector ρ) A) =
      operatorTest ρ σ A x := by
  let u := faceDensityVector ρ
  let v := faceDensityVector σ
  change (1-x) * (2 * (⟪amplify ℕ A.adjoint u, u⟫_ℂ - ⟪v, amplify ℕ A v⟫_ℂ).re -
    x * ‖amplify ℕ A.adjoint u‖^2 - (1-x) * ‖amplify ℕ A v‖^2) = _
  unfold u v operatorTest
  rw [amplify_inner_adjoint, faceWriter_norm_sq, faceWriter_norm_sq,
    ContinuousLinearMap.adjoint_adjoint, read_column ρ A, read_column σ A]

/-- The pointwise supremum is unchanged on passing to the generated algebra. -/
theorem relativeEnvelope_generated (S : StarSubalgebra ℂ (Op H)) (ρ σ : State H) (x : ℝ) :
    relativeEnvelope (generated (S : Algebra H)) ρ σ x = relativeEnvelope S ρ σ x := by
  refine le_antisymm (iSup_le fun T => ?_)
    (relativeEnvelope_mono ρ σ (fun _ hA => mem_generated_of_mem hA) x)
  let u := faceDensityVector ρ
  let v := faceDensityVector σ
  let f (w : DensityPair H) := ENNReal.ofReal (columnTest u v x w)
  have hf : Continuous f := by
    have hfst : Continuous (fun w : DensityPair H => w.fst) := (WithLp.fstL 2 ℂ _ _).continuous
    have hsnd : Continuous (fun w : DensityPair H => w.snd) := (WithLp.sndL 2 ℂ _ _).continuous
    unfold f columnTest
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have hsub : pairedColumns v u '' (S : Set (Op H)) ⊆ f ⁻¹' Iic (relativeEnvelope S ρ σ x) := by
    rintro _ ⟨A, hA, rfl⟩
    change ENNReal.ofReal (columnTest u v x (pairedColumns v u A)) ≤ _
    rw [columnTest_eq]
    exact le_iSup (fun Z : S => ENNReal.ofReal (operatorTest ρ σ Z.val x)) ⟨A,hA⟩
  rw [← columnTest_eq]
  exact closure_minimal hsub (isClosed_Iic.preimage hf)
    (pairedColumns_closure S v u T T.property)

private theorem ranges_star (F : Corners H M) :
    ∃ S : StarSubalgebra ℂ (Op H), (S : Algebra H) = ⋃ n, range (F.view n).left.pull := by
  let S (n : ℕ) := generatedStarAlgebra (range (F.view n).left.pull)
  have he (n : ℕ) : (S n : Set (Op H)) = range (F.view n).left.pull :=
    (generatedStarAlgebra_coe _).trans (F.fill.2.1 n)
  have hm : Monotone S := by
    intro i j hij
    change (S i : Set (Op H)) ⊆ (S j : Set (Op H))
    rw [he, he]
    exact F.fill.1 hij
  refine ⟨⨆ i, S i, ?_⟩
  rw [StarSubalgebra.coe_iSup_of_directed hm.directed_le]
  exact congrArg iUnion (funext he)

/-- A common cost chosen on the full algebra before choosing a frame or
any of the representatives of the restricted densities. -/
theorem intervalCost_eq_iSup (F : Corners H M) (ρ σ : State H)
    (r s : ∀ n, State (F.space n)) (hr : Restriction F ρ r) (hs : Restriction F σ s) :
    intervalCost M ρ σ = ⨆ n, relative (r n) (s n) := by
  refine le_antisymm ?_ (iSup_le (frameRelative_le_of_interval_tests F ρ σ r s hr hs _
    (intervalCost_test_le ρ σ)))
  refine le_trans ?_ (intervalCost_union_le F ρ σ r s hr hs)
  obtain ⟨S, hS⟩ := ranges_star F
  have hM : generated (S : Algebra H) = M := by rw [hS]; exact F.fill.2.2
  rw [← hS, ← hM]
  exact lintegral_mono fun x => (relativeEnvelope_generated S ρ σ x).le

theorem frameRelative_tendsto (F : Corners H M) (ρ σ : State H)
    (r s : ∀ n, State (F.space n)) (hr : Restriction F ρ r) (hs : Restriction F σ s) :
    Tendsto (fun n => relative (r n) (s n)) atTop (𝓝 (intervalCost M ρ σ)) := by
  rw [intervalCost_eq_iSup F ρ σ r s hr hs]
  exact tendsto_atTop_iSup (frameRelative_monotone F ρ σ r s hr hs)

end QG.Scalar.Measurements.Area
