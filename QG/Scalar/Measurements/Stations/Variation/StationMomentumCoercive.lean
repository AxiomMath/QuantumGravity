import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient

/-! Coercivity of the weak weighted momentum equation on the Dirichlet space. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Geometry QG.Approximation QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private radialLongitudinal_pair from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumPair
open private radialLongitudinal_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumStability
open private physical_longitudinalL2 spatialTensorL2_norm_sq
  from QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient
open private radial_integral_sq_eq_lpNorm from QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def momentumDerivative (j : Axis) : ScalarCompletion 2 →L[ℝ] RealL2 :=
  scalarDerivativeL2 [j] (by simp) (by simp)

private theorem momentumDerivative_test (j : Axis) (f : Test) :
    momentumDerivative j (includeScalar 2 f) = scalarL2 (testD j f) :=
  scalarDerivativeL2_test [j] (by simp) (by simp) f

private theorem momentumDerivative_ae (j : Axis) (u : ScalarCompletion 2) :
    ⇑(momentumDerivative j u) =ᵐ[volume] partialD (scalarDerivativeBCF [] (by simp) u) j := by
  rw [scalarDerivativeBCF_partialD]
  exact (scalarDerivativeBCF_ae_L2 [j] (by simp) (by simp) u).symm

private def momentumGradient (u : Axis → ScalarCompletion 2) : TensorL2 :=
  WithLp.toLp 2 fun ij : Axis × Axis => momentumDerivative ij.1 (u ij.2)

private theorem momentumGradient_mem (u : Axis → ScalarCompletion 2) :
    momentumGradient u ∈ gradientSpace := by
  let inclusion (F : Axis → CompactTest) (i : Axis) := includeScalar 2 (F i).val
  have hd : DenseRange inclusion := DenseRange.piMap fun _ : Axis =>
    (dense_scalar 2).comp dense_compactTest (includeScalar 2).continuous
  have hc : Continuous momentumGradient :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij =>
      (momentumDerivative ij.1).continuous.comp (continuous_apply ij.2))
  refine hd.induction_on u ((Submodule.isClosed_topologicalClosure _).preimage hc) ?_
  intro F
  apply Submodule.le_topologicalClosure
  refine ⟨fun j => (F j).val, ?_⟩
  apply PiLp.ext
  rintro ⟨i,j⟩
  change vectorGradient (fun j => (F j).val) (i,j) =
    momentumDerivative i (includeScalar 2 (F j).val)
  rw [vectorGradient_apply]
  exact (momentumDerivative_test i (F j).val).symm

private theorem momentum_norm {L : RealL2} {f : Function3} (h : ⇑L =ᵐ[volume] f) :
    ‖L‖ = lpNorm f 2 volume := by
  let hf : MemLp f 2 volume := (Lp.memLp L).ae_eq h
  have he : L = hf.toLp f := Lp.ext (h.trans hf.coeFn_toLp.symm)
  rw [he, Lp.norm_toLp]
  rfl

private theorem momentum_inner {L W : RealL2} {f g : Function3}
    (hL : ⇑L =ᵐ[volume] f) (hW : ⇑W =ᵐ[volume] g) :
    ⟪L, W⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hL,hW] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

private theorem momentum_row_pair {F K : Axis → Function3}
    (hF : ∀ j, MemLp (F j) 2 volume) (hK : ∀ j, MemLp (K j) 2 volume)
    (u : ScalarCompletion 2) (hRep : ∀ j, ⇑(momentumDerivative j u) =ᵐ[volume] F j) :
    (∑ j, ⟪momentumDerivative j u, (hK j).toLp (K j)⟫_ℝ) =
      ∫ x, ∑ j, F j x * K j x := by
  have hInt (j : Axis) : Integrable (fun x => F j x * K j x) :=
    (hF j).integrable_mul (hK j)
  rw [integral_finsetSum _ (fun j _ => hInt j)]
  exact Finset.sum_congr rfl fun j _ => momentum_inner (hRep j) (hK j).coeFn_toLp

private theorem momentum_row_bound {M : ℝ} {K : Axis → Function3}
    (hK : ∀ j, MemLp (K j) 2 volume)
    (hTest : ∀ f : Test, HasCompactSupport ⇑f →
      |∫ x, ∑ j, partialD f j x * K j x| ≤ M * ∑ j, lpNorm (partialD f j) 2 volume)
    (u : ScalarCompletion 2) :
    |∑ j, ⟪momentumDerivative j u, (hK j).toLp (K j)⟫_ℝ| ≤
      M * ∑ j, ‖momentumDerivative j u‖ := by
  have hd := (dense_scalar 2).comp dense_compactTest (includeScalar 2).continuous
  refine hd.induction_on u (isClosed_le ?_ ?_) ?_
  · exact (continuous_finsetSum _ fun j _ =>
      (momentumDerivative j).continuous.inner continuous_const).abs
  · exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (momentumDerivative j).continuous.norm)
  · intro f
    change |∑ j, ⟪momentumDerivative j (includeScalar 2 f.val), (hK j).toLp (K j)⟫_ℝ| ≤
      M * ∑ j, ‖momentumDerivative j (includeScalar 2 f.val)‖
    have hg (j : Axis) : MemLp (partialD f.val j) 2 volume := (testD j f.val).memLp 2 volume
    have he (j : Axis) :
        ⇑(momentumDerivative j (includeScalar 2 f.val)) =ᵐ[volume] partialD f.val j := by
      rw [momentumDerivative_test]
      exact (testD j f.val).coeFn_toLp 2 volume
    rw [momentum_row_pair hg hK _ he]
    have hNorm (j : Axis) : ‖momentumDerivative j (includeScalar 2 f.val)‖ =
        lpNorm (partialD f.val j) 2 volume := momentum_norm (he j)
    simp_rw [hNorm]
    exact hTest f.val f.property

/-- The longitudinal tensor is controlled by the compact-test bound for the
weighted momentum equation. The Dirichlet realization supplies the L²
gradient without a smoothness premise on the physical potential. -/
theorem stationMomentum_coercive {δ B M : ℝ} (hδ : 0 < δ)
    (_hB : 0 < B) (hM : 0 ≤ M)
    (k : Function3) (hk : Continuous k) (hk' : ∀ x, δ ≤ k x ∧ k x ≤ B)
    (p : Auxiliary 2) :
    let Y := (realizeAux p).1.2
    let A := radialLongitudinal Y
    (∀ i : Axis, ∀ f : Test, HasCompactSupport ⇑f →
      |∫ x : Space3, ∑ j : Axis, partialD f j x * (k x * A x i j)| ≤
        M * ∑ j, lpNorm (partialD f j) 2 volume) →
    ∀ i j, MemLp (fun x => A x i j) 2 volume ∧
      lpNorm (fun x => A x i j) 2 volume ≤ 18 * M / δ := by
  intro Y A hTest
  let u (i : Axis) := slot (false, some i) p
  let G := momentumGradient u
  have hG (i j : Axis) : ⇑(G (j,i)) =ᵐ[volume] partialD (Y i) j :=
    momentumDerivative_ae j (u i)
  have hD (i j : Axis) : MemLp (partialD (Y i) j) 2 volume := (Lp.memLp (G (j,i))).ae_eq (hG i j)
  have hA (i j : Axis) : MemLp (fun x => A x i j) 2 volume := radialLongitudinal_memLp hD i j
  let L := spatialTensorL2 A hA
  have hGL : longitudinalL2 G = L := by
    rw [show G = spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x)
        (fun i j => hD j i) from ?_, physical_longitudinalL2 Y hD]
    apply PiLp.ext
    rintro ⟨i,j⟩
    exact Lp.ext ((hG j i).trans (hD j i).coeFn_toLp.symm)
  have hGrad : ‖G‖ ≤ ‖L‖ := (gradient_bound (momentumGradient_mem u)).trans_eq (congrArg norm hGL)
  have hkLp : MemLp k ∞ volume := memLp_top_of_bound hk.aestronglyMeasurable B
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (hδ.trans_le (hk' x).1)]; exact (hk' x).2)
  let K (i j : Axis) (x : Space3) := k x * A x i j
  have hK (i j : Axis) : MemLp (K i j) 2 volume := hkLp.mul (hA i j)
  let D (i j : Axis) (x : Space3) := partialD (Y i) j x * K i j x
  have hDInt (i j : Axis) : Integrable (D i j) := (hD i j).integrable_mul (hK i j)
  have hRows (i : Axis) : Integrable (fun x => ∑ j, D i j x) :=
    integrable_finsetSum _ fun j _ => hDInt i j
  have hRow (i : Axis) : |∫ x, ∑ j, D i j x| ≤ M * ∑ j, ‖G (j,i)‖ := by
    have h := momentum_row_bound (hK i) (hTest i) (u i)
    rw [momentum_row_pair (hD i) (hK i) (u i) (hG i)] at h
    exact h
  have hUpper : (∫ x, ∑ i, ∑ j, D i j x) ≤ 9 * M * ‖L‖ := by
    rw [integral_finsetSum _ (fun i _ => hRows i)]
    calc
      _ ≤ ∑ i, M * ∑ j, ‖G (j,i)‖ := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (hRow i)
      _ ≤ ∑ i : Axis, M * ∑ _j : Axis, ‖L‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => (PiLp.norm_apply_le G (j,i)).trans hGrad) hM
      _ = _ := by simp [Axis]; ring
  let E (x : Space3) := ∑ i : Axis, ∑ j : Axis, (A x i j)^2
  have hLowerPoint (x : Space3) : δ / 2 * E x ≤ ∑ i, ∑ j, D i j x := by
    have hSym := (radialLongitudinal_symm Y x).smul (k x)
    have hTrace : ((k x) • A x).trace = 0 := by
      rw [Matrix.trace_smul, radialLongitudinal_trace, smul_zero]
    have hPair := radialLongitudinal_pair (Z := Y) hSym hTrace x
    have hDot : dot3 ((k x) • A x) (A x) = k x * E x := by
      simp only [dot3, Matrix.smul_apply, smul_eq_mul, E, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hRight : k x * E x = 2 * ∑ i, ∑ j, D i j x := by
      rw [← hDot, hPair]
      rfl
    have hNonneg : 0 ≤ E x := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCo := mul_le_mul_of_nonneg_right (hk' x).1 hNonneg
    linarith only [hCo,hRight]
  have hSquare (i j : Axis) : Integrable (fun x => (A x i j)^2) := by
    convert (hA i j).integrable_mul (hA i j) using 1
    funext x
    exact pow_two (A x i j)
  have hEI : Integrable E := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hSquare i j
  have hNormSq : (∫ x, E x) = ‖L‖ ^ 2 := by
    rw [spatialTensorL2_norm_sq hA]
    unfold E
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hSquare i j)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ (fun j _ => hSquare i j)]
      exact Finset.sum_congr rfl fun j _ => radial_integral_sq_eq_lpNorm (hA i j)
  have hLower := integral_mono (hEI.const_mul (δ / 2))
    (integrable_finsetSum _ fun i _ => hRows i) hLowerPoint
  rw [integral_const_mul, hNormSq] at hLower
  have hBound : ‖L‖ ≤ 18 * M / δ := by
    rcases eq_or_lt_of_le (norm_nonneg L) with hZero | hPos
    · rw [← hZero]
      positivity
    have hLE := hLower.trans hUpper
    have hMul : (δ / 2 * ‖L‖) * ‖L‖ ≤ (9 * M) * ‖L‖ := by
      simpa only [pow_two, mul_assoc] using hLE
    have hCancel := le_of_mul_le_mul_right hMul hPos
    apply (le_div_iff₀ hδ).mpr
    linarith only [hCancel]
  intro i j
  refine ⟨hA i j, ?_⟩
  rw [← momentum_norm (spatialTensorL2_ae hA i j)]
  exact (PiLp.norm_apply_le L (i,j)).trans hBound

end QG.Scalar.Measurements.Stations
