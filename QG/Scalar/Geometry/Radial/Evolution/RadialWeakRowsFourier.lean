import QG.Scalar.Geometry.Radial.Evolution.RadialWeakFourier
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeNormSymbol
import QG.Scalar.Fields.Peierls.WaitAngularFourierOrder

/-! Frequency weights, the gradient compatibility, and TT screen from weak L² rows. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Boson QG.Geometry QG.Scalar.Fields QG.Boson.Labels

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The Cartesian derivative relation on a finite set of ordered real L² rows. -/
def RadialWeakWords {n : ℕ} (U : (l : List Axis) → l.length ≤ n → PhysicalL2) : Prop :=
  ∀ i l (hl : (i :: l).length ≤ n) (q : Test),
    ⟪scalarL2 q, U (i :: l) hl⟫_ℝ =
      -⟪scalarL2 (testD i q), U l (Nat.le_of_succ_le hl)⟫_ℝ

private theorem radial_l2_eq_of_tests {u v : PhysicalL2}
    (h : ∀ q : Test, ⟪scalarL2 q,u⟫_ℝ = ⟪scalarL2 q,v⟫_ℝ) : u = v := by
  have hDense : DenseRange scalarL2 :=
    SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℝ) (μ := (volume : Measure Space3))
      (p := 2) (by norm_num)
  have hInner (z : PhysicalL2) : ⟪z,u⟫_ℝ = ⟪z,v⟫_ℝ :=
    hDense.induction_on z (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,hInner,sub_self]

/-- Each supplied ordered weak derivative is the same Fourier word on
the original order-zero row. -/
theorem radial_weak_word_spectrum {n : ℕ} {U : (l : List Axis) → l.length ≤ n → PhysicalL2}
    (hU : RadialWeakWords U) (l : List Axis) (hl : l.length ≤ n) :
    ⇑(angularFourierL2 (U l hl)) =ᵐ[volume] spatialWeight l (angularFourierL2 (U [] (by simp))) := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons i l ih =>
    have h := radial_angularFourier_weak_derivative i (hU i l hl)
    filter_upwards [h,ih (Nat.le_of_succ_le hl)] with k h₁ h₂
    rw [h₁]
    change ((k i : ℂ) * Complex.I) * angularFourierL2 (U l _) k =
      ((k i : ℂ) * Complex.I) * spatialWeight l (angularFourierL2 (U [] (by simp))) k
    rw [h₂]

/-- The square sum of the top ordered words supplies the ordinary
inhomogeneous Fourier L² weight of the uncommuted row. -/
theorem radial_weak_word_bracket {n : ℕ} {U : (l : List Axis) → l.length ≤ n → PhysicalL2}
    (hU : RadialWeakWords U) :
    MemLp (fun k => QG.Geometry.bracket k ^ n • angularFourierL2 (U [] (by simp)) k) 2 volume := by
  let F := angularFourierL2 (U [] (by simp))
  let R (a : Fin n → Axis) := angularFourierL2 (U (List.ofFn a) (by simp))
  have hR (a) : ⇑(R a) =ᵐ[volume] spatialWeight (List.ofFn a) F :=
    radial_weak_word_spectrum hU (List.ofFn a) (by simp)
  apply memLp_bracket_pow_smul (Lp.memLp F)
  have hMeas : AEStronglyMeasurable (fun k => ‖k‖ ^ n • F k) volume :=
    (continuous_norm.pow _).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  apply (memLp_norm_iff hMeas).mp
  apply (memLp_two_iff_integrable_sq hMeas.norm).2
  have hInt : Integrable (fun k => ∑ a : Fin n → Axis, ‖R a k‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => (Lp.memLp (R a)).integrable_norm_pow (by decide)
  apply hInt.congr
  filter_upwards [ae_all_iff.mpr hR] with k hk
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _),mul_pow,← pow_mul,Nat.mul_comm n 2]
  exact (Finset.sum_congr rfl fun a _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hk a)).trans
    (radial_word_spectral_energy n F k)

/-- Compatibility of the weak mixed Cartesian derivatives becomes the
ordinary curl-free relation on the angular gradient spectrum. -/
theorem radial_weak_gradient_curl {n : ℕ} (hn : 1 ≤ n)
    {U : Axis → (l : List Axis) → l.length ≤ n → PhysicalL2}
    (hU : ∀ i, RadialWeakWords (U i))
    (hCurl : ∀ i j (q : Test),
      ⟪scalarL2 (testD i q),U j [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD j q),U i [] (by simp)⟫_ℝ) :
    ∀ i j : Axis, ∀ᵐ k ∂volume,
      (k i : ℂ) * angularFourierL2 (U j [] (by simp)) k =
      (k j : ℂ) * angularFourierL2 (U i [] (by simp)) k := by
  intro i j
  have hi : [i].length ≤ n := hn
  have hj : [j].length ≤ n := hn
  have hEq : U j [i] hi = U i [j] hj := by
    apply radial_l2_eq_of_tests
    intro q
    rw [hU j i [] hi q,hU i j [] hj q,hCurl]
  have h₁ := radial_angularFourier_weak_derivative i (hU j i [] hi)
  have h₂ := radial_angularFourier_weak_derivative j (hU i j [] hj)
  filter_upwards [h₁,h₂] with k hi hk
  rw [hEq,hk] at hi
  unfold derivWeight at hi
  exact mul_right_cancel₀ Complex.I_ne_zero (by simpa only [mul_right_comm] using hi.symm)

/-- The physical TT condition of the zero row and its weak first
derivatives give the ordinary screen on its angular spectrum. -/
theorem radial_weak_tt_screen {n : ℕ} (hn : 1 ≤ n)
    {U : Component → (l : List Axis) → l.length ≤ n → PhysicalL2}
    (hU : ∀ i, RadialWeakWords (U i))
    (hTT : WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) [] (by simp)) ∈ spatialTT) :
    ∀ᵐ k ∂volume, Screen k (fun c => angularFourierL2 (U c [] (by simp)) k) := by
  let T : TensorL2 := WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) [] (by simp))
  change WeakTT T at hTT
  let Z (c : Component) := angularFourierL2 (U c [] (by simp))
  have hSymm (k : Space3) (i j : Axis) : Z (tt i j) k = Z (tt j i) k :=
    congrArg (fun z : PhysicalL2 => angularFourierL2 z k) (hTT.symm i j)
  have hSum : (∑ i : Axis, Z (tt i i)) = 0 := by
    have h := congrArg angularFourierL2 hTT.trace
    simpa only [Z,map_sum,map_zero] using h
  have hTrace : ∀ᵐ k ∂volume, (∑ i : Axis, Z (tt i i) k) = 0 := by
    have h := Lp.coeFn_finsetSum (μ := volume) Finset.univ (fun i : Axis => Z (tt i i))
    rw [hSum] at h
    filter_upwards [h,Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k hk hz
    rw [hz,Pi.zero_apply,Finset.sum_apply] at hk
    exact hk.symm
  have hDiv (j : Axis) : ∀ᵐ k ∂volume, (∑ i : Axis, (k i : ℂ) * Z (tt i j) k) = 0 := by
    let d (i : Axis) := U (tt i j) [i] hn
    have hZero : (∑ i : Axis, d i) = 0 := by
      apply radial_l2_eq_of_tests
      intro q
      rw [inner_sum,inner_zero_right]
      have he (i : Axis) : ⟪scalarL2 q,d i⟫_ℝ =
          -⟪T (i,j),scalarL2 (testD i q)⟫_ℝ :=
        (hU (tt i j) i [] hn q).trans (congrArg Neg.neg (real_inner_comm _ _))
      simp_rw [he]
      rw [Finset.sum_neg_distrib,hTT.div j q,neg_zero]
    let W (i : Axis) := angularFourierL2 (d i)
    have hW : (∑ i : Axis, W i) = 0 := by
      have h := congrArg angularFourierL2 hZero
      simpa only [W,map_sum,map_zero] using h
    have hSum := Lp.coeFn_finsetSum (μ := volume) Finset.univ W
    rw [hW] at hSum
    have hD (i : Axis) : ⇑(W i) =ᵐ[volume] derivWeight i (Z (tt i j)) :=
      radial_angularFourier_weak_derivative i (hU (tt i j) i [] hn)
    filter_upwards [hSum,ae_all_iff.mpr hD,Lp.coeFn_zero ℂ 2 (volume : Measure Space3)]
      with k hk hd hz
    rw [hz,Pi.zero_apply,Finset.sum_apply] at hk
    have he : (∑ i : Axis, W i k) = (∑ i : Axis, (k i : ℂ) * Z (tt i j) k) * Complex.I := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (hd i).trans (mul_right_comm _ _ _)
    rw [he] at hk
    exact (mul_eq_zero.mp hk.symm).resolve_right Complex.I_ne_zero
  filter_upwards [hTrace,ae_all_iff.mpr hDiv] with k htrace hdiv
  exact ⟨hSymm k,htrace,hdiv⟩

end QG.Scalar.Geometry.Dirichlet
