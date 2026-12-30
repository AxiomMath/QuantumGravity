import QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
import QG.Geometry.Hamiltonian.TTLongitudinal
import QG.Scalar.Geometry.MassVariation.MassRayEntranceAction
import QG.Scalar.Geometry.MassVariation.MassRaySemidefiniteMomentum

/-! Rigidity of a positive translated vacuum profile in the completed
order-six conformal and longitudinal slots. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

open private eq_limit_of_partialD_eq_zero from QG.Scalar.Geometry.Spacetime.ConformalVacuumRigidity
open private grad2_fourth partialD_fourth from QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
open private exists_uniform_pos_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayMargin
open private physical_longitudinalL2 from QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient
open private nativeDirichlet_contDiff_two from QG.Scalar.Geometry.MassVariation.MassRayEntranceAction

private theorem native_six_gradient_mem (U : Axis → ScalarCompletion 6)
    (hD : ∀ j i, MemLp (partialD (dirichletValue 4 (U j)) i) 2 volume) :
    spatialTensorL2 (fun x => Matrix.of fun i j => partialD (dirichletValue 4 (U j)) i x)
      (fun i j => hD j i) ∈ gradientSpace := by
  let r (i : Axis) : ScalarCompletion 2 := dirichletForget (by decide) (U i)
  have hDense (i : Axis) : ∃ f : ℕ → Test,
      Tendsto (fun n => includeScalar 2 (f n)) atTop (𝓝 (r i)) := by
    obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (dense_scalar 2 (r i))
    choose f hf using hg
    exact ⟨f, ht.congr fun n => (hf n).symm⟩
  choose f hf using hDense
  let T := spatialTensorL2 (fun x => Matrix.of fun i j => partialD (dirichletValue 4 (U j)) i x)
    (fun i j => hD j i)
  have he (i j : Axis) : T (i,j) = rateValue (gradientRate i (r j)) := by
    apply Lp.ext
    exact (spatialTensorL2_ae (fun i j => hD j i) i j).trans (gradientRate_ae i (r j)).symm
  have hg : Tendsto (fun n => vectorGradient (fun i => f i n)) atTop (𝓝 T) := by
    apply (PiLp.homeomorph 2 (fun _ : Axis × Axis => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    rintro ⟨i,j⟩
    change Tendsto (fun n => scalarL2 (testD i (f j n))) atTop (𝓝 (T (i,j)))
    rw [he]
    have ht := ((rateValue ∘L gradientRate i).continuous.tendsto (r j)).comp (hf j)
    refine ht.congr (fun n => ?_)
    change rateValue (gradientRate i (includeScalar 2 (f j n))) = _
    rw [gradientRate_test]
    apply Lp.ext
    exact (rateValue_test _).trans ((testD i (f j n)).coeFn_toLp 2 volume).symm
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hg
    (.of_forall fun n => vectorGradient_mem _)

private theorem native_six_longitudinal_eq_zero (U : Axis → ScalarCompletion 6)
    (hD : ∀ j i, MemLp (partialD (dirichletValue 4 (U j)) i) 2 volume)
    (hL : ∀ x, radialLongitudinal (fun j => dirichletValue 4 (U j)) x = 0) :
    ∀ j x, dirichletValue 4 (U j) x = 0 := by
  let Y : Vector3 := fun j => dirichletValue 4 (U j)
  let G := spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x) (fun i j => hD j i)
  have hGrad : G ∈ gradientSpace := native_six_gradient_mem U hD
  have hzero : longitudinalL2 G = 0 := by
    rw [physical_longitudinalL2 Y hD]
    apply PiLp.ext
    rintro ⟨i,j⟩
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae _ i j, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x hx h0
    rw [hx]
    change radialLongitudinal Y x i j = (0 : RealL2) x
    rw [h0]
    exact congrFun (congrFun (hL x) i) j
  have hG : G = 0 := norm_le_zero_iff.mp ((gradient_bound hGrad).trans_eq (by rw [hzero, norm_zero]))
  intro j
  have hs := (nativeDirichlet_contDiff_two (U j)).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have he : Tendsto (Y j) (Bornology.cobounded Space3) (𝓝 0) :=
    scalarValue_tendsto (dirichletForget (by decide) (U j))
  have hDer (i : Axis) : partialD (Y j) i = 0 := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ (partialD_continuous hs i) continuous_zero
    have h := spatialTensorL2_ae (fun i j => hD j i) i j
    change ⇑(G (i,j)) =ᵐ[volume] partialD (Y j) i at h
    rw [hG] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 volume)
  exact congrFun (eq_limit_of_partialD_eq_zero hs hDer he)

/-- A strictly positive conformal translated vacuum profile is flat in
all four primal slots. The momentum identity uses the weighted tensor,
and the Hamiltonian equation uses its division-free metric-entry form. -/
theorem positive_vacuum_primal_profile_eq_zero (V : AuxiliarySlot → ScalarCompletion 6)
    (hPos : ∀ x, 0 < 1 + dirichletValue 4 (V (false,none)) x)
    (hMomentum : ∀ (i : Axis) (x : Space3),
      let h (z : Space3) := 1 + dirichletValue 4 (V (false,none)) z
      let Y : Vector3 := fun j => dirichletValue 4 (V (false,some j))
      (∑ j, partialD (fun z => (h z • radialLongitudinal Y z) i j) j x) = 0)
    (hLapse : ∀ x : Space3,
      let h (z : Space3) := 1 + dirichletValue 4 (V (false,none)) z
      let Y : Vector3 := fun j => dirichletValue 4 (V (false,some j))
      let A := h x • radialLongitudinal Y x
      3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 512 * Real.pi^2 * dot3 A A) :
    ∀ (k : Option Axis), dirichletValue 4 (V (false,k)) = 0 := by
  let H : Function3 := dirichletValue 4 (V (false,none))
  let h : Function3 := fun z => 1 + H z
  let Y : Vector3 := fun j => dirichletValue 4 (V (false,some j))
  have hAux (q : AuxiliarySlot) := nativeAuxiliaryIncrement_dirichlet V q
  simp only [nativeAuxiliaryIncrement_slot] at hAux
  have hHs : ContDiff ℝ 2 H := (hAux (false,none)).1
  have hHe : Tendsto H (Bornology.cobounded Space3) (𝓝 0) := (hAux (false,none)).2.1
  have hHs₁ : ContDiff ℝ 1 H := hHs.of_le (by decide)
  have hh : ContDiff ℝ 2 h := contDiff_const.add hHs
  have hY (j : Axis) : ContDiff ℝ 2 (Y j) := (hAux (false,some j)).1
  have hY₆ (j : Axis) : MemLp (Y j) 6 volume := (hAux (false,some j)).2.2.2
  have hD (i j : Axis) : MemLp (partialD (Y i) j) 2 volume := (hAux (false,some i)).2.2.1 j
  have hAs (i j : Axis) : ContDiff ℝ 1 (fun x => (h x • radialLongitudinal Y x) i j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, radialLongitudinal, Matrix.of_apply]
    exact (hh.of_le (by decide)).mul (((partialD_smooth (hY i) j).add
      (partialD_smooth (hY j) i)).sub (contDiff_const.mul (ContDiff.sum fun k _ => partialD_smooth (hY k) k)))
  have hTop : MemLp h ⊤ volume := by
    refine memLp_top_of_bound hh.continuous.aestronglyMeasurable
      (1 + ‖dirichletValue 4 (V (false,none))‖) (.of_forall fun x => ?_)
    calc
      ‖h x‖ ≤ ‖(1 : ℝ)‖ + ‖H x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_one]
        exact add_le_add_right ((dirichletValue 4 (V (false,none))).norm_coe_le_norm x) 1
  have hA₂ (i j : Axis) : MemLp (fun x => (h x • radialLongitudinal Y x) i j) 2 volume := by
    simp only [Matrix.smul_apply, smul_eq_mul, radialLongitudinal, Matrix.of_apply]
    have hterm := ((hD i j).add (hD j i)).sub
      ((memLp_finsetSum' Finset.univ fun k _ => hD k k).const_mul (2 / 3 * kr i j))
    exact hTop.mul hterm
  have hA := weighted_longitudinal_zero_of_divergence_zero (fun x => (hPos x).le)
    (fun i => ⟨(hY i).of_le (by decide), hY₆ i⟩) hD hAs hA₂ hMomentum
  have hL (x : Space3) : radialLongitudinal Y x = 0 := by
    rcases smul_eq_zero.mp (hA x) with hz | hzero
    · exact False.elim ((hPos x).ne' hz)
    · exact hzero
  have hZeroY := native_six_longitudinal_eq_zero (fun j => V (false,some j)) hD hL
  let u : Function3 := fun x => h x ^ ((4 : ℝ)⁻¹)
  have hu (x : Space3) : 0 < u x := Real.rpow_pos_of_pos (hPos x) _
  have hu₄ (x : Space3) : u x ^ 4 = h x := by
    change (h x ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = h x
    rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num]
    have hx : 0 ≤ h x := (hPos x).le
    rw [← Real.rpow_mul hx, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]
  have huS : ContDiff ℝ 2 u := hh.rpow_const_of_ne fun x => (hPos x).ne'
  have hhEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hHe
  have huEnd : Tendsto u (Bornology.cobounded Space3) (𝓝 1) := by
    have ht := (Real.continuousAt_rpow_const 1 ((4 : ℝ)⁻¹) (Or.inl one_ne_zero)).tendsto.comp hhEnd
    rw [Real.one_rpow] at ht
    exact ht
  obtain ⟨m, hm, hlow⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one huS.continuous hu huEnd
  have hu₆ : MemLp (u - 1) 6 volume := by
    apply (hAux (false,none)).2.2.2.norm.mono' (huS.continuous.sub continuous_const).aestronglyMeasurable
    filter_upwards with x
    change ‖u x - 1‖ ≤ ‖H x‖
    have hHx : H x = u x ^ 4 - 1 := by rw [hu₄]; simp [h]
    rw [hHx, Real.norm_eq_abs, Real.norm_eq_abs, ← show (u x - 1) *
      (u x ^ 3 + u x ^ 2 + u x + 1) = u x ^ 4 - 1 by ring, abs_mul]
    have hb : 1 ≤ |u x ^ 3 + u x ^ 2 + u x + 1| :=
      (le_add_of_nonneg_left (add_nonneg (add_nonneg (pow_nonneg (hu x).le _) (sq_nonneg _))
        (hu x).le)).trans (le_abs_self _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg (u x - 1))
  have hfour : (fun x => u x ^ 4) = h := funext hu₄
  have hPartial (i : Axis) (x : Space3) : partialD h i x = 4 * u x ^ 3 * partialD u i x := by
    rw [← hfour, partialD_fourth (huS.differentiable (by decide) x) i]
  have hu₂ (i : Axis) : MemLp (partialD u i) 2 volume := by
    apply (((hAux (false,none)).2.2.1 i).norm.const_mul ((4 * m ^ 3)⁻¹)).mono'
      (partialD_continuous (huS.of_le (by decide)) i).aestronglyMeasurable
    filter_upwards with x
    have he : partialD h i x = partialD H i x := by
      change fderiv ℝ (fun z => 1 + H z) x (axis i) = _
      rw [fderiv_const_add]
      rfl
    rw [← he, hPartial, norm_mul, Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pow_nonneg (hu x).le 3))]
    change ‖partialD u i x‖ ≤ (4 * m ^ 3)⁻¹ * (4 * u x ^ 3 * ‖partialD u i x‖)
    rw [← mul_assoc]
    have hc : 1 ≤ (4 * m ^ 3)⁻¹ * (4 * u x ^ 3) := by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (by positivity)).2 (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (hlow x) 3) (by norm_num : (0:ℝ) ≤ 4))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (partialD u i x))
  have huΔ : grad2 u = 0 := by
    funext x
    have he := hLapse x
    change 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x =
      512 * Real.pi^2 * dot3 (h x • radialLongitudinal Y x) (h x • radialLongitudinal Y x) at he
    rw [hA x, show dot3 (0 : Mat3) 0 = 0 by simp [dot3], mul_zero, ← hfour, grad2_fourth huS x] at he
    simp only [partialD_fourth (huS.differentiable (by decide) x), mul_pow, ← Finset.mul_sum] at he
    have hz : 16 * u x ^ 7 * grad2 u x = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hz).resolve_left (mul_pos (by norm_num) (pow_pos (hu x) _)).ne'
  have huOne := conformal_factor_eq_one_of_grad2_zero huS huEnd hu₆ hu₂ huΔ
  intro k
  apply BoundedContinuousFunction.ext
  intro x
  cases k with
  | none =>
    have hx := hu₄ x
    rw [huOne] at hx
    change dirichletValue 4 (V (false,none)) x = (0 : ℝ)
    change (1 : ℝ) ^ 4 = 1 + dirichletValue 4 (V (false,none)) x at hx
    linarith only [hx]
  | some j => exact hZeroY j x

end QG.Scalar.Geometry.Dirichlet
