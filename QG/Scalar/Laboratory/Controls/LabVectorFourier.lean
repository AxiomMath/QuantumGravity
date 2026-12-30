import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Order.Filter.AtTopBot.Interval

/-! Hilbert-valued Fourier columns for the physical clock. -/

noncomputable section
open MeasureTheory AddCircle Set Filter
open scoped InnerProductSpace Topology
namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : ℝ} [Fact (0 < T)]

private def vectorMonomial (n : ℤ) (v : E) : C(AddCircle T, E) :=
  ⟨fun u => fourier n u • v, (fourier n).continuous.smul continuous_const⟩

private theorem vectorMonomial_inner (n m : ℤ) (v w : E) :
    ⟪ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) n v),
      ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) m w)⟫_ℂ =
    (if n = m then 1 else 0) * ⟪v,w⟫_ℂ := by
  rw [L2.inner_def]
  trans ∫ u : AddCircle T, ⟪fourier n u • v, fourier m u • w⟫_ℂ ∂haarAddCircle
  · apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle (vectorMonomial (T := T) n v),
      ContinuousMap.coeFn_toAEEqFun haarAddCircle (vectorMonomial (T := T) m w)] with u hu hv
    change (ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) n v) :
      AddCircle T → E) u = fourier n u • v at hu
    change (ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) m w) :
      AddCircle T → E) u = fourier m u • w at hv
    rw [hu, hv]
  · simp only [inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [integral_mul_const,
    ← show ⟪fourierLp (T := T) 2 n, fourierLp (T := T) 2 m⟫_ℂ =
        ∫ u : AddCircle T, fourier m u * starRingEnd ℂ (fourier n u) ∂haarAddCircle from by
      rw [ContinuousMap.inner_toLp]]
    rw [orthonormal_iff_ite.mp orthonormal_fourier]

/-- Each normalized scalar Fourier mode embeds a whole Hilbert space
as an orthogonal coefficient space in the clock's normalized Haar L². -/
def labVectorFourierMode (n : ℤ) : E →ₗᵢ[ℂ] Lp E 2 (@haarAddCircle T _) where
  toFun v := ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial n v)
  map_add' v w := by
    rw [← map_add]
    congr 1
    ext u
    exact smul_add _ _ _
  map_smul' z v := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext u
    exact smul_comm _ _ _
  norm_map' v := by
    change ‖ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) n v)‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), vectorMonomial_inner, ite_true, one_mul]

theorem labVectorFourierModes_orthogonal :
    OrthogonalFamily ℂ (fun _ : ℤ => E) (labVectorFourierMode (T := T)) := by
  intro n m h v w
  change ⟪ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) n v),
      ContinuousMap.toLp 2 haarAddCircle ℂ (vectorMonomial (T := T) m w)⟫_ℂ = _
  rw [vectorMonomial_inner, ite_eq_right h, zero_mul]

variable [CompleteSpace E]

private theorem labVectorFourierMode_inner_coeff (f : Lp E 2 (@haarAddCircle T _))
    (n : ℤ) (v : E) :
    ⟪labVectorFourierMode n v, f⟫_ℂ = ⟪v, fourierCoeff f n⟫_ℂ := by
  have hfi : Integrable (fun u : AddCircle T => f u) haarAddCircle :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  change _ = innerSL ℂ v (fourierCoeff f n)
  rw [fourierCoeff, ← (innerSL ℂ v).integral_comp_comm (hfi.fourier_smul (-n)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle (vectorMonomial (T := T) n v)] with u hu
  change (labVectorFourierMode n v : AddCircle T → E) u = fourier n u • v at hu
  simp only [hu, innerSL_apply_apply, inner_smul_left, inner_smul_right, ← fourier_neg]

private theorem labVectorFourier_zero (f : Lp E 2 (@haarAddCircle T _))
    (hf : ∀ n, fourierCoeff f n = 0) : f = 0 := by
  have hfi : Integrable (fun u : AddCircle T => f u) haarAddCircle :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  have hscalar (v : E) : ∀ᵐ u ∂haarAddCircle, ⟪v, f u⟫_ℂ = 0 := by
    let L := innerSL ℂ v
    let q := L.compLp f
    have hq (n : ℤ) : fourierCoeff q n = 0 := by
      have he : fourierCoeff q n = L (fourierCoeff f n) := by
        rw [fourierCoeff, fourierCoeff, ← L.integral_comp_comm (hfi.fourier_smul (-n))]
        refine integral_congr_ae ?_
        filter_upwards [L.coeFn_compLp f] with u hu
        change q u = L (f u) at hu
        rw [hu, map_smul, smul_eq_mul]
      rw [he, hf n, map_zero]
    have hz : q = 0 := by
      apply fourierBasis.repr.injective
      ext n
      rw [fourierBasis_repr, hq, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have hq0 : ∀ᵐ u ∂haarAddCircle, q u = 0 := hz ▸ Lp.coeFn_zero ℂ 2 haarAddCircle
    filter_upwards [L.coeFn_compLp f, hq0] with u h u0
    exact h.symm.trans u0
  obtain ⟨K, ⟨D, hD, hDK⟩, hK⟩ := (Lp.aestronglyMeasurable f).isSeparable_ae_range
  apply Lp.ext
  filter_upwards [hK, (ae_ball_iff hD).2 (fun v _ => hscalar v),
    Lp.coeFn_zero E 2 (@haarAddCircle T _)] with u hu hv hz
  rw [show (0 : Lp E 2 (@haarAddCircle T _)) u = 0 from hz]
  have hzero : (closure D) ⊆ {v : E | ⟪v, f u⟫_ℂ = 0} :=
    closure_minimal hv (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  exact inner_self_eq_zero.mp (hzero (hDK hu))

/-- Every Hilbert-valued clock column has a Fourier expansion on the
same circle and no separability requirement on the ambient carrier. -/
theorem labVectorFourierModes_complete :
    IsHilbertSum ℂ (fun _ : ℤ => E) (labVectorFourierMode (T := T)) := by
  apply IsHilbertSum.mk labVectorFourierModes_orthogonal
  let M := (⨆ n : ℤ, LinearMap.range (labVectorFourierMode (T := T) (E := E) n).toLinearMap).topologicalClosure
  change ⊤ ≤ M
  have hM : IsClosed (M : Set (Lp E 2 (@haarAddCircle T _))) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace M := hM.completeSpace_coe
  apply le_of_eq
  symm
  apply (Submodule.orthogonal_eq_bot_iff (K := M)).mp
  apply le_bot_iff.mp
  intro f hf
  rw [Submodule.mem_bot]
  apply labVectorFourier_zero
  intro n
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← labVectorFourierMode_inner_coeff]
  exact (M.mem_orthogonal f).mp hf _ (Submodule.le_topologicalClosure _
    (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ _)))

/-- The Hilbert sum uses the actual Bochner Fourier coefficients. -/
theorem labVectorFourierMode_coeff (f : Lp E 2 (@haarAddCircle T _)) (n : ℤ) :
    labVectorFourierModes_complete.linearIsometryEquiv f n = fourierCoeff f n := by
  let H := labVectorFourierModes_complete (T := T) (E := E)
  apply ext_inner_left ℂ
  intro v
  rw [← labVectorFourierMode_inner_coeff, ← H.linearIsometryEquiv_symm_apply_single (i := n) v,
    ← H.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  exact (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℤ => E) n v _).symm

/-- The Fourier partial sums converge in the same normalized Haar L². -/
theorem labVectorFourier_hasSum (f : Lp E 2 (@haarAddCircle T _)) :
    HasSum (fun n => labVectorFourierMode n (fourierCoeff f n)) f := by
  let H := labVectorFourierModes_complete (T := T) (E := E)
  simpa only [labVectorFourierMode_coeff, LinearIsometryEquiv.symm_apply_apply] using
    H.hasSum_linearIsometryEquiv_symm (H.linearIsometryEquiv f)

/-- Every finite Fourier cut is contractive on the full clock carrier. -/
theorem labVectorFourier_cut_norm_le (f : Lp E 2 (@haarAddCircle T _)) (s : Finset ℤ) :
    ‖∑ n ∈ s, labVectorFourierMode (T := T) n (fourierCoeff f n)‖ ≤ ‖f‖ := by
  let H := labVectorFourierModes_complete (T := T) (E := E)
  let q := H.linearIsometryEquiv f
  have hnorm := lp.hasSum_norm (p := 2) (by norm_num) q
  have hs : HasSum (fun n => ‖fourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, q, labVectorFourierMode_coeff,
      LinearIsometryEquiv.norm_map] using hnorm
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), labVectorFourierModes_orthogonal.norm_sum]
  exact hs.tsum_eq ▸ hs.summable.sum_le_tsum s (fun n _ => sq_nonneg _)

/-- Fourier projection onto a finite mode set on the unmodified L² carrier. -/
def labVectorFourierCut (s : Finset ℤ) : Lp E 2 (@haarAddCircle T _) →L[ℂ] Lp E 2 (@haarAddCircle T _) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑ n ∈ s, labVectorFourierMode n (fourierCoeff f n)
      map_add' := by
        intro f g
        simp only [← labVectorFourierMode_coeff, map_add, lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro a f
        simp only [← labVectorFourierMode_coeff, map_smul, RingHom.id_apply,
          lp.coeFn_smul, Pi.smul_apply, Finset.smul_sum] }
    1 (fun f => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using labVectorFourier_cut_norm_le f s)

theorem labVectorFourierCut_apply (s : Finset ℤ) (f : Lp E 2 (@haarAddCircle T _)) :
    labVectorFourierCut s f = ∑ n ∈ s, labVectorFourierMode n (fourierCoeff f n) := rfl

/-- On any compact set of clock columns, one centered cutoff controls
the full set in the same Hilbert norm. -/
theorem labVectorFourierCut_eventually_compact {K : Set (Lp E 2 (@haarAddCircle T _))}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ f ∈ K,
      ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f - f‖ < ε := by
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, _, hA, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded η hη
  let P (r : ℕ) := labVectorFourierCut (T := T) (E := E) (Finset.Icc (-(r : ℤ)) (r : ℤ))
  have hfin (f : Lp E 2 (@haarAddCircle T _)) :
      ∀ᶠ r in atTop, ‖P r f - f‖ < η := by
    have h := (labVectorFourier_hasSum f).comp (Finset.tendsto_Icc_neg (R := ℤ))
    exact (Metric.tendsto_atTop.mp h η hη).elim fun N hN =>
      eventually_atTop.mpr ⟨N, fun r hr => by simpa only [P, labVectorFourierCut_apply,
        Function.comp_def, dist_eq_norm] using hN r hr⟩
  filter_upwards [(eventually_all_finite hA).mpr (fun f _ => hfin f)] with r hr f hf
  obtain ⟨z, hz, hn⟩ := Set.mem_iUnion₂.mp (hcover hf)
  have hnear := Metric.mem_ball.mp hn
  have hp : ‖P r f - P r z‖ ≤ ‖f-z‖ := by
    rw [← map_sub]
    change ‖labVectorFourierCut _ (f-z)‖ ≤ _
    rw [labVectorFourierCut_apply]
    exact labVectorFourier_cut_norm_le _ _
  have hb := norm_sub_le_norm_sub_add_norm_sub (P r f) (P r z) f
  have hb' := norm_sub_le_norm_sub_add_norm_sub (P r z) z f
  rw [dist_eq_norm] at hnear
  rw [norm_sub_rev z f] at hb'
  linarith only [hb, hb', hp, hnear, hr z hz, show ε = 3*η by dsimp [η]; ring]

end QG.Scalar.Laboratory
