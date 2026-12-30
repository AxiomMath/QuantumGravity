import QG.Scalar.Measurements.Area.Traces.TensorTrace

/-! The homogeneous radial and mixed null constraints on a flat cone. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private exists_unitCurve from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private screenAxis_tangent from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationFlatScreen_const {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f 0 t) : f a = f b := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  exact (constant_of_has_deriv_right_zero hc
    (fun t ht => (hd t (mem_Icc_of_Ico ht)).hasDerivWithinAt) b ⟨h,le_rfl⟩).symm

private theorem stationFlatScreen_angular_null {Z : Space3 → Four}
    {n X : Space3} (hn : ‖n‖ = 1) (hX : ⟪n,X⟫_ℝ = 0)
    (hZ : DifferentiableAt ℝ Z n)
    (h : ∀ m, ‖m‖ = 1 → minkowski (-1,m) (Z m) = 0) :
    minkowski (-1,n) (fderiv ℝ Z n X) = -⟪X,(Z n).2⟫_ℝ := by
  obtain ⟨γ,_,hγ,hγ',hUnit⟩ := exists_unitCurve hn hX
  have hD : HasDerivAt (Z ∘ γ) (fderiv ℝ Z n X) 0 := by
    rw [← hγ] at hZ ⊢
    exact hZ.hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hP := (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt 0 hD
  have hF := hP.add (hγ'.inner ℝ hD.snd)
  have hZero : (fun t => ((Z ∘ γ) t).1 + ⟪γ t,((Z ∘ γ) t).2⟫_ℝ) =
      (fun _ => (0 : ℝ)) := by
    funext t
    simpa [minkowski] using h (γ t) (hUnit t)
  change HasDerivAt (fun t => ((Z ∘ γ) t).1 + ⟪γ t,((Z ∘ γ) t).2⟫_ℝ) _ 0 at hF
  rw [hZero] at hF
  have he := hF.unique (hasDerivAt_const _ _)
  simp only [Function.comp_apply, hγ] at he
  change ((fderiv ℝ Z n) X).1 + (⟪n,((fderiv ℝ Z n) X).2⟫_ℝ + ⟪X,(Z n).2⟫_ℝ) = 0 at he
  simp only [minkowski, neg_neg, one_mul]
  linarith only [he]

private theorem stationFlatScreen_radial_null {Z : Space3 × ℝ → Four} {b : ℝ}
    (hZ : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, DifferentiableAt ℝ (fun t => Z (n,t)) r)
    (hTip : ∀ n : Space3, ‖n‖ = 1 → Tendsto (fun t => Z (n,t)) (𝓝[>] 0) (𝓝 0))
    (hRR : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b,
      minkowski (-1,n) (deriv (fun t => Z (n,t)) r) = 0) :
    ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, minkowski (-1,n) (Z (n,r)) = 0 := by
  intro n hn r hr
  let f (t : ℝ) := minkowski (-1,n) (Z (n,t))
  have hd (t : ℝ) (ht : t ∈ Ioc 0 b) : HasDerivAt f 0 t := by
    have h := (hZ n hn t ht).hasDerivAt
    have hP := (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt t h
    have he := hP.add ((hasDerivAt_const t n).inner ℝ h.snd)
    have hf : f = (fun s => (Z (n,s)).1 + ⟪n,(Z (n,s)).2⟫_ℝ) := by
      funext s
      simp [f,minkowski]
    rw [hf]
    apply he.congr_deriv
    simpa [minkowski] using hRR n hn t ht
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun p : Four => minkowski (-1,n) p) := by unfold minkowski; fun_prop
    simpa [f,minkowski,Function.comp_def] using hc.continuousAt.tendsto.comp (hTip n hn)
  have he : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ => f r := by
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    exact stationFlatScreen_const ht.2.le (fun u hu => hd u ⟨ht.1.trans_le hu.1, hu.2.trans hr.2⟩)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim

private theorem stationFlatScreen_tangent_ratio {Z : Space3 × ℝ → Four} {b : ℝ}
    (hZ : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, DifferentiableAt ℝ (fun t => Z (n,t)) r)
    (hA : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, DifferentiableAt ℝ (fun m => Z (m,r)) n)
    (hN : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, minkowski (-1,n) (Z (n,r)) = 0)
    (hMix : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, ∀ i : Axis,
      minkowski (deriv (fun t => Z (n,t)) r) (r • ((0,screenAxis n i) : Four)) +
      minkowski (-1,n) (fderiv ℝ (fun m => Z (m,r)) n (screenAxis n i)) = 0) :
    ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, ∀ i : Axis,
      ⟪screenAxis n i,(Z (n,r)).2⟫_ℝ / r = ⟪screenAxis n i,(Z (n,b)).2⟫_ℝ / b := by
  intro n hn r hr i
  let X := screenAxis n i
  let f (t : ℝ) := ⟪X,(Z (n,t)).2⟫_ℝ
  have hD (t : ℝ) (ht : t ∈ Icc r b) : HasDerivAt (fun s => f s / s) 0 t := by
    have ht' : t ∈ Ioc 0 b := ⟨hr.1.trans_le ht.1,ht.2⟩
    have ha := stationFlatScreen_angular_null hn (screenAxis_tangent n hn i)
      (hA n hn t ht') (fun m hm => hN m hm t ht')
    have hm := hMix n hn t ht' i
    change minkowski _ _ + minkowski (-1,n) (fderiv ℝ (fun m => Z (m,t)) n X) = 0 at hm
    rw [ha] at hm
    simp only [minkowski, Prod.smul_mk, smul_zero, mul_zero, zero_add, real_inner_smul_right] at hm
    rw [real_inner_comm (screenAxis n i) (deriv (fun t => Z (n,t)) t).2] at hm
    have hf := (hasDerivAt_const t X).inner ℝ (hZ n hn t ht').hasDerivAt.snd
    simp only [inner_zero_left, add_zero] at hf
    apply (hf.div (hasDerivAt_id t) ht'.1.ne').congr_deriv
    simp only [id_eq]
    change (_ * t - f t * 1) / t ^ 2 = 0
    rw [mul_one, mul_comm _ t, show t * ⟪X,(deriv (fun t => Z (n,t)) t).2⟫_ℝ - f t = 0 by
      simpa only [f, sub_eq_add_neg] using hm, zero_div]
  exact stationFlatScreen_const hr.2 hD

private theorem stationFlatScreen_angular_round {W : Space3 → Space3} {n : Space3}
    (hn : ‖n‖ = 1) (hW : DifferentiableAt ℝ W n)
    (h : ∀ m, ‖m‖ = 1 → ∀ i : Axis, ⟪screenAxis m i,W m⟫_ℝ = 0) (i j : Axis) :
    ⟪fderiv ℝ W n (screenAxis n i),screenAxis n j⟫_ℝ =
      ⟪n,W n⟫_ℝ * ⟪screenAxis n i,screenAxis n j⟫_ℝ := by
  let X := screenAxis n i
  let Y := screenAxis n j
  have hWm (m : Space3) (hm : ‖m‖ = 1) : W m = ⟪m,W m⟫_ℝ • m := by
    ext k
    have he := h m hm k
    simp only [screenAxis, inner_sub_left, real_inner_smul_left, axis,
      EuclideanSpace.inner_single_left, map_one, one_mul] at he
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith only [he]
  obtain ⟨γ,_,hγ,hγ',hUnit⟩ := exists_unitCurve hn (screenAxis_tangent n hn i)
  have hD : HasDerivAt (W ∘ γ) (fderiv ℝ W n X) 0 := by
    rw [← hγ] at hW ⊢
    exact hW.hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hProd := (hγ'.inner ℝ hD).smul hγ'
  have he : (fun t => ⟪γ t,(W ∘ γ) t⟫_ℝ • γ t) = W ∘ γ :=
    funext (fun t => (hWm (γ t) (hUnit t)).symm)
  change HasDerivAt (fun t => ⟪γ t,(W ∘ γ) t⟫_ℝ • γ t) _ 0 at hProd
  rw [he] at hProd
  change ⟪fderiv ℝ W n X,Y⟫_ℝ = _
  rw [← hProd.unique hD]
  simp only [inner_add_left, real_inner_smul_left, Function.comp_apply, hγ,
    show ⟪n,Y⟫_ℝ = 0 from screenAxis_tangent n hn j, mul_zero, add_zero]
  rfl

end QG.Scalar.Laboratory
