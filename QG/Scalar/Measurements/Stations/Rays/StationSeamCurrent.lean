import QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-! The local polar Green identity for the smooth seam coefficients. -/

noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

open private skewDot from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-- The divergence pairs the two full wave residuals at the seam. -/
theorem stationSeamCurrent {ι : Type} [Fintype ι]
    {A V : ℝ × ℝ → Matrix ι ι ℝ} {T Y : ℝ × ℝ → ι → ℝ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ A p)
    (hT : ContDiffAt ℝ 2 T p) (hY : ContDiffAt ℝ 2 Y p)
    (ha : (A p)ᵀ = -A p)
    (hv : V p - (V p)ᵀ = (2 : ℝ) • fderiv ℝ A p (-1,1)) :
    let dt := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (1,0)
    let dx := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (0,1)
    let wave := fun f => facePolarWaveAt (A p) (V p) (f p) (dt f p) (dx f p) (dt (dt f) p) (dx (dx f) p)
    let J := fun z => facePolarCurrent (A z) (T z) (dt T z) (dx T z) (Y z) (dt Y z) (dx Y z)
    fderiv ℝ (fun z => (J z).1) p (1,0) + fderiv ℝ (fun z => (J z).2) p (0,1) =
      T p ⬝ᵥ wave Y - wave T ⬝ᵥ Y p := by
  rcases p with ⟨t,x⟩
  intro dt dx wave J
  let entry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ i j, (continuous_apply j).comp (continuous_apply i)⟩
  let col (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hT₀ := hT.differentiableAt (by norm_num)
  have hY₀ := hY.differentiableAt (by norm_num)
  have hPartial {f : ℝ × ℝ → ι → ℝ} (hf : ContDiffAt ℝ 2 f (t,x)) (v : ℝ × ℝ) :
      DifferentiableAt ℝ (fun z => fderiv ℝ f z v) (t,x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have hTt : DifferentiableAt ℝ (dt T) (t,x) := hPartial hT (1,0)
  have hTx : DifferentiableAt ℝ (dx T) (t,x) := hPartial hT (0,1)
  have hYt : DifferentiableAt ℝ (dt Y) (t,x) := hPartial hY (1,0)
  have hYx : DifferentiableAt ℝ (dx Y) (t,x) := hPartial hY (0,1)
  have hCol {f : ℝ × ℝ → ι → ℝ} (hf : DifferentiableAt ℝ f (t,x)) (i : ι) :
      DifferentiableAt ℝ (fun z => f z i) (t,x) :=
    (col i).differentiableAt.comp (t,x) hf
  have hDot {f g : ℝ × ℝ → ι → ℝ}
      (hf : ∀ i, DifferentiableAt ℝ (fun z => f z i) (t,x))
      (hg : ∀ i, DifferentiableAt ℝ (fun z => g z i) (t,x)) :
      DifferentiableAt ℝ (fun z => f z ⬝ᵥ g z) (t,x) :=
    DifferentiableAt.fun_sum fun i _ => (hf i).mul (hg i)
  have hAY (i : ι) : DifferentiableAt ℝ (fun z => (A z *ᵥ Y z) i) (t,x) :=
    DifferentiableAt.fun_sum fun j _ =>
      ((entry i j).differentiableAt.comp (t,x) hA).mul (hCol hY₀ j)
  have hConn : DifferentiableAt ℝ (fun z => 2 * (T z ⬝ᵥ (A z *ᵥ Y z))) (t,x) :=
    (hDot (hCol hT₀) hAY).const_mul 2
  have hSkew {f g : ℝ × ℝ → ι → ℝ} (hf : DifferentiableAt ℝ f (t,x))
      (hg : DifferentiableAt ℝ g (t,x)) :
      DifferentiableAt ℝ (fun z => skewDot (T z) (f z) (Y z) (g z)) (t,x) :=
    (hDot (hCol hT₀) (hCol hg)).sub (hDot (hCol hf) (hCol hY₀))
  have hJt : DifferentiableAt ℝ (fun z => (J z).1) (t,x) :=
    (hSkew hTt hYt).sub hConn
  have hJx : DifferentiableAt ℝ (fun z => (J z).2) (t,x) :=
    (hSkew hTx hYx).neg.add hConn
  have time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℝ × ℝ → E} (hf : DifferentiableAt ℝ f (t,x)) (L : E →L[ℝ] ℝ) :
      HasDerivAt (fun s => L (f (s,x))) (L (fderiv ℝ f (t,x) (1,0))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hf.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  have radius {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℝ × ℝ → E} (hf : DifferentiableAt ℝ f (t,x)) (L : E →L[ℝ] ℝ) :
      HasDerivAt (fun s => L (f (t,s))) (L (fderiv ℝ f (t,x) (0,1))) x :=
    L.hasFDerivAt.comp_hasDerivAt x (hf.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)))
  have hTimeRule := facePolarCurrent_hasDerivAt_time
    (At := fderiv ℝ A (t,x) (1,0)) (Ttt := dt (dt T) (t,x)) (Ytt := dt (dt Y) (t,x))
    (A := fun s => A (s,x)) (T := fun s => T (s,x)) (Y := fun s => Y (s,x))
    (Tt := fun s => dt T (s,x)) (Yt := fun s => dt Y (s,x))
    (Tx := fun s => dx T (s,x)) (Yx := fun s => dx Y (s,x))
    (fun i j => time hA (entry i j)) (fun i => time hT₀ (col i))
    (fun i => time hTt (col i)) (fun i => time hY₀ (col i)) (fun i => time hYt (col i))
  have hRadiusRule := facePolarCurrent_hasDerivAt_radius
    (Ax := fderiv ℝ A (t,x) (0,1)) (Txx := dx (dx T) (t,x)) (Yxx := dx (dx Y) (t,x))
    (A := fun s => A (t,s)) (T := fun s => T (t,s)) (Y := fun s => Y (t,s))
    (Tt := fun s => dt T (t,s)) (Yt := fun s => dt Y (t,s))
    (Tx := fun s => dx T (t,s)) (Yx := fun s => dx Y (t,s))
    (fun i j => radius hA (entry i j)) (fun i => radius hT₀ (col i))
    (fun i => radius hTx (col i)) (fun i => radius hY₀ (col i)) (fun i => radius hYx (col i))
  have hTime := (time hJt (ContinuousLinearMap.id ℝ ℝ)).unique hTimeRule
  have hRadius := (radius hJx (ContinuousLinearMap.id ℝ ℝ)).unique hRadiusRule
  have hDirection : ((-1,1) : ℝ × ℝ) = (0,1) - (1,0) := by
    ext <;> norm_num
  rw [hDirection,map_sub] at hv
  have hLaw := facePolarCurrent_divergence_algebra (A (t,x)) (V (t,x))
    (fderiv ℝ A (t,x) (1,0)) (fderiv ℝ A (t,x) (0,1)) ha hv
    (T (t,x)) (dt T (t,x)) (dx T (t,x)) (dt (dt T) (t,x)) (dx (dx T) (t,x))
    (Y (t,x)) (dt Y (t,x)) (dx Y (t,x)) (dt (dt Y) (t,x)) (dx (dx Y) (t,x))
  dsimp only [ContinuousLinearMap.id_apply] at hTime hRadius
  rw [hTime,hRadius]
  simp only [sub_dotProduct,sub_mulVec,mulVec_sub,dotProduct_sub] at hLaw
  dsimp only [dt,dx] at hLaw
  dsimp only [wave,dt,dx]
  linarith only [hLaw]

end QG.Scalar.Measurements.Stations
