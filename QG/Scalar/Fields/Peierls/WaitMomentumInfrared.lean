import QG.Scalar.Fields.Peierls.WaitMomentumFlux

/-! Infrared decomposition of the tensor component of the gauge correction. -/

noncomputable section

open Matrix MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open private connectionJets matrixProdLeft matrixProdRight dotJets
  from QG.Scalar.Geometry.Dirichlet.HamiltonianRateJets

private structure BoundedGradient (f : Function3) : Prop where
  bounded : SpatialLpJets ∞ 1 f
  gradient (i : Axis) : MemLp (partialD f i) 2 volume

namespace BoundedGradient

private theorem const (a : ℝ) : BoundedGradient (fun _ => a) :=
  ⟨SpatialLpJets.constant 1 a, fun i => by
    have he : partialD (fun _ : Space3 => a) i = 0 := by
      funext x
      simp [partialD]
    rw [he]
    exact MemLp.zero⟩

private theorem mul {a b : Function3} (ha : BoundedGradient a) (hb : BoundedGradient b) :
    BoundedGradient (fun x => a x * b x) := by
  refine ⟨ha.bounded.mulLeft hb.bounded, fun i => ?_⟩
  have he : partialD (fun x => a x * b x) i =
      fun x => a x * partialD b i x + b x * partialD a i x :=
    funext fun x => partialD_mul ((ha.bounded.smooth 1).differentiable one_ne_zero x)
      ((hb.bounded.smooth 1).differentiable one_ne_zero x) i
  rw [he]
  exact (ha.bounded.value.fun_mul (hb.gradient i)).add (hb.bounded.value.fun_mul (ha.gradient i))

private theorem sum {ι : Type*} (s : Finset ι) {f : ι → Function3}
    (h : ∀ j ∈ s, BoundedGradient (f j)) : BoundedGradient (fun x => ∑ j ∈ s, f j x) := by
  refine ⟨SpatialLpJets.sum s fun j hj => (h j hj).bounded, fun i => ?_⟩
  have he : partialD (fun x => ∑ j ∈ s, f j x) i = fun x => ∑ j ∈ s, partialD (f j) i x :=
    funext fun x => partialD_sum s
      (fun j hj => ((h j hj).bounded.smooth 1).differentiable one_ne_zero x) i
  rw [he]
  exact memLp_finsetSum s fun j hj => (h j hj).gradient i

private theorem inv {f : Function3} {ε : ℝ} (h : BoundedGradient f)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ f x) : BoundedGradient (fun x => (f x)⁻¹) := by
  have hb := h.bounded.inv hε hlo
  refine ⟨hb, fun i => ?_⟩
  have he : partialD (fun x => (f x)⁻¹) i =
      fun x => (-1 : ℝ) * (((f x)⁻¹ * (f x)⁻¹) * partialD f i x) := by
    funext x
    have hd := (hasDerivAt_inv (hε.trans_le (hlo x)).ne').comp_hasFDerivAt x
      ((h.bounded.smooth 1).differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ f) x (axis i) = _
    rw [hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, partialD, pow_two]
    ring
  rw [he]
  have hBB : MemLp (fun x => (f x)⁻¹ * (f x)⁻¹) ∞ volume := hb.value.fun_mul hb.value
  exact (hBB.fun_mul (h.gradient i)).const_mul (-1)

private theorem sqrt {f : Function3} {ε : ℝ} (h : BoundedGradient f)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ f x) : BoundedGradient (fun x => Real.sqrt (f x)) := by
  have hb := h.bounded.sqrt hε hlo
  have hinv := hb.inv (Real.sqrt_pos.mpr hε) (fun x => Real.sqrt_le_sqrt (hlo x))
  refine ⟨hb, fun i => ?_⟩
  have he : partialD (fun x => Real.sqrt (f x)) i =
      fun x => (1 / 2 : ℝ) * ((Real.sqrt (f x))⁻¹ * partialD f i x) := by
    funext x
    have hd := ((h.bounded.smooth 1).differentiable one_ne_zero x).hasFDerivAt.sqrt
      (hε.trans_le (hlo x)).ne'
    rw [partialD, hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, partialD, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [he]
  exact (hinv.value.fun_mul (h.gradient i)).const_mul (1 / 2)

private theorem det {h : Metric3} (hh : ∀ i j, BoundedGradient (fun x => h x i j)) :
    BoundedGradient (fun x => (h x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact sum _ fun σ _ => (const _).mul (((hh (σ 0) 0).mul (hh (σ 1) 1)).mul (hh (σ 2) 2))

end BoundedGradient

/-- The inverse spatial metric and both volume coefficients have bounded
values and square-integrable first derivatives on a uniformly positive
stationary slice. -/
private theorem momentumFlux_metricCoefficients {h : Metric3} {ε : ℝ}
    (hh : ∀ i j, BoundedGradient (fun x => h x i j))
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ (h x).det) :
    (∀ i j, BoundedGradient (fun x => (h x)⁻¹ i j)) ∧
    BoundedGradient (fun x => Real.sqrt (h x).det) ∧
    BoundedGradient (fun x => (Real.sqrt (h x).det)⁻¹) := by
  have hdet := BoundedGradient.det hh
  have hvol := hdet.sqrt hε hlo
  refine ⟨fun i j => ?_, hvol, hvol.inv (Real.sqrt_pos.mpr hε) (fun x => Real.sqrt_le_sqrt (hlo x))⟩
  let B : Metric3 := fun x => (h x).updateRow j (Pi.single i 1)
  have hB (a b : Axis) : BoundedGradient (fun x => B x a b) := by
    by_cases ha : a = j
    · subst a
      simpa only [B, Matrix.updateRow_self] using BoundedGradient.const ((Pi.single (M := fun _ : Axis => ℝ) i 1) b)
    · simpa only [B, Matrix.updateRow_ne ha] using hh a b
  have he : (fun x => (h x)⁻¹ i j) = fun x => (h x).det⁻¹ * (B x).det := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [he]
  exact (hdet.inv hε hlo).mul (BoundedGradient.det hB)

private theorem mul_integrable {f R : Function3} (hf : MemLp f ∞ volume) (hR : Integrable R) :
    Integrable (fun x => f x * R x) :=
  memLp_one_iff_integrable.mp (hf.fun_mul (memLp_one_iff_integrable.mpr hR))

private theorem gaugePressure_integrable {h P : Metric3} {N w : Function3} {V a : Vector3}
    (H : HamiltonianRateJetBounds h P N V w a) {γ : ℝ}
    (hB : ∀ i j, BoundedGradient (fun x => (h x)⁻¹ i j))
    (hv : BoundedGradient (fun x => Real.sqrt (h x).det))
    (hvi : BoundedGradient (fun x => (Real.sqrt (h x).det)⁻¹))
    (i j : Axis) : Integrable (fun x => pressure γ (h x) (P x) (w x) (fun k => a k x) i j) := by
  have hH (i j : Axis) := (H.metric i j).lower (t := 0) (by decide)
  have hP (i j : Axis) := (H.momentum i j).lower (t := 0) (by decide)
  have hT := (dotJets hH hP).value
  have hHP := matrixProdLeft hH hP
  have hHPH := matrixProdRight hHP hH
  have hPHP : Integrable (fun x => (P x * h x * P x) i j) := by
    have he : (fun x => (P x * h x * P x) i j) =
        fun x => ∑ k, (P x * h x) i k * P x k j := funext fun x => Matrix.mul_apply
    rw [he]
    exact integrable_finsetSum _ fun k _ => (matrixProdRight hP hH i k).value.integrable_mul (hP k j).value
  have hSq : Integrable (fun x => square (h x) (P x)) := by
    simp only [square,pow_two]
    exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hP k l).value.integrable_mul (hHPH k l).value).sub ((hT.integrable_mul hT).div_const 2)
  have hGr : Integrable (fun x => gradPair (h x)⁻¹ (fun k => a k x)) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => by
      have hk : MemLp (fun x => (h x)⁻¹ k l * a k x) 2 volume :=
        (hB k l).bounded.value.fun_mul (H.scalarGradient k).value
      exact hk.integrable_mul (H.scalarGradient l).value
  have hW : MemLp (fun x => w x * (Real.sqrt (h x).det)⁻¹) 2 volume :=
    H.scalarMomentum.value.fun_mul hvi.bounded.value
  have hDy : Integrable (fun x => raised (h x)⁻¹ (dyad (fun k => a k x) (fun k => a k x)) i j) := by
    simp only [raised_dyad]
    have ha' (l : Axis) : MemLp (fun x => ∑ k, (h x)⁻¹ l k * a k x) 2 volume :=
      memLp_finsetSum _ fun k _ => (hB l k).bounded.value.fun_mul (H.scalarGradient k).value
    exact (ha' i).integrable_mul (ha' j)
  simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv γ, div_eq_mul_inv (w _), pow_two]
  refine (mul_integrable (hvi.bounded.value.const_mul γ) ?_).add
    (mul_integrable hv.bounded.value ?_)
  · exact ((hPHP.const_mul 2).sub (hT.integrable_mul (hP i j).value)).sub
      ((mul_integrable (hB i j).bounded.value (hSq.div_const 2)).congr (.of_forall fun x => mul_comm ..))
  · exact ((mul_integrable (hB i j).bounded.value ((hGr.sub (hW.integrable_mul hW)).div_const 4)).congr
      (.of_forall fun x => mul_comm ..)).sub (hDy.const_mul (1 / 2))

/-- Each tensor-momentum entry of the gauge generator is the divergence
of an (L^2) current plus an (L^1) remainder. The source of this infrared
bound is the divergence of the linear curvature and transport terms and
absolute integrability of their quadratic terms. -/
theorem gaugeGenerator_momentum_flux {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} {m : Function3} {Y : Vector3}
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) m Y z.pi (partialD z.phi))
    (hmd : ∀ k, SpatialLpJets 2 1 (partialD m k)) (i j : Axis) :
    MomentumFlux (fun x => (generator c z p m Y x).momentum i j) := by
  let h := z.metric c p
  let P := z.momentum c p
  have hH (i j : Axis) : BoundedGradient (fun x => h x i j) :=
    ⟨(H.metric i j).lower (by decide), fun k => (H.metricGradient k i j).value⟩
  have hm : BoundedGradient m := ⟨H.lapse.lower (by decide),fun k => (hmd k).value⟩
  obtain ⟨ε,hε,hlo⟩ := H.determinant
  obtain ⟨hB,hv,hvi⟩ := momentumFlux_metricCoefficients hH hε hlo
  have hΓ := connectionJets (fun k l => (hB k l).bounded)
    (fun k l m => (H.metricGradient k l m).lower (t := 1) (by decide))
  have hRic (k l : Axis) : MomentumFlux (fun x => ricci3 h x k l) := by
    unfold ricci3
    refine MomentumFlux.sum _ fun a _ => MomentumFlux.add
      ((MomentumFlux.partialD (hΓ a k l) a).sub (MomentumFlux.partialD (hΓ a k a) l)) ?_
    exact MomentumFlux.of_integrable (integrable_finsetSum _ fun b _ =>
      ((hΓ a a b).value.integrable_mul (hΓ b k l).value).sub
        ((hΓ a l b).value.integrable_mul (hΓ b k a).value))
  have hHess (k l : Axis) : MomentumFlux (fun x => CurvatureChange.hessian h m x k l) := by
    change MomentumFlux (fun x => partialD (partialD m l) k x -
      ∑ a, gamma3 h x a k l * partialD m a x)
    exact (MomentumFlux.partialD (hmd l) k).sub (MomentumFlux.of_integrable
      (integrable_finsetSum _ fun a _ => (hΓ a k l).value.integrable_mul (hmd a).value))
  have mulB {f g : Function3} (hf : MomentumFlux f) (hg : BoundedGradient g) :
      MomentumFlux (fun x => g x * f x) := hf.mul hg.bounded hg.gradient
  have hRaised {A : Metric3} (hA : ∀ k l, MomentumFlux (fun x => A x k l)) (i j : Axis) :
      MomentumFlux (fun x => raised (h x)⁻¹ (A x) i j) := by
    simp only [raised, Matrix.of_apply]
    exact MomentumFlux.sum _ fun k _ => MomentumFlux.sum _ fun l _ =>
      mulB (hA k l) ((hB i k).mul (hB j l))
  have hContraction {A : Metric3} (hA : ∀ k l, MomentumFlux (fun x => A x k l)) :
      MomentumFlux (fun x => dot3 (h x)⁻¹ (A x)) := by
    unfold dot3
    exact MomentumFlux.sum _ fun k _ => MomentumFlux.sum _ fun l _ => mulB (hA k l) (hB k l)
  have hCurv : MomentumFlux (fun x => CurvatureChange.load h m x i j) := by
    simp only [CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hScalar : MomentumFlux (scalar3 h) := hContraction (A := fun x => Matrix.of (ricci3 h x)) hRic
    have hSc : MomentumFlux (fun x => scalar3 h x / 2 * (h x)⁻¹ i j) := by
      simpa only [div_eq_mul_inv, mul_comm (scalar3 _ _), mul_comm _ ((h _)⁻¹ i j)] using
        mulB (hScalar.scale (2 : ℝ)⁻¹) (hB i j)
    apply MomentumFlux.add
    · exact mulB ((hRaised (A := fun x => Matrix.of (ricci3 h x)) hRic i j).sub hSc) hm
    · have he : MomentumFlux (fun x => dot3 (h x)⁻¹ (CurvatureChange.hessian h m x) * (h x)⁻¹ i j) := by
        simpa only [mul_comm (dot3 _ _)] using mulB (hContraction hHess) (hB i j)
      exact he.sub (hRaised hHess i j)
  have hLie : MomentumFlux (fun x => momentumLie P Y x i j) := by
    simp only [momentumLie, Matrix.of_apply]
    refine MomentumFlux.sum _ fun k _ => ?_
    have hF := ((H.shift k).lower (by decide)).mulLeft ((H.momentum i j).lower (t := 1) (by decide))
    have he (x : Space3) : Y k x * entryD P k i j x + partialD (Y k) k x * P x i j =
        partialD (fun x => Y k x * P x i j) k x := by
      rw [partialD_mul (((H.shift k).smooth 1).differentiable one_ne_zero x)
        (((H.momentum i j).smooth 1).differentiable one_ne_zero x)]
      unfold entryD
      ring
    have h1 := ((MomentumFlux.partialD hF k).sub (MomentumFlux.of_integrable
      ((H.momentum k j).value.integrable_mul (H.shiftGradient i k).value))).sub
      (MomentumFlux.of_integrable ((H.momentum i k).value.integrable_mul (H.shiftGradient j k).value))
    exact (funext fun x => congrArg (fun a : ℝ => a - P x k j * partialD (Y i) k x -
      P x i k * partialD (Y j) k x) (he x).symm) ▸ h1
  have hPressure := gaugePressure_integrable H (γ := c.gamma) hB hv hvi i j
  simp only [generator, Hamiltonian.stress, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv _ c.gamma]
  exact hLie.sub ((mulB hCurv (hv.mul (BoundedGradient.const c.gamma⁻¹))).add
    (MomentumFlux.of_integrable (mul_integrable hm.bounded.value hPressure)))

end QG.Scalar.Fields
