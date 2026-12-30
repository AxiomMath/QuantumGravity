import QG.Scalar.Fields.Peierls.WaitGaugeOffshell
import QG.Scalar.Fields.Peierls.WaitGaugePullbackTangent
import QG.Scalar.Fields.Peierls.WaitEulerParameterJets

/-! The Euler source is unchanged by the infinitesimal coordinate correction. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

private abbrev Param := ℝ × Four

private theorem parameter_hasDerivAt_moving_point {F : Param → ℝ} {p : Four} {d : ℝ}
    (X : Four → Four) (hF : DifferentiableAt ℝ F (0,p))
    (hbase : ∀ᶠ q in 𝓝 p, F (0,q) = 0)
    (hd : HasDerivAt (fun s => F (s,p)) d 0) :
    HasDerivAt (fun s => F (s, affineGaugeMap X s p)) d 0 := by
  let L := fderiv ℝ F (0,p)
  have hfix : HasDerivAt (fun s => F (s,p)) (L (1,0)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 p))
  have hspace : HasFDerivAt (fun q => F (0,q)) (L.comp (ContinuousLinearMap.inr ℝ ℝ Four)) p :=
    hF.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) p)
  have hz : HasFDerivAt (fun q => F (0,q)) (0 : Four →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hbase
  have hsp := congrArg (fun D : Four →L[ℝ] ℝ => D (X p)) (hspace.unique hz)
  change L (0, X p) = 0 at hsp
  have hsum : ((1 : ℝ),X p) = ((1,0) : Param) + ((0,X p) : Param) := by simp
  have hder : L (1, X p) = d := by rw [hsum, map_add, hfix.unique hd, hsp, add_zero]
  have hpath := (hasDerivAt_id' (0 : ℝ)).prodMk (affineGaugeMap_hasDerivAt X p)
  have heq : ((0 : ℝ),p) = ((0 : ℝ), affineGaugeMap X 0 p) := by simp
  rw [← hder]
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath heq

private theorem tensorMul_hasDerivAt {A B : ℝ → Tensor} {D E : Tensor}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) 0)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0) (i j : Index) :
    HasDerivAt (fun s => (A s * B s) i j) ((D * B 0 + A 0 * E) i j) 0 := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

private theorem tensorEval_hasDerivAt {F : ℝ → Tensor × ℝ} {D : Tensor × ℝ}
    (h : HasDerivAt F D 0) (i j : Index) : HasDerivAt (fun s => (F s).1 i j) (D.1 i j) 0 := by
  let e : Tensor →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (e.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Tensor ℝ)).hasFDerivAt.comp_hasDerivAt 0 h

private theorem scalarEval_hasDerivAt {F : ℝ → Tensor × ℝ} {D : Tensor × ℝ}
    (h : HasDerivAt F D 0) : HasDerivAt (fun s => (F s).2) D.2 0 :=
  (ContinuousLinearMap.snd ℝ Tensor ℝ).hasFDerivAt.comp_hasDerivAt 0 h

/-- On-shell backgrounds eliminate the derivative terms from the moved
observation point and from the two Jacobian inverse factors. -/
theorem hasDerivAt_pulled_affine_Euler {c : Constants} {g : Metric4} {φ : Function4}
    {V : Source} {X : Four → Four} {p : Four} {D : Tensor × ℝ}
    (hX : DifferentiableAt ℝ X p)
    (hbase : ∀ᶠ q in 𝓝 p, fieldEq c g φ q = 0)
    (h : HasDerivAt (fun s => fieldEq c (affineMetric g V.1 s) (affineScalar φ V.2 s) p) D 0)
    (hjointM : ∀ i j, DifferentiableAt ℝ
      (fun z : Param => (fieldEq c (affineMetric g V.1 z.1) (affineScalar φ V.2 z.1) z.2).1 i j) (0,p))
    (hjointS : DifferentiableAt ℝ
      (fun z : Param => (fieldEq c (affineMetric g V.1 z.1) (affineScalar φ V.2 z.1) z.2).2) (0,p))
    (hnat : ∀ᶠ s in 𝓝 (0 : ℝ),
      let χ := affineGaugeMap X s
      let A := jacobian χ p
      let E := fieldEq c (affineMetric g V.1 s) (affineScalar φ V.2 s) (χ p)
      fieldEq c (pullMetric χ (affineMetric g V.1 s)) (affineScalar φ V.2 s ∘ χ) p =
        (A⁻¹ * E.1 * (Aᵀ)⁻¹, E.2)) :
    HasDerivAt (fun s => fieldEq c (pullMetric (affineGaugeMap X s) (affineMetric g V.1 s))
      (affineScalar φ V.2 s ∘ affineGaugeMap X s) p) D 0 := by
  let χ := affineGaugeMap X
  let J (s : ℝ) := jacobian (χ s) p
  let B := jacobian X p
  let E (s : ℝ) := fieldEq c (affineMetric g V.1 s) (affineScalar φ V.2 s) (χ s p)
  have hJ (s : ℝ) : J s = 1 + s • B := by
    ext i j
    exact jacobian_affineGaugeMap hX s i j
  have hJ₀ : J 0 = 1 := by simp only [hJ,zero_smul,add_zero]
  have hE₀ : E 0 = 0 := by
    simpa only [E,χ,affineGaugeMap_zero,affineMetric_zero,affineScalar_zero] using hbase.self_of_nhds
  have hJI (i j : Index) : HasDerivAt (fun s => (J s)⁻¹ i j) ((-raise 1 B) i j) 0 := by
    simp only [hJ]
    exact hasDerivAt_inverseMetric_entry 1 B (by simp) i j
  let C : Tensor := (-raise 1 B)ᵀ
  have hJI' (i j : Index) : HasDerivAt (fun s => ((J s)ᵀ)⁻¹ i j) (C i j) 0 := by
    simpa only [C, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply] using hJI j i
  have hEM (i j : Index) : HasDerivAt (fun s => (E s).1 i j) (D.1 i j) 0 :=
    parameter_hasDerivAt_moving_point X (hjointM i j) (hbase.mono fun q hq => by
      simp only [affineMetric_zero, affineScalar_zero, hq, Prod.fst_zero, Matrix.zero_apply])
      (tensorEval_hasDerivAt h i j)
  have hES : HasDerivAt (fun s => (E s).2) D.2 0 :=
    parameter_hasDerivAt_moving_point X hjointS (hbase.mono fun q hq => by
      simp only [affineMetric_zero, affineScalar_zero, hq, Prod.snd_zero]) (scalarEval_hasDerivAt h)
  have hfirst (i j : Index) : HasDerivAt (fun s => ((J s)⁻¹ * (E s).1) i j) (D.1 i j) 0 := by
    simpa only [hE₀, hJ₀, Prod.fst_zero, inv_one, Matrix.mul_zero, zero_add, Matrix.one_mul]
      using tensorMul_hasDerivAt hJI hEM i j
  have hfirst₀ : (J 0)⁻¹ * (E 0).1 = 0 := by rw [hE₀, Prod.fst_zero, Matrix.mul_zero]
  have ht (i j : Index) : HasDerivAt (fun s => ((J s)⁻¹ * (E s).1 * ((J s)ᵀ)⁻¹) i j) (D.1 i j) 0 := by
    have ht := tensorMul_hasDerivAt (D := D.1) (E := C) hfirst hJI' i j
    rwa [hfirst₀, Matrix.zero_mul, add_zero, hJ₀, Matrix.transpose_one, inv_one, Matrix.mul_one] at ht
  exact (((tensor_hasDerivAt_of_entries ht).prodMk hES).congr_of_eventuallyEq hnat)

/-- Transfer the pulled-family derivative to the affine family with the actual
Lie-restored direction, using the coordinate germs at parameter zero. -/
theorem hasDerivAt_Euler_of_gauge_parameter_agreement {c : Constants} {O : Set Param}
    (hO : IsOpen O) {A B : Param → Tensor} {F G : Param → ℝ}
    (hM : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hS : SameParameterTangent O F G) (hA : ∀ z ∈ O, (A z).det ≠ 0)
    (hB : ∀ z ∈ O, (B z).det ≠ 0) {p : Four} (hp : (0,p) ∈ O) {D : Tensor × ℝ}
    (h : HasDerivAt (fun s => fieldEq c (fun q => A (s,q)) (fun q => F (s,q)) p) D 0) :
    HasDerivAt (fun s => fieldEq c (fun q => B (s,q)) (fun q => G (s,q)) p) D 0 := by
  obtain ⟨hE,hφ⟩ := SameParameterTangent.euler_entries (c := c) hO hM hS hA hB
  have hm (i j : Index) : HasDerivAt
      (fun s => (fieldEq c (fun q => B (s,q)) (fun q => G (s,q)) p).1 i j) (D.1 i j) 0 := by
    obtain ⟨d,ha,hb⟩ := (hE i j).rate p hp
    exact (ha.unique (tensorEval_hasDerivAt h i j)) ▸ hb
  obtain ⟨d,ha,hb⟩ := hφ.rate p hp
  have hs : HasDerivAt (fun s => (fieldEq c (fun q => B (s,q)) (fun q => G (s,q)) p).2) D.2 0 :=
    (ha.unique (scalarEval_hasDerivAt h)) ▸ hb
  exact (tensor_hasDerivAt_of_entries hm).prodMk hs

end QG.Scalar.Fields
