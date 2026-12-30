import QG.Scalar.Fields.Peierls.PeierlsGaugeDualNorms
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives
import QG.Scalar.Geometry.Dirichlet.SpatialLpJets

/-! Absolute spatial integrability for the gauge pairing of square-integrable directions. -/

noncomputable section

open Matrix MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open private cutoffDot_memLp cutoffCurvature_memLp from QG.Scalar.Fields.Peierls.PeierlsGaugeDualNorms
open QG.Scalar.Geometry (SpatialLpJets)
open QG.Scalar.Geometry.Dirichlet
  (ScalarCompletion scalarValue scalarDerivativeBCF scalarDerivativeBCF_ae_L6 scalarDerivativeL2_of_smooth)

/-- Componentwise spatial L² of the canonical direction at one date. -/
structure CanonicalDirectionL2 (U : Space3 → Direction) : Prop where
  metric (i j : Axis) : MemLp (fun x => (U x).metric i j) 2 volume
  momentum (i j : Axis) : MemLp (fun x => (U x).momentum i j) 2 volume
  scalar : MemLp (fun x => (U x).phi) 2 volume
  scalarMomentum : MemLp (fun x => (U x).pi) 2 volume

theorem CanonicalDirectionL2.add {U V : Space3 → Direction}
    (hU : CanonicalDirectionL2 U) (hV : CanonicalDirectionL2 V) :
    CanonicalDirectionL2 (fun x => addCanonicalDirection (U x) (V x)) :=
  ⟨fun i j => (hU.metric i j).add (hV.metric i j),
    fun i j => (hU.momentum i j).add (hV.momentum i j),
    hU.scalar.add hV.scalar, hU.scalarMomentum.add hV.scalarMomentum⟩

theorem integrable_canonical_pairing_of_l2 {U V : Space3 → Direction}
    (hU : CanonicalDirectionL2 U) (hV : CanonicalDirectionL2 V) :
    Integrable (fun x => pairing (U x) (V x)) := by
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  exact memLp_one_iff_integrable.mp
    ((((cutoffDot_memLp hU.metric hV.momentum).sub
      (cutoffDot_memLp hU.momentum hV.metric)).add (hU.scalar.fun_mul hV.scalarMomentum)).sub
      (hU.scalarMomentum.fun_mul hV.scalar))

/-- The full lapse stress has L² entries under the metric and multiplier
jet assumptions of the strong slice. -/
theorem gaugeStress_memLp_two
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {m : Function3}
    (hB : ∀ i j, MemLp (fun x => (z.metric c p x)⁻¹ i j) ⊤ volume)
    (hv : MemLp (fun x => Real.sqrt (z.metric c p x).det) ⊤ volume)
    (hΓ : ∀ k i j, MemLp (fun x => gamma3 (z.metric c p) x k i j) ⊤ volume)
    (hRic : ∀ i j, MemLp (fun x => ricci3 (z.metric c p) x i j) 2 volume)
    (hScal : MemLp (scalar3 (z.metric c p)) 2 volume)
    (hPressure : ∀ i j, MemLp (fun x => pressure c.gamma (z.metric c p x) (z.momentum c p x)
      (z.pi x) (fun k => partialD z.phi k x) i j) 2 volume)
    (hm : MemLp m ⊤ volume) (hmd : ∀ i, MemLp (partialD m i) 2 volume)
    (hmdd : ∀ i j, MemLp (partialD (partialD m j) i) 2 volume) (i j : Axis) :
    MemLp (fun x => QG.Geometry.Hamiltonian.stress c z p m x i j) 2 volume := by
  let h := z.metric c p
  have hH (i j : Axis) : MemLp (fun x => CurvatureChange.hessian h m x i j) 2 volume := by
    simp only [CurvatureChange.hessian, covHess, Matrix.of_apply]
    exact (hmdd i j).sub (memLp_finsetSum _ fun k _ => (hΓ k i j).fun_mul (hmd k))
  have hCurv := cutoffCurvature_memLp (c := c) hB hv hH i j
  have hRaised : MemLp (fun x => raised (h x)⁻¹ (Matrix.of (ricci3 h x)) i j) 2 volume := by
    simp only [raised, Matrix.of_apply]
    refine memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ => ?_
    have hh : MemLp (fun x => (h x)⁻¹ i k * (h x)⁻¹ j l) ⊤ volume :=
      (hB i k).fun_mul (hB j l)
    exact hh.fun_mul (hRic k l)
  have hR : MemLp (fun x =>
      (Real.sqrt (h x).det / c.gamma) *
        (m x * (raised (h x)⁻¹ (Matrix.of (ricci3 h x)) i j -
          scalar3 h x / 2 * (h x)⁻¹ i j))) 2 volume := by
    simp only [div_eq_mul_inv]
    have hs : MemLp (fun x => (scalar3 h x * (2 : ℝ)⁻¹) * (h x)⁻¹ i j) 2 volume :=
      (hScal.mul_const (2 : ℝ)⁻¹).fun_mul (hB i j)
    have hr : MemLp (fun x => m x * (raised (h x)⁻¹ (Matrix.of (ricci3 h x)) i j -
        (scalar3 h x * (2 : ℝ)⁻¹) * (h x)⁻¹ i j)) 2 volume :=
      hm.fun_mul (hRaised.sub hs)
    exact (hv.mul_const c.gamma⁻¹).fun_mul hr
  have he (x : Space3) : QG.Geometry.Hamiltonian.stress c z p m x i j =
      (Real.sqrt (h x).det / c.gamma) *
        (m x * (raised (h x)⁻¹ (Matrix.of (ricci3 h x)) i j -
          scalar3 h x / 2 * (h x)⁻¹ i j)) +
      cutoffCurvatureTerm c h (CurvatureChange.hessian h m x) x i j +
      m x * pressure c.gamma (h x) (z.momentum c p x) (z.pi x)
        (fun k => partialD z.phi k x) i j := by
    simp only [QG.Geometry.Hamiltonian.stress, h, CurvatureChange.load, cutoffCurvatureTerm,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [he]
  exact (hR.add hCurv).add (hm.fun_mul (hPressure i j))

/-- A gauge generator belongs to spatial L² when the individual transport,
stress, and scalar flux jets obey the indicated strong slice estimates. -/
theorem gaugeGenerator_directionL2
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {m : Function3} {Y : Vector3}
    (hm : MemLp m ⊤ volume) (hY : ∀ i, MemLp (Y i) ⊤ volume)
    (hYd : ∀ i j, MemLp (partialD (Y i) j) 2 volume)
    (hh : ∀ i j, MemLp (fun x => z.metric c p x i j) ⊤ volume)
    (hhd : ∀ k i j, MemLp (entryD (z.metric c p) k i j) 2 volume)
    (hP : ∀ i j, MemLp (fun x => z.momentum c p x i j) ⊤ volume)
    (hPd : ∀ k i j, MemLp (entryD (z.momentum c p) k i j) 2 volume)
    (hV : MemLp (fun x => (Real.sqrt (z.metric c p x).det)⁻¹) ⊤ volume)
    (hφd : ∀ i, MemLp (partialD z.phi i) 2 volume) (hπ : MemLp z.pi 2 volume)
    (hSpeed : ∀ i j, MemLp (fun x => speed c.gamma (z.metric c p x) (z.momentum c p x) i j) 2 volume)
    (hStress : ∀ i j, MemLp (fun x => QG.Geometry.Hamiltonian.stress c z p m x i j) 2 volume)
    (hFlux : ∀ i, MemLp (partialD (scalarFlow (z.metric c p) z m Y i) i) 2 volume) :
    CanonicalDirectionL2 (generator c z p m Y) := by
  constructor
  · intro i j
    simp only [generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      metricLie, lieMetric, Matrix.of_apply]
    exact (hm.fun_mul (hSpeed i j)).add (memLp_finsetSum _ fun k _ =>
      (((hY k).fun_mul (hhd k i j)).add ((hh k j).fun_mul (hYd k i))).add
        ((hh i k).fun_mul (hYd k j)))
  · intro i j
    simp only [generator, Matrix.sub_apply, momentumLie, Matrix.of_apply]
    exact (memLp_finsetSum _ fun k _ =>
      ((((hY k).fun_mul (hPd k i j)).add ((hYd k k).fun_mul (hP i j))).sub
        ((hP k j).fun_mul (hYd i k))).sub ((hP i k).fun_mul (hYd j k))).sub (hStress i j)
  · simp only [generator, div_eq_mul_inv]
    have hπV : MemLp (fun x => z.pi x * (Real.sqrt (z.metric c p x).det)⁻¹) 2 volume :=
      hπ.fun_mul hV
    have hx : MemLp (fun x => m x * (z.pi x * (Real.sqrt (z.metric c p x).det)⁻¹)) 2 volume :=
      hm.fun_mul hπV
    exact hx.add (memLp_finsetSum _ fun i _ => (hY i).fun_mul (hφd i))
  · simp only [generator, divergence]
    exact memLp_finsetSum _ fun i _ => hFlux i

/-- A smooth strong multiplier representative supplies its actual classical
first and second derivatives in L², its bounded value, and its L⁶ value. -/
theorem gaugeScalarMultiplier_norms (u : ScalarCompletion 2)
    (hu : ∀ n : ℕ, ContDiff ℝ n (fun x => scalarValue x u)) :
    let f : Function3 := fun x => scalarValue x u
    MemLp f ⊤ volume ∧ MemLp f 6 volume ∧
      (∀ i, MemLp (partialD f i) 2 volume) ∧
      ∀ i j, MemLp (partialD (partialD f j) i) 2 volume := by
  let b := scalarDerivativeBCF [] (by simp) u
  have hb : MemLp (⇑b : Function3) ⊤ volume :=
    memLp_top_of_bound b.continuous.aestronglyMeasurable ‖b‖ (.of_forall b.norm_coe_le_norm)
  have hl : MemLp (⇑b : Function3) 6 volume :=
    (memLp_congr_ae (scalarDerivativeBCF_ae_L6 [] (by simp) u).symm).mp (Lp.memLp _)
  refine ⟨hb, hl, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_congr_ae (scalarDerivativeL2_of_smooth u hu [i] (by simp) (by simp))).mp
      (Lp.memLp _)
  · exact (memLp_congr_ae (scalarDerivativeL2_of_smooth u hu [i,j] (by simp) (by simp))).mp
      (Lp.memLp _)

/-- The scalar-current contribution and its differentiated slots are literal
L² functions on the same strong slice. -/
theorem gaugeScalarFlow_spatialL2
    {h : Metric3} {z : QG.Geometry.Fields} {m : Function3} {Y : Vector3}
    (hm : SpatialLpJets ⊤ 1 m) (hY : ∀ i, SpatialLpJets ⊤ 1 (Y i))
    (hD : ∀ i j, SpatialLpJets ⊤ 1 (fun x => densInv h x i j))
    (hφ : ∀ j, SpatialLpJets 2 1 (partialD z.phi j))
    (hπ : SpatialLpJets 2 1 z.pi) (i : Axis) :
    SpatialLpJets 2 1 (scalarFlow h z m Y i) :=
  (hm.mulLeft (.sum Finset.univ fun j _ => (hD i j).mulLeft (hφ j))).add ((hY i).mulLeft hπ)

/-- The algebraic normal metric speed inherits the spatial L² of momentum. -/
theorem gaugeSpeed_memLp_two {c : Constants} {h P : Metric3}
    (hH : ∀ i j, MemLp (fun x => h x i j) ⊤ volume)
    (hP : ∀ i j, MemLp (fun x => P x i j) 2 volume)
    (hv : MemLp (fun x => (Real.sqrt (h x).det)⁻¹) ⊤ volume) (i j : Axis) :
    MemLp (fun x => speed c.gamma (h x) (P x) i j) 2 volume := by
  have hPHP : MemLp (fun x => (h x * P x * h x) i j) 2 volume := by
    simp only [Matrix.mul_apply]
    refine memLp_finsetSum _ fun k _ => ?_
    have he : MemLp (fun x => ∑ l, h x i l * P x l k) 2 volume :=
      memLp_finsetSum _ fun l _ => (hH i l).fun_mul (hP l k)
    exact he.fun_mul (hH k j)
  have hdot : MemLp (fun x => dot3 (h x) (P x)) 2 volume := cutoffDot_memLp hH hP
  have htrace : MemLp (fun x => dot3 (h x) (P x) * (2 : ℝ)⁻¹ * h x i j) 2 volume :=
    (hdot.mul_const (2 : ℝ)⁻¹).fun_mul (hH i j)
  simp only [speed, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv]
  exact (hv.const_mul (2 * c.gamma)).fun_mul (hPHP.sub htrace)

end QG.Scalar.Fields
