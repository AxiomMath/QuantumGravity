import QG.Scalar.Geometry.Dirichlet.FieldMargins
import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Dirichlet.HamiltonianJet
import QG.Scalar.Geometry.Dirichlet.PerturbAffine
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Dirichlet.FreeTransverse
import QG.Canonical.CarrierLabels

/-! The free-data and auxiliary ray reconstructed from the canonical
metric, momentum and scalar velocities. -/

noncomputable section
open Filter Set Matrix
open scoped Topology ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

private theorem freeData_affine_amp' {y v : Amp} (hy : X 2 y) (hv : X 2 v) (t : ℝ) :
    Energy.data (y + t • v) =
      ⟨fun i j => (Energy.data y).q i j + t • (Energy.data v).q i j,
        (Energy.data y).phi + t • (Energy.data v).phi,
        fun i j => (Energy.data y).p i j + t • (Energy.data v).p i j,
        (Energy.data y).pi + t • (Energy.data v).pi⟩ := by
  have hs : X 2 (y + t • v) := x_add hy (x_smul t hv)
  have hq (i : Component) : position (y + t • v) i = position y i + t • position v i := by
    funext x
    rw [← positionEvaluation_eq le_rfl hs, coordinates_add hy (x_smul t hv),
      coordinates_smul t hv, map_add, map_smul, positionEvaluation_eq le_rfl hy,
      positionEvaluation_eq le_rfl hv]
    rfl
  have hp (i : Component) : velocity (y + t • v) i = velocity y i + t • velocity v i := by
    funext x
    rw [← velocityEvaluation_eq le_rfl hs, coordinates_add hy (x_smul t hv),
      coordinates_smul t hv, map_add, map_smul, velocityEvaluation_eq le_rfl hy,
      velocityEvaluation_eq le_rfl hv]
    rfl
  simp only [Energy.data, hq, hp]

/-- The actual auxiliary representatives preserve affine rays in the strong chart. -/
theorem realizeAux_affine (a b : Auxiliary 2) (t : ℝ) :
    realizeAux (a + t • b) = realizeAux a + t • realizeAux b := by
  have h (i : AuxiliarySlot) : auxiliarySlot (realizeAux (a + t • b)) i =
      auxiliarySlot (realizeAux a) i + t • auxiliarySlot (realizeAux b) i := by
    simp only [auxiliarySlot_realizeAux, map_add, map_smul]
    rfl
  exact Prod.ext (Prod.ext (h (false,none)) (funext fun i => h (false,some i)))
    (Prod.ext (h (true,none)) (funext fun i => h (true,some i)))

/-- Every strong auxiliary slot has a `C¹` representative. -/
theorem realizeAux_contDiff_one (a : Auxiliary 2) :
    ∀ f ∈ auxFields (realizeAux a), ContDiff ℝ 1 f := by
  intro f hf
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  rw [auxiliarySlot_realizeAux]
  exact scalarDerivativeBCF_contDiff _

def candidateRayData (y v : Amp) (t : ℝ) : Fields := Energy.data (y + t • v)

def candidateRayPotentials (a b : Auxiliary 2) (t : ℝ) : Potentials :=
  Energy.potentials (realizeAux (a + t • b))

def candidateRayMetricRate (c : Constants) (v : Amp) (b : Auxiliary 2) (x : Space3) : Mat3 :=
  Matrix.of fun i j => (realizeAux b).1.1 x * kr i j + c.kappa * (Energy.data v).q i j x

def candidateRayMomentumRate (c : Constants) (v : Amp) (b : Auxiliary 2) (x : Space3) : Mat3 :=
  Matrix.of fun i j => (Energy.data v).p i j x / c.kappa + longitudinal (realizeAux b).1.2 i j x

theorem candidateRay_metric_affine {c : Constants} {y v : Amp} (hy : X 2 y) (hv : X 2 v)
    (a b : Auxiliary 2) (t : ℝ) (x : Space3) :
    (candidateRayData y v t).metric c (candidateRayPotentials a b t) x =
      (Energy.data y).metric c (Energy.potentials (realizeAux a)) x +
        t • candidateRayMetricRate c v b x := by
  unfold candidateRayData candidateRayPotentials
  rw [realizeAux_affine, freeData_affine_amp' hy hv]
  ext i j
  simp only [Fields.metric, Energy.potentials, candidateRayMetricRate, Matrix.of_apply,
    Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply]
  ring

theorem candidateRay_momentum_affine {c : Constants} {y v : Amp} (hy : X 2 y) (hv : X 2 v)
    {a b : Auxiliary 2} (R : Energy.RegularPoint c y (realizeAux a))
    (ha : ∀ f ∈ auxFields (realizeAux a), ContDiff ℝ 1 f)
    (hb : ∀ f ∈ auxFields (realizeAux b), ContDiff ℝ 1 f) (t : ℝ) (x : Space3) :
    (candidateRayData y v t).momentum c (candidateRayPotentials a b t) x =
      (Energy.data y).momentum c (Energy.potentials (realizeAux a)) x +
        t • candidateRayMomentumRate c v b x := by
  let z := Energy.data y
  let p := Energy.potentials (realizeAux a)
  let w := Energy.data v
  let q := Energy.potentials (realizeAux (a + t • b))
  have he : (candidateRayData y v t).momentum c q x = z.momentum c q x +
      t • Matrix.of (fun i j => w.p i j x / c.kappa) := by
    unfold candidateRayData
    rw [freeData_affine_amp' hy hv]
    ext i j
    simp only [Fields.momentum, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, w]
    ring
  have h := congrArg DensityRates.momentum (densityRates_affine c z (realizeAux a) (realizeAux b) t x
    (fun f hf => (ha f hf).differentiable one_ne_zero x)
    (fun f hf => (hb f hf).differentiable one_ne_zero x)
    (fun i j => (R.metric i j).differentiable (by decide) x))
  change z.momentum c (Energy.potentials (realizeAux a + t • realizeAux b)) x =
    z.momentum c p x + t • (densityRatesDirection (realizeAux b) x).momentum at h
  rw [← realizeAux_affine] at h
  change (candidateRayData y v t).momentum c q x = _
  rw [he, h]
  ext i j
  simp only [candidateRayMomentumRate, densityRatesDirection, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, z, p, w]
  ring

theorem candidateRay_scalar_affine {y v : Amp} (hy : X 2 y) (hv : X 2 v) (t : ℝ) :
    (candidateRayData y v t).phi = (Energy.data y).phi + t • (Energy.data v).phi ∧
      (candidateRayData y v t).pi = (Energy.data y).pi + t • (Energy.data v).pi := by
  rw [candidateRayData, freeData_affine_amp' hy hv]
  exact ⟨rfl,rfl⟩

private theorem affine_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

/-- The actual coordinate and auxiliary ray has the prescribed strong velocity. -/
theorem candidateRay_coordinate_deriv {y v : Amp} (hy : X 2 y) (hv : X 2 v)
    (a b : Auxiliary 2) :
    HasDerivAt (fun t : ℝ => ((coordinates 2 (y + t • v),a + t • b) : FieldInput))
      (coordinates 2 v,b) 0 := by
  have he (t : ℝ) : ((coordinates 2 (y + t • v),a + t • b) : FieldInput) =
      (coordinates 2 y,a) + t • (coordinates 2 v,b) := by
    rw [coordinates_add hy (x_smul t hv), coordinates_smul t hv]
    rfl
  exact (affine_derivative (E := FieldInput) (coordinates 2 y,a) (coordinates 2 v,b)).congr_of_eventuallyEq
    (.of_forall he)


def candidateRayVelocity (c : Constants) (v : Amp) (b : Auxiliary 2) (x : Space3) : Direction :=
  ⟨candidateRayMetricRate c v b x, candidateRayMomentumRate c v b x,
    (Energy.data v).phi x, (Energy.data v).pi x⟩

/-- Every canonical derivative of the represented ray is the prescribed
metric, momentum or scalar coefficient of that ray. -/
theorem candidateRay_direction {c : Constants} {y v : Amp} (hy : X 2 y) (hv : X 2 v)
    {a b : Auxiliary 2} (R : Energy.RegularPoint c y (realizeAux a))
    (ha : ∀ f ∈ auxFields (realizeAux a), ContDiff ℝ 1 f)
    (hb : ∀ f ∈ auxFields (realizeAux b), ContDiff ℝ 1 f) (x : Space3) :
    direction c (candidateRayData y v) (candidateRayPotentials a b) x = candidateRayVelocity c v b x := by
  unfold direction candidateRayVelocity
  congr 1
  · ext i j
    change deriv (fun t => (candidateRayData y v t).metric c (candidateRayPotentials a b t) x i j) 0 =
      candidateRayMetricRate c v b x i j
    simp_rw [candidateRay_metric_affine hy hv a b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · ext i j
    change deriv (fun t => (candidateRayData y v t).momentum c (candidateRayPotentials a b t) x i j) 0 =
      candidateRayMomentumRate c v b x i j
    simp_rw [candidateRay_momentum_affine hy hv R ha hb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · simp_rw [(candidateRay_scalar_affine hy hv _).1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · simp_rw [(candidateRay_scalar_affine hy hv _).2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv

/-- Joint regularity comes from the two complete canonical tensors. In
particular, the longitudinal vector slot need only be `C¹` for this step. -/
theorem candidateRay_family {c : Constants} {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    {a b : Auxiliary 2} (R : Energy.RegularPoint c y (realizeAux a))
    (ha : ∀ f ∈ auxFields (realizeAux a), ContDiff ℝ 1 f)
    (hb : ∀ f ∈ auxFields (realizeAux b), ContDiff ℝ 1 f)
    (hG : MatSmooth 2 (candidateRayMetricRate c v b))
    (hP : MatSmooth 1 (candidateRayMomentumRate c v b)) :
    HamiltonianFamily c (candidateRayData y v) (candidateRayPotentials a b) := by
  constructor
  · intro i j
    simp_rw [candidateRay_metric_affine (hy 2) (hv 2) a b, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact ((R.metric i j).comp contDiff_snd).add (contDiff_fst.mul ((hG i j).comp contDiff_snd))
  · intro i j
    simp_rw [candidateRay_momentum_affine (hy 2) (hv 2) R ha hb, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact ((R.momentum i j).comp contDiff_snd).add (contDiff_fst.mul ((hP i j).comp contDiff_snd))
  · simp_rw [(candidateRay_scalar_affine (hy 2) (hv 2) _).1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Energy.position_smooth hy sc).comp contDiff_snd).add
      (contDiff_fst.mul ((Energy.position_smooth hv sc).comp contDiff_snd))
  · simp_rw [(candidateRay_scalar_affine (hy 2) (hv 2) _).2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Energy.velocity_smooth hy sc).comp contDiff_snd).add
      (contDiff_fst.mul ((Energy.velocity_smooth hv sc).comp contDiff_snd))

/-- The auxiliary representatives in a ray remain `C¹` componentwise. -/
theorem candidateRay_aux_regular {a b : Auxiliary 2}
    (ha : ∀ f ∈ auxFields (realizeAux a), ContDiff ℝ 1 f)
    (hb : ∀ f ∈ auxFields (realizeAux b), ContDiff ℝ 1 f) (t : ℝ) :
    ∀ f ∈ auxFields (realizeAux (a + t • b)), ContDiff ℝ 1 f := by
  intro f hf
  obtain ⟨i,rfl⟩ := mem_auxFields_iff.mp hf
  have he : auxiliarySlot (realizeAux (a+t • b)) i =
      auxiliarySlot (realizeAux a) i + t • auxiliarySlot (realizeAux b) i := by
    rw [realizeAux_affine]
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [he]
  exact (ha _ (auxiliarySlot_mem _ i)).add ((hb _ (auxiliarySlot_mem _ i)).const_smul t)

/-- Any strict strong size bound on the base point persists on an affine ray. -/
theorem candidateRay_eventually_small {y v : Amp} (hy : X 2 y) (hv : X 2 v)
    {a b : Auxiliary 2} {r : ℝ} (hsmall : xNorm 2 y + ‖a‖ < r) :
    ∀ᶠ t : ℝ in 𝓝 0, xNorm 2 (y + t • v) + ‖a + t • b‖ < r := by
  let bound := fun t : ℝ => xNorm 2 y + ‖a‖ + |t| * (xNorm 2 v + ‖b‖)
  have hc : Continuous bound := by unfold bound; fun_prop
  have h0 : bound 0 < r := by simpa [bound] using hsmall
  have hN : ∀ᶠ t : ℝ in 𝓝 0, bound t < r := (isOpen_lt hc continuous_const).mem_nhds h0
  refine hN.mono fun t ht => lt_of_le_of_lt ?_ ht
  have hY := xNorm_add_le hy (x_smul t hv)
  have hU := norm_add_le a (t • b)
  rw [xNorm_smul t hv] at hY
  rw [norm_smul, Real.norm_eq_abs] at hU
  dsimp only [bound]
  linarith only [hY,hU]

/-- The conformal velocity is the flat trace of the reconstructed metric velocity divided by three. -/
theorem candidateRay_conformal_rate_smooth {c : Constants} {v : Amp} (hv : SmoothEnergy v)
    {b : Auxiliary 2} (hG : MatSmooth 2 (candidateRayMetricRate c v b)) :
    ContDiff ℝ 2 (realizeAux b).1.1 := by
  have he : (realizeAux b).1.1 = fun x => (∑ i, candidateRayMetricRate c v b x i i) / 3 := by
    funext x
    simp only [candidateRayMetricRate, Matrix.of_apply, kr, ite_true, mul_one, Energy.data,
      Finset.sum_add_distrib, ← Finset.mul_sum, position_tt_trace hv x, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [he]
  exact (ContDiff.sum fun i _ => hG i i).div_const 3

/-- At small strong size, the canonical tensor decompositions supply the
regularity of the actual affine ray and the strong margins give positivity. -/
theorem candidateRay_regularPoint_radius (c : Constants) : ∃ r > 0,
    ∀ {y v : Amp}, SmoothEnergy y → SmoothEnergy v → ∀ {a b : Auxiliary 2},
    Energy.RegularPoint c y (realizeAux a) →
    (∀ f ∈ auxFields (realizeAux a), ContDiff ℝ 1 f) →
    (∀ f ∈ auxFields (realizeAux b), ContDiff ℝ 1 f) →
    MatSmooth 2 (candidateRayMetricRate c v b) → MatSmooth 1 (candidateRayMomentumRate c v b) →
    xNorm 2 y + ‖a‖ < r →
    ∀ᶠ t : ℝ in 𝓝 0, Energy.RegularPoint c (y + t • v) (realizeAux (a + t • b)) := by
  obtain ⟨r,hr,hmargin⟩ := realizeAux_stationary_margins c
  refine ⟨r,hr,fun {y v} hy hv {a b} R ha hb hG hP hsmall => ?_⟩
  filter_upwards [candidateRay_eventually_small (b := b) (hy 2) (hv 2) hsmall] with t ht
  have hS : SmoothEnergy (y + t • v) := fun n => x_add (hy n) (x_smul t (hv n))
  have hm := hmargin (y + t • v) (a + t • b) hS ht
  have hA : ∀ f ∈ auxFields (realizeAux (a + t • b)), ContDiff ℝ 1 f :=
    candidateRay_aux_regular ha hb t
  refine ⟨?_, fun x => (hm x).1, ?_, ?_, ?_, hA _ (auxiliarySlot_mem _ (true,none)),
    fun x => (hm x).2.1, fun i => hA _ (auxiliarySlot_mem _ (true,some i))⟩
  · intro i j
    change ContDiff ℝ 2 (fun x => (candidateRayData y v t).metric c (candidateRayPotentials a b t) x i j)
    simp_rw [candidateRay_metric_affine (hy 2) (hv 2) a b, Matrix.add_apply, Matrix.smul_apply]
    exact (R.metric i j).add ((hG i j).const_smul t)
  · intro i j
    change ContDiff ℝ 1 (fun x => (candidateRayData y v t).momentum c (candidateRayPotentials a b t) x i j)
    simp_rw [candidateRay_momentum_affine (hy 2) (hv 2) R ha hb, Matrix.add_apply, Matrix.smul_apply]
    exact (R.momentum i j).add ((hP i j).const_smul t)
  · intro x
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Fields.momentum, Energy.data, Energy.potentials, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hS j i).2, show kr j i = kr i j by simp [kr, eq_comm]]
    ring
  · rw [realizeAux_affine]
    exact R.u.add ((candidateRay_conformal_rate_smooth hv hG).const_smul t)

end QG.Scalar.Geometry.Dirichlet
