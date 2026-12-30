import QG.Scalar.Geometry.ForwardRates.ForwardFourTensorMetricADM
import QG.Scalar.Geometry.Dirichlet.SpatialTT

/-! Orthogonal spatial TT projection of the commuted order-three ADM rows. -/

noncomputable section
open Set Metric MeasureTheory Matrix ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.RegularFlow


private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 950000 in
/-- The entrywise realizations give a uniform derivative bound for the
spatial TT projection, with its exact value throughout the comparison set. -/
theorem uniform_spatialTT_projection
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U : Set E} {S : ι → Set E} {X : ι → E → Metric3}
    (hU : UniqueDiffOn ℝ U)
    (h : ∀ p q, HasUniformLpRepresentative n U S 2 (fun t z x => X t z x p q)) :
    ∃ F : ι → E → TensorL2, UniformFrechetBounds n U F ∧
      ∀ t z, z ∈ S t → ∃ hX : ∀ p q, MemLp (fun x => X t z x p q) 2 volume,
        F t z = spatialTT.starProjection (spatialTensorL2 (X t z) hX) := by
  choose f hf hRep using h
  let v (t : ι) (z : E) (ij : Axis × Axis) : SpatialL2 := f ij.1 ij.2 t z
  let J := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => SpatialL2)).symm.toContinuousLinearMap
  let F (t : ι) (z : E) := spatialTT.starProjection (J (v t z))
  refine ⟨F, ?_, fun t z hz => ?_⟩
  · have hV : UniformFrechetBounds n U v :=
      UniformFrechetBounds.pi (fun ij => hf ij.1 ij.2) hU
    exact hV.clm hU (spatialTT.starProjection ∘L J)
  · let hX (p q : Axis) := (Lp.memLp (f p q t z)).ae_eq (hRep p q t z hz)
    refine ⟨hX, congrArg spatialTT.starProjection ?_⟩
    ext ⟨p,q⟩ : 1
    apply Lp.ext
    exact (hRep p q t z hz).trans (spatialTensorL2_ae hX p q).symm

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

/-- The order-four parameter ball supplies the commuted tensor
configuration-gradient ADM rows after the physical TT projection and
the literal energy normalization on the Schwartz comparison set. -/
theorem continuation_phaseFour_projectedMetricADM_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 =
      coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (n : ℕ) (r : ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hDet : ∀ t z, z ∈ S t → ∀ x,
      m ≤ (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ∧
      (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ≤ M)
    (k : Axis) (l : List Axis) (hl : l.length ≤ 3) :
    let X (t : K) (z : StrongPhaseFourParameter) (x : Space3) : Mat3 := Matrix.of fun p q =>
      units.kappa⁻¹ * spatialDerivative (partialD (fun y =>
        (Hamiltonian.generator units (Energy.data (Y t z))
          (Energy.potentials (phaseFourAuxiliary (A.a t) z))
          (1 + (phaseFourAuxiliary (A.a t) z).2.1) (phaseFourAuxiliary (A.a t) z).2.2 y).metric p q) k) l x
    ∃ F : K → StrongPhaseFourParameter → TensorL2,
      UniformFrechetBounds n (ball 0 r) F ∧
      ∀ t z, z ∈ S t → ∃ hX : ∀ p q, MemLp (fun x => X t z x p q) 2 volume,
        F t z = spatialTT.starProjection (spatialTensorL2 (X t z) hX) := by
  intro X
  let _ : Fact (UniqueDiffOn ℝ (ball (0 : StrongPhaseFourParameter) r)) :=
    ⟨isOpen_ball.uniqueDiffOn⟩
  apply uniform_spatialTT_projection isOpen_ball.uniqueDiffOn
  intro p q
  exact (continuation_phaseFour_metricADM_uniform A hK hy he hb n r hm hM hDet p q k l hl
    |>.const_smul units.kappa⁻¹).congr_on (fun _ _ _ => rfl)

end QG.Scalar.Geometry.Dirichlet
