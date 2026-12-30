import QG.Scalar.Measurements.Survey.Apparatus.PilotRimShellFormula
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance

/-! Transport orthogonal covariance through uniqueness of the actual
canonical signed evolution. -/

noncomputable section
open Filter Set MeasureTheory Matrix
open scoped ComplexConjugate FourierTransform Topology
namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Scalar.Binding.PressureFillingGateCovariance
open private componentRotation_adjoint componentRotation_tt componentRotation_sc
  fibrePair fibrePair_mulVec componentRotation_columns
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private scaled_transform from QG.Canonical.EnergyLabels

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)

/-- The Cartesian orthogonal action on the original scalar and TT
momentum amplitudes, with simultaneous pullback of momentum. -/
def facePastRotateAmp (U : Rotation) (f : Amp) : Amp :=
  fun k => (componentRotation U).mulVec (f (U.symm k))

private theorem rotate_pair (U : Rotation) (f g : Amp) :
    pairAmp (facePastRotateAmp U f) (facePastRotateAmp U g) = pairAmp f g := by
  let A := componentRotation U
  have hA : A.conjTranspose * A = 1 := by
    ext i j
    simpa only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply]
      using componentRotation_columns U i j
  change (∫ k, fibrePair (A.mulVec (f (U.symm k))) (A.mulVec (g (U.symm k)))) = _
  have hPair (k : Space3) : fibrePair (A.mulVec (f (U.symm k))) (A.mulVec (g (U.symm k))) =
      fibrePair (f (U.symm k)) (g (U.symm k)) := by
    rw [fibrePair_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  simp_rw [hPair]
  exact U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding
    (fun k => fibrePair (f k) (g k))

private theorem rotate_amplitude (U : Rotation) {f : Amp} (hf : Amplitude f) :
    Amplitude (facePastRotateAmp U f) := by
  refine ⟨fun i => ?_,?_⟩
  · change MemLp (fun k => ∑ j, componentRotation U i j * f (U.symm k) j) 2 volume
    exact memLp_finsetSum Finset.univ
      (f := fun j k => componentRotation U i j * f (U.symm k) j) fun j _ =>
      ((hf.1 j).comp_measurePreserving U.symm.measurePreserving).const_mul _
  · filter_upwards [U.symm.measurePreserving.quasiMeasurePreserving.ae hf.2] with k hk
    simpa only [facePastRotateAmp,U.apply_symm_apply] using componentRotation_screen U hk

private theorem rotate_weight (U : Rotation) (m : ℕ) (f : Amp) :
    facePastRotateAmp U (xWeight m f) = xWeight m (facePastRotateAmp U f) := by
  funext k
  simp only [facePastRotateAmp,xWeight,weightedAmp,bracket,U.symm.norm_map, Matrix.mulVec_smul]

private theorem rotate_sub (U : Rotation) (f g : Amp) :
    facePastRotateAmp U (f-g) = facePastRotateAmp U f - facePastRotateAmp U g := by
  funext k
  exact Matrix.mulVec_sub _ _ _

private theorem rotate_smul (U : Rotation) (a : ℝ) (f : Amp) :
    facePastRotateAmp U (a • f) = a • facePastRotateAmp U f := by
  funext k
  exact Matrix.mulVec_smul (componentRotation U) a (f (U.symm k))

private theorem rotate_vectorField (U : Rotation) (f : Amp) :
    facePastRotateAmp U (vectorField f) = vectorField (facePastRotateAmp U f) := by
  funext k
  change (componentRotation U).mulVec ((-Complex.I * (‖U.symm k‖ : ℂ)) • f (U.symm k)) =
    (-Complex.I * (‖k‖ : ℂ)) • ((componentRotation U).mulVec (f (U.symm k)))
  rw [U.symm.norm_map,Matrix.mulVec_smul]

private theorem rotate_x (U : Rotation) {m : ℕ} {f : Amp} (hf : X m f) :
    X m (facePastRotateAmp U f) := by
  rw [X, ← rotate_weight]
  exact rotate_amplitude U hf

private theorem rotate_normAmp (U : Rotation) (f : Amp) :
    normAmp (facePastRotateAmp U f) = normAmp f := by
  simp only [normAmp,rotate_pair]

private theorem rotate_xNorm (U : Rotation) (m : ℕ) (f : Amp) :
    xNorm m (facePastRotateAmp U f) = xNorm m f := by
  simp only [xNorm, ← rotate_weight, rotate_normAmp]

private theorem rotate_ball (U : Rotation) {r : ℝ} {f : Amp} (hf : inBall r f) :
    inBall r (facePastRotateAmp U f) :=
  ⟨rotate_x U hf.1,by simpa only [rotate_xNorm] using hf.2⟩

private theorem rotate_ae (U : Rotation) {f g : Amp} (h : f =ᵐ[volume] g) :
    facePastRotateAmp U f =ᵐ[volume] facePastRotateAmp U g := by
  filter_upwards [U.symm.measurePreserving.quasiMeasurePreserving.ae h] with k hk
  exact congrArg (componentRotation U).mulVec hk

private theorem rotate_L2Limit {α : Type} {l : Filter α} (U : Rotation)
    {f : α → Amp} {g : Amp} (h : L2Limit l f g) :
    L2Limit l (fun t => facePastRotateAmp U (f t)) (facePastRotateAmp U g) := by
  refine ⟨rotate_amplitude U h.1,h.2.1.mono (fun _ => rotate_amplitude U),?_⟩
  simpa only [← rotate_sub,rotate_normAmp] using h.2.2

private theorem seed_scalar_fourier_radial {c : Constants}
    {χ : Test} (hχ : Completion χ) {p : Param} {z : Label}
    (hz : Seed c χ p z) {k k' : Space3} (hk : ‖k‖ = ‖k'‖) :
    energyData c z k sc = energyData c z k' sc := by
  have hπRad (x y : Space3) (hxy : ‖x‖ = ‖y‖) : z.2.2 x = z.2.2 y := by
    rw [hz.2.2 x, hz.2.2 y, hxy, hχ.1.2.2 x y hxy]
  let T := (SchwartzMap.postcompCLM Complex.ofRealCLM z.2.2 : Space3 → ℂ)
  have hT (x y : Space3) (hxy : ‖x‖ = ‖y‖) : 𝓕 T x = 𝓕 T y := by
    let V : Rotation := (ℝ ∙ (x - y))ᗮ.reflection
    have hV : V x = y := Submodule.reflection_sub hxy
    have hComp : T ∘ V = T := funext fun r => congrArg Complex.ofReal (hπRad _ _ (V.norm_map r))
    simpa only [hComp,hV] using Real.fourier_comp_linearIsometry V T x
  have hTransform : transform z.2.2 k = transform z.2.2 k' := by
    rw [scaled_transform,scaled_transform]
    congr 1
    exact hT _ _ (by rw [norm_smul,norm_smul,hk])
  have hZero (v : Space3) : transform (0 : Space3 → ℝ) v = 0 := by simp [transform]
  simp only [energyData,toEnergy,weightedAmp,Pi.smul_apply,amplitude,fourierSlice,sc,
    hz.1,hk,hTransform,Prod.snd_zero,FunLike.coe_zero,hZero,mul_zero,zero_add,Sum.elim_inr]

/-- The prescribed radial momentum seed is fixed by the Cartesian action
of every orthogonal isometry, including reflections. -/
theorem facePast_rotateAmp_seed {c : Constants} (U : Rotation)
    {χ : Test} (hχ : Completion χ) {p : Param} {z : Label} (hz : Seed c χ p z) :
    facePastRotateAmp U (energyData c z) =ᵐ[volume] energyData c z := by
  have hScalar := rimSeed_energy_scalar hz
  filter_upwards [hScalar,U.symm.measurePreserving.quasiMeasurePreserving.ae hScalar] with k hk hu
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change ((componentRotation U).mulVec (energyData c z (U.symm k))) (tt i j) =
      energyData c z k (tt i j)
    simp only [componentRotation_tt,hk,hu,mul_zero,Finset.sum_const_zero]
  · change ((componentRotation U).mulVec (energyData c z (U.symm k))) sc = energyData c z k sc
    rw [componentRotation_sc]
    exact seed_scalar_fourier_radial hχ hz (U.symm.norm_map k)

/-- Covariance of the canonical gradient on the reached singleton slices
suffices for covariance of the actual signed solution. -/
theorem facePast_seed_flow_orthogonal_of_gradient
    {c : Constants} {C : Chart c} (e : Canonical.Evolution C) (U : Rotation)
    {χ : Test} (hχ : Completion χ) {p : Param} {z : Label} (hz : Seed c χ p z)
    {d t : ℝ} (hd : d ∈ Ioc 0 e.small)
    (hsize : xNorm 6 (energyData c z) ≤ d) (ht : |t| ≤ e.time / d)
    (hGrad : ∀ s ∈ Icc (-(e.time / d)) (e.time / d),
      let w := e.flow (energyData c z) s
      e.grad (facePastRotateAmp U w) =ᵐ[volume] facePastRotateAmp U (e.grad w)) :
    facePastRotateAmp U (e.flow (energyData c z) t) =ᵐ[volume] e.flow (energyData c z) t := by
  let y := energyData c z
  let w := e.flow y
  have hE := e.evolution y d (CarrierLabels.smoothLabels c z) hsize hd
  have hS : solves e.radius e.grad y (fun s => facePastRotateAmp U (w s)) (e.time / d) := by
    refine ⟨(rotate_ae U hE.1.1).trans (facePast_rotateAmp_seed U hχ hz),?_⟩
    intro s hs
    obtain ⟨hb,hw,hlim⟩ := hE.1.2 s hs
    refine ⟨rotate_ball U hb,fun m => rotate_x U (hw m),fun m => ?_⟩
    have h := rotate_L2Limit U (hlim m)
    simp only [rotate_weight,rotate_smul,rotate_sub,rotate_vectorField] at h
    apply QG.Scalar.Fields.ScalarParity.l2Limit_congr h (Eventually.of_forall fun _ => EventuallyEq.rfl)
    filter_upwards [hGrad s hs] with k hk
    change e.grad (facePastRotateAmp U (w s)) k = facePastRotateAmp U (e.grad (w s)) k at hk
    exact congrArg (fun v : Fibre => bracket k ^ m • ((-Complex.I * (‖k‖ : ℂ)) • v)) hk.symm
  exact hE.2.1 _ hS t ht

end QG.Scalar.Laboratory
