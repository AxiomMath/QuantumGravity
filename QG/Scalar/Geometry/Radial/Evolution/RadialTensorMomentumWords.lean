import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumPhase
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection

/-! The physical order-zero momentum equation determines all of its
ordered spatial derivatives in the completed free phase. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Fields QG.Boson.Labels

open private physicalDerivativeSixLp velocityWeightSix_bound
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixFourier
open private realInverseAngular spectralMultiplier spectralMultiplier_ae spatialWeight_measurable weightedSpectrum_measurable
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private inverse_pair_entry from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private def momentumWordSpectrum (v : Phase) (l : List Axis) (hl : l.length ≤ 6)
    (c : Component) : FourierLp :=
  spectralMultiplier (weightedSpectrum_measurable 6
    (spatialWeight_measurable l measurable_const)) (velocityWeightSix_bound hl)
    (fourierSlot (-1) c v)

private theorem momentumWordSpectrum_cons (v : Phase) (i : Axis) (l : List Axis)
    (hl : (i :: l).length ≤ 6) (c : Component) :
    ⇑(momentumWordSpectrum v (i :: l) hl c) =ᵐ[volume]
      derivWeight i (momentumWordSpectrum v l (Nat.le_of_succ_le hl) c) := by
  filter_upwards [spectralMultiplier_ae (weightedSpectrum_measurable 6
      (spatialWeight_measurable (i :: l) measurable_const)) (velocityWeightSix_bound hl)
      (fourierSlot (-1) c v),
    spectralMultiplier_ae (weightedSpectrum_measurable 6
      (spatialWeight_measurable l measurable_const))
      (velocityWeightSix_bound (Nat.le_of_succ_le hl)) (fourierSlot (-1) c v)] with k hs ht
  rw [show momentumWordSpectrum v (i :: l) hl c k = _ from hs]
  change energyFourierWeight 6 (spatialWeight (i :: l) velocityFourierWeight) k *
      fourierSlot (-1) c v k = ((k i : ℂ) * Complex.I) *
      momentumWordSpectrum v l (Nat.le_of_succ_le hl) c k
  rw [show momentumWordSpectrum v l (Nat.le_of_succ_le hl) c k = _ from ht]
  let z := spatialWeight l velocityFourierWeight k
  let u : ℂ := fourierSlot (-1) c v k
  let b : ℝ := (ScalarModel.bracket k ^ 6)⁻¹
  let d : ℂ := (k i : ℂ) * Complex.I
  change (b • (d * z)) * u = d * ((b • z) * u)
  simp only [Complex.real_smul]
  ring

private theorem spatial_word_frequency {m : ℕ} {f : Function3} (H : SpatialLpJets 2 m f)
    (l : List Axis) (hl : l.length ≤ m) :
    ⇑(angularFourierL2 ((H.mem l hl).toLp (spatialDerivative f l))) =ᵐ[volume]
      spatialWeight l (angularFourierL2 (H.value.toLp f)) := by
  induction l with
  | nil => exact .of_forall fun _ => rfl
  | cons i l ih =>
    let S : SpatialLpJets 2 1 (spatialDerivative f l) :=
      ⟨spatial_smooth H.smooth l, fun w hw => by
        simpa only [spatialDerivative, List.foldr_append] using
          H.mem (w ++ l) (by simp only [List.length_append, List.length_cons] at *; omega)⟩
    filter_upwards [angularFourierL2_partialD S i, ih (Nat.le_of_succ_le hl)] with k hd hw
    change angularFourierL2 ((S.diff i).value.toLp _) k = _
    change angularFourierL2 (S.value.toLp _) k = _ at hw
    rw [hd, hw]
    simp [spatialWeight, derivWeight, mul_comm Complex.I]

private theorem screen_mul_weight (k : Space3) (i : Axis) (f : Amp) :
    radialMeshFibreProjection k (fun c => derivWeight i (fun z => f z c) k) =
      fun c => derivWeight i (fun z => radialMeshFibreProjection z (f z) c) k := by
  funext c
  simp only [radialMeshFibreProjection, derivWeight, Finset.mul_sum, mul_assoc]

/-- The angular inverse of multiplication by (ik_i) is the weak
derivative of the inverse field in spatial Lebesgue L². -/
private theorem radial_inverseAngular_weakDerivative {f : Space3 → ℂ} (a : Axis)
    (hf : MemLp f 2 volume) (hd : MemLp (derivWeight a f) 2 volume) (g : Test) :
    ⟪scalarL2 g, realInverseAngular (hd.toLp (derivWeight a f))⟫_ℝ =
      -⟪scalarL2 (testD a g), realInverseAngular (hf.toLp f)⟫_ℝ := by
  change ⟪g.toLp 2 volume, realInverseAngular (hd.toLp (derivWeight a f))⟫_ℝ =
    -⟪(testD a g).toLp 2 volume, realInverseAngular (hf.toLp f)⟫_ℝ
  rw [inverse_pair_entry _ _ (angularFourierL2_schwartz g),
    inverse_pair_entry _ _ (angularFourierL2_schwartz (testD a g)),
    ← Complex.neg_re, ← integral_neg]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change conj (transformSchwartz g k) * derivWeight a f k =
    -(conj (transformSchwartz (testD a g) k) * f k)
  rw [show transformSchwartz (testD a g) k =
    Complex.I * (k a : ℂ) * transformSchwartz g k from transformSchwartz_lineDeriv g k a]
  simp only [derivWeight, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem inverseAngular_weakDerivative_of_ae {f df : FourierLp} (i : Axis)
    (h : ⇑df =ᵐ[volume] derivWeight i f) (q : Test) :
    ⟪scalarL2 q, realInverseAngular df⟫_ℝ =
      -⟪scalarL2 (testD i q), realInverseAngular f⟫_ℝ := by
  let hf := Lp.memLp f
  let hd := (Lp.memLp df).ae_eq h
  have hF : f = hf.toLp f := Lp.ext hf.coeFn_toLp.symm
  have hD : df = hd.toLp (derivWeight i f) := Lp.ext (h.trans hd.coeFn_toLp.symm)
  rw [hD]
  exact (radial_inverseAngular_weakDerivative i hf hd q).trans
    (congrArg (fun w => -⟪scalarL2 (testD i q), realInverseAngular w⟫_ℝ) hF.symm)

/-- A phase vector whose order-zero tensor momentum is the projection
of a smooth native field has the projected ordered native words in all
of its physical tensor momentum slots through order six. -/
theorem radial_tensor_momentum_phase_projected_words
    (v : Phase) (X : Axis → Axis → Function3)
    (hX : ∀ p q, SpatialLpJets 2 6 (X p q))
    (hZero : radialTensorMomentumCLM [] (by simp) v = spatialTT.starProjection
      (spatialTensorL2 (fun x => Matrix.of fun p q => X p q x) (fun p q => (hX p q).value))) :
    ∀ (l : List Axis) (hl : l.length ≤ 6), radialTensorMomentumCLM l hl v =
      spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun p q =>
        spatialDerivative (X p q) l x) (fun p q => (hX p q).mem l hl)) := by
  let N (l : List Axis) (hl : l.length ≤ 6) := spatialTensorL2
    (fun x => Matrix.of fun p q => spatialDerivative (X p q) l x) (fun p q => (hX p q).mem l hl)
  let F (l : List Axis) (hl : l.length ≤ 6) : Amp := fun k =>
    Sum.elim (fun a : Axis × Axis => angularFourierL2 (N l hl a) k) (fun _ => 0)
  have hF (i : Axis) (l : List Axis) (hl : (i :: l).length ≤ 6) :
      ∀ᵐ k ∂volume, F (i :: l) hl k = fun c => derivWeight i (fun z =>
        F l (Nat.le_of_succ_le hl) z c) k := by
    let ht := Nat.le_of_succ_le hl
    have hStep (p q : Axis) : (fun k => F (i :: l) hl k (tt p q)) =ᵐ[volume]
        derivWeight i (fun k => F l ht k (tt p q)) := by
      filter_upwards [spatial_word_frequency (hX p q) (i :: l) hl,
        spatial_word_frequency (hX p q) l ht] with k hs ht'
      change angularFourierL2 (N (i :: l) hl (p,q)) k = _
      rw [show angularFourierL2 (N (i :: l) hl (p,q)) k = _ from hs]
      change ((k i : ℂ) * Complex.I) * spatialWeight l _ k =
        ((k i : ℂ) * Complex.I) * angularFourierL2 (N l ht (p,q)) k
      rw [show angularFourierL2 (N l ht (p,q)) k = _ from ht']
    filter_upwards [eventually_all.mpr (fun p : Axis => eventually_all.mpr (hStep p))]
      with k hk
    funext c
    rcases c with ⟨p,q⟩ | ⟨⟩
    · exact hk p q
    · simp [F, derivWeight]
  have hProject (l : List Axis) (hl : l.length ≤ 6) :
      ∃ h : ∀ p q, MemLp (fun k => radialMeshFibreProjection k (F l hl k) (tt p q)) 2 volume,
        ∀ p q, spatialTT.starProjection (N l hl) (p,q) = realInverseAngular ((h p q).toLp _) :=
    radial_physical_tt_projection (N l hl) (v := F l hl)
      (fun _ _ => .of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  choose hQ hQE using hProject
  let Q (l : List Axis) (hl : l.length ≤ 6) (p q : Axis) :=
    (hQ l hl p q).toLp (fun k => radialMeshFibreProjection k (F l hl k) (tt p q))
  have hQDiff (i : Axis) (l : List Axis) (hl : (i :: l).length ≤ 6) (p q : Axis) :
      ⇑(Q (i :: l) hl p q) =ᵐ[volume] derivWeight i (Q l (Nat.le_of_succ_le hl) p q) := by
    filter_upwards [(hQ (i :: l) hl p q).coeFn_toLp,
      (hQ l (Nat.le_of_succ_le hl) p q).coeFn_toLp, hF i l hl] with k hs ht hf
    rw [show Q (i :: l) hl p q k = _ from hs, hf, screen_mul_weight]
    simp only [derivWeight, show Q l (Nat.le_of_succ_le hl) p q k = _ from ht]
  have hPhase (l : List Axis) (hl : l.length ≤ 6) (p q : Axis) :
      radialTensorMomentumCLM l hl v (p,q) =
        realInverseAngular (momentumWordSpectrum v l hl (tt p q)) := rfl
  intro l hl
  change radialTensorMomentumCLM l hl v = spatialTT.starProjection (N l hl)
  induction l with
  | nil => exact hZero
  | cons i l ih =>
    ext ⟨p,q⟩ : 1
    rw [hPhase (i :: l) hl p q, hQE (i :: l) hl p q]
    let a := realInverseAngular (momentumWordSpectrum v (i :: l) hl (tt p q))
    let b := realInverseAngular (Q (i :: l) hl p q)
    change a = b
    have hTest (q₀ : Test) : ⟪scalarL2 q₀, a⟫_ℝ = ⟪scalarL2 q₀, b⟫_ℝ := by
      rw [show ⟪scalarL2 q₀, a⟫_ℝ = _ from inverseAngular_weakDerivative_of_ae i
          (momentumWordSpectrum_cons v i l hl (tt p q)) q₀,
        show ⟪scalarL2 q₀, b⟫_ℝ = _ from inverseAngular_weakDerivative_of_ae i (hQDiff i l hl p q) q₀]
      have he := congrArg (fun n : TensorL2 => n (p,q)) (ih (Nat.le_of_succ_le hl))
      rw [hPhase l (Nat.le_of_succ_le hl) p q, hQE l (Nat.le_of_succ_le hl) p q] at he
      exact congrArg (fun z => -⟪scalarL2 (testD i q₀), z⟫_ℝ) he
    have hDense : DenseRange scalarL2 := by
      exact SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℝ)
        (μ := (volume : Measure Space3)) (p := 2) (by norm_num)
    have hInner (y : PhysicalL2) : ⟪y, a⟫_ℝ = ⟪y, b⟫_ℝ :=
      hDense.induction_on y (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) hTest
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_right, hInner, sub_self]

end QG.Scalar.Geometry.Dirichlet
