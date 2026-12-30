import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyAction

/-! Parity subspaces and their countable regular copies on each full body cut. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

set_option maxHeartbeats 1200000

open private bodyLeft_one from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyAction
open private tripleSpinRotate_smul from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp
open private tripleWindowRealFamily from QG.Scalar.Scattering.AnnularFrames.CellAnnularWindowIntertwiner

private abbrev parityScalar (odd : Bool) : ℂ := if odd then -1 else 1

private def hasBodyParity (b odd : Bool) (f : TripleBodyScreenLp b) : Prop :=
  ∀ᵐ z ∂tripleCoefficientMeasure b, ∀ i : Spins 3,
    RowSign.weight i * (f.val z).ofLp i = parityScalar odd * (f.val z).ofLp i

/-- The full screened body cut of the specified scalar parity. -/
def tripleBodyParity (b odd : Bool) : Submodule ℂ (TripleBodyScreenLp b) where
  carrier := {f | hasBodyParity b odd f}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b)] with z hz i
    change RowSign.weight i * ((0 : Lp (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b)) z).ofLp i =
      parityScalar odd * ((0 : Lp (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b)) z).ofLp i
    change (0 : Lp (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b)) z = 0 at hz
    rw [hz]
    simp
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f.val g.val] with z h₁ h₂ h₃ i
    change RowSign.weight i * ((f.val + g.val) z).ofLp i = parityScalar odd * ((f.val + g.val) z).ofLp i
    rw [h₃, Pi.add_apply, WithLp.ofLp_add, Pi.add_apply, mul_add, mul_add, h₁ i, h₂ i]
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f.val] with z h₁ h₂ i
    change RowSign.weight i * ((c • f.val) z).ofLp i = parityScalar odd * ((c • f.val) z).ofLp i
    rw [h₂, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (RowSign.weight i), mul_left_comm (parityScalar odd), h₁ i]

theorem isClosed_tripleBodyParity (b odd : Bool) :
    IsClosed (tripleBodyParity b odd : Set (TripleBodyScreenLp b)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  have h := continuous_subtype_val.tendsto g |>.comp hg
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hp : ∀ᵐ z ∂tripleCoefficientMeasure b, ∀ m i,
      RowSign.weight i * (((f (u m)).val z).ofLp i) =
        parityScalar odd * (((f (u m)).val z).ofLp i) :=
    ae_all_iff.mpr fun m => hf (u m)
  filter_upwards [hu, hp] with z hz hp i
  have hcoord := (PiLp.continuous_apply 2 (fun _ : Spins 3 => ℂ) i).continuousAt.tendsto.comp hz
  have hleft :
      Tendsto (fun m => RowSign.weight i * ((f (u m)).val z).ofLp i) atTop
        (𝓝 (RowSign.weight i * (g.val z).ofLp i)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hcoord
  have hright :
      Tendsto (fun m => parityScalar odd * ((f (u m)).val z).ofLp i) atTop
        (𝓝 (parityScalar odd * (g.val z).ofLp i)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hcoord
  rw [← funext (fun m => hp m i)] at hright
  exact tendsto_nhds_unique hleft hright

instance tripleBodyParityComplete (b odd : Bool) : CompleteSpace (tripleBodyParity b odd) :=
  (isClosed_tripleBodyParity b odd).completeSpace_coe

instance tripleBodyParityMeasurable (b odd : Bool) : MeasurableSpace (tripleBodyParity b odd) := borel _
instance tripleBodyParityBorel (b odd : Bool) : BorelSpace (tripleBodyParity b odd) := ⟨rfl⟩

private theorem tripleBodyRotation_hasParity (b odd : Bool) (h : VacancySO3)
    {f : TripleBodyScreenLp b} (hf : hasBodyParity b odd f) :
    hasBodyParity b odd (tripleBodyRotation b h f) := by
  let hP := (measurePreserving_mul_left vacancySO3Haar h⁻¹).prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  filter_upwards [ae_tripleBodyRotation b h f, hP.quasiMeasurePreserving.ae hf] with z h₁ h₂ i
  rw [h₁]
  exact h₂ i

private theorem weight_conj (i : Spins 3) : conj (RowSign.weight i) = RowSign.weight i := by
  unfold RowSign.weight
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => by split_ifs <;> simp

private theorem tripleBodyMate_hasParity (b odd : Bool)
    {f : TripleBodyScreenLp b} (hf : hasBodyParity b odd f) :
    hasBodyParity b odd (tripleBodyMate b f) := by
  let k := vacancyFrameHalfTurn
  let hP := (regularHaar_right k).prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  have hreal : conj (parityScalar odd) = parityScalar odd := by cases odd <;> simp [parityScalar]
  filter_upwards [ae_tripleBodyMate b f, hP.quasiMeasurePreserving.ae hf] with z h₁ h₂ i
  rw [h₁, tripleSpinRotate_parity]
  have hcol : (WithLp.toLp 2 (fun j => RowSign.weight j *
      (WithLp.toLp 2 (fun i => conj ((f.val (z.1 * k, z.2)).ofLp i)) : FixedTotalSpin 1).ofLp j)
      : FixedTotalSpin 1) =
      parityScalar odd • WithLp.toLp 2 (fun i => conj ((f.val (z.1 * k, z.2)).ofLp i)) := by
    apply WithLp.ofLp_injective 2
    funext j
    change RowSign.weight j * conj ((f.val (z.1 * k, z.2)).ofLp j) =
      parityScalar odd * conj ((f.val (z.1 * k, z.2)).ofLp j)
    have hpar := h₂ j
    change RowSign.weight j * (f.val (z.1 * k, z.2)).ofLp j =
      parityScalar odd * (f.val (z.1 * k, z.2)).ofLp j at hpar
    simpa only [map_mul, weight_conj, hreal] using congrArg conj hpar
  rw [hcol, show vacancyFrameHalfTurn = k from rfl]
  rw [tripleSpinRotate_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

private def parityRotationMap (b odd : Bool) (h : VacancySO3) :
    tripleBodyParity b odd →ₗᵢ[ℂ] tripleBodyParity b odd where
  toFun f := ⟨tripleBodyRotation b h f.val, tripleBodyRotation_hasParity b odd h f.property⟩
  map_add' x y := Subtype.ext ((tripleBodyRotation b h).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((tripleBodyRotation b h).map_smul c x.val)
  norm_map' x := (tripleBodyRotation b h).norm_map x.val

def tripleParityRotation (b odd : Bool) (h : VacancySO3) :
    tripleBodyParity b odd ≃ₗᵢ[ℂ] tripleBodyParity b odd :=
  LinearIsometryEquiv.ofSurjective (parityRotationMap b odd h) fun f =>
    ⟨parityRotationMap b odd h⁻¹ f, by
      apply Subtype.ext
      change tripleBodyRotation b h (tripleBodyRotation b h⁻¹ f.val) = f.val
      rw [← tripleBodyRotation_mul, mul_inv_cancel]
      exact bodyLeft_one b f.val⟩

theorem tripleParityRotation_mul (b odd : Bool) (h k : VacancySO3) (f : tripleBodyParity b odd) :
    tripleParityRotation b odd (h * k) f = tripleParityRotation b odd h (tripleParityRotation b odd k f) :=
  Subtype.ext (tripleBodyRotation_mul b h k f.val)

theorem measurable_tripleParityRotation (b odd : Bool) (f : tripleBodyParity b odd) :
    Measurable (fun h : VacancySO3 => tripleParityRotation b odd h f) := by
  have he : Topology.IsClosedEmbedding (Subtype.val : tripleBodyParity b odd → TripleBodyScreenLp b) :=
    Topology.IsClosedEmbedding.subtypeVal (isClosed_tripleBodyParity b odd)
  exact he.measurableEmbedding.measurable_comp_iff.mp (measurable_tripleBodyRotation b f.val)

private def parityMateMap (b odd : Bool) :
    tripleBodyParity b odd →ₛₗᵢ[starRingEnd ℂ] tripleBodyParity b odd where
  toFun f := ⟨tripleBodyMate b f.val, tripleBodyMate_hasParity b odd f.property⟩
  map_add' x y := Subtype.ext ((tripleBodyMate b).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((tripleBodyMate b).map_smulₛₗ c x.val)
  norm_map' x := (tripleBodyMate b).norm_map x.val

def tripleParityMate (b odd : Bool) : tripleBodyParity b odd ≃ₗᵢ⋆[ℂ] tripleBodyParity b odd :=
  LinearIsometryEquiv.ofSurjective (parityMateMap b odd) fun f =>
    ⟨parityMateMap b odd f, Subtype.ext (tripleBodyMate_involutive b f.val)⟩

theorem tripleParityMate_involutive (b odd : Bool) : Involutive (tripleParityMate b odd) :=
  fun f => Subtype.ext (tripleBodyMate_involutive b f.val)

theorem tripleParityMate_commutes (b odd : Bool) (h : VacancySO3) :
    Function.Commute (tripleParityMate b odd) (tripleParityRotation b odd h) :=
  fun f => Subtype.ext (tripleBodyMate_commutes b h f.val)

/-- For both cuts and both parities, disjoint length windows give a countable
orthogonal family intertwining the actual full-cut actions. -/
theorem exists_tripleParityRegularCopies (b odd : Bool) :
    ∃ F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] tripleBodyParity b odd,
      OrthogonalFamily ℂ (E := tripleBodyParity b odd) (fun _ : ℕ => RotationWaves ℂ) F ∧
      (∀ n h f, F n (regularComplexRotation h f) = tripleParityRotation b odd h (F n f)) ∧
      (∀ n f, F n (regularConjugation f) = tripleParityMate b odd (F n f)) := by
  obtain ⟨s, hs, hp, hd⟩ := exists_sortedTripleLength_windows b
  let G (n : ℕ) := tripleWindowRealEmbedding b odd (hs n) (hp n)
  let F (n : ℕ) : RotationWaves ℂ →ₗᵢ[ℂ] tripleBodyParity b odd :=
    { toLinearMap := (G n).toLinearMap.codRestrict (tripleBodyParity b odd)
        (tripleWindowRealEmbedding_parity b odd (hs n) (hp n))
      norm_map' := (G n).norm_map }
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j hij x y
    exact tripleWindowRealFamily b odd hs hp hd hij x y
  · intro n h f
    apply Subtype.ext
    apply Subtype.ext
    exact Lp.ext ((tripleWindowRealEmbedding_rotation b odd (hs n) (hp n) h f).trans
      (ae_tripleBodyRotation b h (tripleWindowRealEmbedding b odd (hs n) (hp n) f)).symm)
  · intro n f
    apply Subtype.ext
    apply Subtype.ext
    exact Lp.ext ((tripleWindowRealEmbedding_reversal b odd (hs n) (hp n) f).trans
      (ae_tripleBodyMate b (tripleWindowRealEmbedding b odd (hs n) (hp n) f)).symm)

end QG.Scalar.Scattering.AnnularFrame
