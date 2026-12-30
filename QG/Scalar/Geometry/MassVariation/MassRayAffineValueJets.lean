import QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition
import QG.Scalar.Geometry.MassVariation.MassRayStrongAffineRates
import QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates

/-! The true affine ADM values, viewed in the bounded and finite-exponent
spatial jet norms on the full strong parameter space. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Approximation QG.ScalarModel.BH

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private spatialDifferentialWord_add spatialDifferentialWord_const_smul
  spatialDifferentialWord_zero spatialDifferentialWord_pi spatialDifferentialWord_prodMk from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private spatialDifferentialWord_clm norm_le_lpNorm_top_of_continuous from
  QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private HasSmoothLpRepresentative.add HasSmoothLpRepresentative.const_smul
  HasSmoothLpRepresentative.word_sum from QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
open private freeMetricValues auxValueMap flatMetricValues values_affine from
  QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

def strongRayAuxiliary (a : Aux) (z : StrongRayParameter) : Aux :=
  a + nativeAuxiliaryIncrement z.2

theorem auxiliarySlot_strongRayAuxiliary (a : Aux) (z : StrongRayParameter) (q : AuxiliarySlot) :
    auxiliarySlot (strongRayAuxiliary a z) q =
      auxiliarySlot a q + auxiliarySlot (nativeAuxiliaryIncrement z.2) q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

private def auxValueSlot (q : AuxiliarySlot) : ℝ →L[ℝ] ValueCoordinates :=
  auxValueMap ∘L ContinuousLinearMap.single ℝ (fun _ : AuxiliarySlot => ℝ) q

private theorem auxValueMap_sum (v : AuxiliarySlot → ℝ) :
    auxValueMap v = ∑ q, auxValueSlot q (v q) := by
  simp only [auxValueSlot, ContinuousLinearMap.comp_apply]
  rw [← map_sum]
  congr 1
  funext r
  change v r = (∑ q, ContinuousLinearMap.single ℝ (fun _ : AuxiliarySlot => ℝ) q (v q)) r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

private theorem strongRayValue_eq {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (z : StrongRayParameter) :
    (fun x => (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords) =
      (fun x => (baseDensityValues units y a x).coords) + z.1 • freeMetricValues w +
        ∑ q, auxValueSlot q ∘ auxiliarySlot (nativeAuxiliaryIncrement z.2) q := by
  funext x
  have h₁ := values_affine hy hw (fun _ => strongRayAuxiliary a z) z.1 x
  have h₀ := values_affine hy hw (fun _ => a) 0 x
  dsimp only at h₁ h₀
  rw [zero_smul, add_zero, zero_smul, add_zero] at h₀
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply]
  rw [h₁, h₀]
  simp_rw [auxiliarySlot_strongRayAuxiliary, Pi.add_apply]
  rw [← Pi.add_def, map_add, auxValueMap_sum (fun q => auxiliarySlot (nativeAuxiliaryIncrement z.2) q x)]
  abel

private theorem word_sum {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) {f : ι → Space3 → E}
    (hf : ∀ j ∈ I, ∀ n : ℕ, ContDiff ℝ n (f j)) (l : List Axis) :
    spatialDifferentialWord (∑ j ∈ I, f j) l = ∑ j ∈ I, spatialDifferentialWord (f j) l := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, spatialDifferentialWord_zero]
  | @insert j I hj ih =>
    have hSum (n : ℕ) : ContDiff ℝ n (∑ i ∈ I, f i) := by
      rw [show (∑ i ∈ I, f i) = (fun x => ∑ i ∈ I, f i x) by funext x; rw [Finset.sum_apply]]
      exact ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi) n
    simp only [Finset.sum_insert hj]
    rw [spatialDifferentialWord_add (hf j (Finset.mem_insert_self _ _)) hSum]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private def boundedOfTop {E : Type} [NormedAddCommGroup E] {f : Space3 → E}
    (hc : Continuous f) (hf : MemLp f ∞ volume) : Space3 →ᵇ E :=
  BoundedContinuousFunction.mkOfBound ⟨f,hc⟩ (lpNorm f ∞ volume + lpNorm f ∞ volume)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (norm_le_lpNorm_top_of_continuous hc hf x)
        (norm_le_lpNorm_top_of_continuous hc hf y)))

private theorem test_spatialJetMemLp (p : ℝ≥0∞) (f : Test) :
    SpatialJetMemLp p (⇑f) := by
  exact ⟨fun n => f.smooth n, fun l => by
    rw [spatialDifferentialWord_real, ← testDerivatives_apply]
    exact (testDerivatives l f).memLp p volume⟩

private theorem freeMetricValues_jets {y : Amp} (hy : SmoothEnergy y) :
    SpatialJetMemLp ∞ (freeMetricValues y) ∧
    ∀ l : List Axis, 0 < l.length → MemLp (spatialDifferentialWord (freeMetricValues y) l) 6 volume := by
  have hp (i j : Axis) : SpatialJetMemLp ∞ (position y (tt i j)) :=
    ⟨position_smooth_order hy _, fun l => (free_spatial_jets hy _ l).1.1⟩
  have hv : SpatialJetMemLp ∞ (freeMetricValues y) :=
    (SpatialJetMemLp.pi fun i => SpatialJetMemLp.pi fun j => (hp i j).const_smul units.kappa).prodMk
      ((SpatialJetMemLp.const (0 : ℝ)).prodMk (SpatialJetMemLp.const (0 : Axis → ℝ)))
  refine ⟨hv, fun l hl => ?_⟩
  change MemLp (spatialDifferentialWord (fun x =>
    ((fun (i j : Axis) => units.kappa * position y (tt i j) x),
      (0 : ℝ × (Axis → ℝ)))) l) 6 volume
  have hm (n : ℕ) : ContDiff ℝ n (fun x (i j : Axis) => units.kappa * position y (tt i j) x) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => by
      simpa only [smul_eq_mul] using ((hp i j).smooth n).const_smul units.kappa
  rw [spatialDifferentialWord_prodMk hm
    (fun n => contDiff_const (c := (0 : ℝ × (Axis → ℝ))))]
  apply MemLp.of_fst_snd
  constructor
  · change MemLp (spatialDifferentialWord (fun x (i j : Axis) =>
      units.kappa * position y (tt i j) x) l) 6 volume
    have hi (i : Axis) (n : ℕ) : ContDiff ℝ n (fun x j => units.kappa * position y (tt i j) x) :=
      contDiff_pi.mpr fun j => by
        simpa only [smul_eq_mul] using ((hp i j).smooth n).const_smul units.kappa
    rw [spatialDifferentialWord_pi hi]
    apply MemLp.of_eval
    intro i
    rw [show (fun x => (fun i => spatialDifferentialWord (fun x j =>
        units.kappa * position y (tt i j) x) l x) i) = spatialDifferentialWord
          (fun x j => units.kappa * position y (tt i j) x) l from rfl,
      spatialDifferentialWord_pi (fun j n => (show ContDiff ℝ n
        (fun x => units.kappa * position y (tt i j) x) by
          simpa only [smul_eq_mul] using ((hp i j).smooth n).const_smul units.kappa))]
    apply MemLp.of_eval
    intro j
    change MemLp (spatialDifferentialWord (units.kappa • position y (tt i j)) l) 6 volume
    rw [spatialDifferentialWord_const_smul, spatialDifferentialWord_real]
    refine ((sobolev_l6_of_memLp (spatialDifferentialWord_smooth (hp i j).smooth l 1)
      (fun k => (free_spatial_jets hy _ (k :: l)).1.2 (by simp))
      (Or.inl ((free_spatial_jets hy _ l).1.2 (by intro h; simp [h] at hl)))).1).const_smul _
  · change MemLp (spatialDifferentialWord (0 : Space3 → ℝ × (Axis → ℝ)) l) 6 volume
    rw [spatialDifferentialWord_zero]
    exact MemLp.zero

/-- The affine physical values have strong smooth representatives for
every finite parameter order. Schwartz increments identify the spatial
derivatives of those representatives. -/
theorem strongRayValue_jets {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    (hA₆ : ∀ l : List Axis, 0 < l.length →
      MemLp (spatialDifferentialWord (fun x => (baseDensityValues units y a x).coords) l) 6 volume)
    {U S : Set StrongRayParameter} (hS : S ⊆ SchwartzAuxiliaryParameters) (n : ℕ) :
    let V (z : StrongRayParameter) := fun x =>
      (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords
    (∀ z ∈ S, SpatialJetMemLp ∞ (V z)) ∧
    (∀ l : List Axis, l.length ≤ 5 →
      HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (V z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 6 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasSmoothLpRepresentative n U S 6
        (fun z => L ∘ spatialDifferentialWord (V z) l)) := by
  intro V
  let A (x : Space3) := (baseDensityValues units y a x).coords
  let u (z : StrongRayParameter) (q : AuxiliarySlot) :=
    auxiliarySlot (nativeAuxiliaryIncrement z.2) q
  let B := freeMetricValues w
  obtain ⟨hB,hB₆⟩ := freeMetricValues_jets hw
  have hu (z : StrongRayParameter) (hz : z ∈ S) (q : AuxiliarySlot) :
      SpatialJetMemLp ∞ (u z q) := by
    obtain ⟨b,hb⟩ := hS hz
    change SpatialJetMemLp ∞ (auxiliarySlot (nativeAuxiliaryIncrement z.2) q)
    rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    exact test_spatialJetMemLp ∞ (b q)
  have hU (z : StrongRayParameter) (hz : z ∈ S) (q : AuxiliarySlot) :
      SpatialJetMemLp ∞ (auxValueSlot q ∘ u z q) := by
    refine ⟨fun m => (auxValueSlot q).contDiff.comp ((hu z hz q).smooth m), fun l => ?_⟩
    rw [spatialDifferentialWord_clm _ (hu z hz q).smooth]
    exact (auxValueSlot q).comp_memLp' ((hu z hz q).memLp l)
  have hphys (z : StrongRayParameter) (hz : z ∈ S) : SpatialJetMemLp ∞ (V z) := by
    change SpatialJetMemLp ∞ (fun x =>
      (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords)
    rw [strongRayValue_eq hy hw]
    exact (hA.add (hB.const_smul z.1)).add
      (SpatialJetMemLp.sum Finset.univ fun q _ => hU z hz q)
  have he (z : StrongRayParameter) (hz : z ∈ S) (l : List Axis) :
      spatialDifferentialWord (V z) l = spatialDifferentialWord A l +
        z.1 • spatialDifferentialWord B l +
          ∑ q, auxValueSlot q ∘ spatialDifferentialWord (u z q) l := by
    change spatialDifferentialWord (fun x =>
      (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords) l = _
    rw [strongRayValue_eq hy hw]
    rw [spatialDifferentialWord_add (hA.add (hB.const_smul z.1)).smooth
      (SpatialJetMemLp.sum Finset.univ (fun q _ => hU z hz q)).smooth,
      spatialDifferentialWord_add hA.smooth (hB.const_smul z.1).smooth,
      spatialDifferentialWord_const_smul, word_sum _ (fun q _ => (hU z hz q).smooth)]
    simp only [spatialDifferentialWord_clm _ (hu z hz _).smooth, A, B]
  let π (q : AuxiliarySlot) : StrongRayParameter →L[ℝ] ScalarCompletion 6 := ContinuousLinearMap.proj q ∘L
    ContinuousLinearMap.snd ℝ ℝ (AuxiliarySlot → ScalarCompletion 6)
  refine ⟨hphys, ?_, ?_⟩
  · intro l hl
    let P := boundedOfTop (spatialDifferentialWord_smooth hA.smooth l 0).continuous (hA.memLp l)
    let Q := boundedOfTop (spatialDifferentialWord_smooth hB.smooth l 0).continuous (hB.memLp l)
    let W (q : AuxiliarySlot) := (auxValueSlot q).compLeftContinuousBounded Space3 ∘L
      strongScalarDerivativeBounded l hl ∘L π q
    have hWs (q : AuxiliarySlot) : ContDiff ℝ n (fun z => W q z) := by
      change ContDiff ℝ n ⇑(W q)
      exact ContinuousLinearMap.contDiff (E := StrongRayParameter) (F := Space3 →ᵇ ValueCoordinates) (W q)
    refine ⟨fun z => P + z.1 • Q + ∑ q, W q z,
      (contDiffOn_const.add (contDiffOn_fst.smul contDiffOn_const)).add
        (ContDiffOn.sum fun q _ => (hWs q).contDiffOn), fun z hz => ?_⟩
    obtain ⟨b,hb⟩ := hS hz
    have hn (q : AuxiliarySlot) : u z q = ⇑(b q) := by
      change auxiliarySlot (nativeAuxiliaryIncrement z.2) q = _
      rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    funext x
    change (P + z.1 • Q + ∑ q, W q z) x = spatialDifferentialWord (V z) l x
    rw [he z hz l]
    have hsum : (∑ q, W q z) x = ∑ q, W q z x :=
      map_sum (BoundedContinuousFunction.evalCLM ℝ x)
        (fun q : AuxiliarySlot => W q z) Finset.univ
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hsum, Function.comp_apply]
    change spatialDifferentialWord A l x + z.1 • spatialDifferentialWord B l x + _ =
      spatialDifferentialWord A l x + z.1 • spatialDifferentialWord B l x + _
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    change auxValueSlot q (strongScalarDerivativeBounded l hl (z.2 q) x) = _
    rw [hb, hn, spatialDifferentialWord_real, ← strongScalarDerivativeBounded_test l hl]
  · intro l hl hlen L
    let H := L.comp_memLp' (hA₆ l hl)
    let I := L.comp_memLp' (hB₆ l hl)
    let P := H.toLp (L ∘ spatialDifferentialWord A l)
    let Q := I.toLp (L ∘ spatialDifferentialWord B l)
    let W (q : AuxiliarySlot) := (L ∘L auxValueSlot q).compLpL 6 volume ∘L
      strongScalarDerivativeSix l hlen ∘L π q
    have hWs (q : AuxiliarySlot) : ContDiff ℝ n (fun z => W q z) := by
      change ContDiff ℝ n ⇑(W q)
      exact ContinuousLinearMap.contDiff (E := StrongRayParameter) (F := SpatialLp 6) (W q)
    refine ⟨fun z => P + z.1 • Q + ∑ q, W q z,
      (contDiffOn_const.add (contDiffOn_fst.smul contDiffOn_const)).add
        (ContDiffOn.sum fun q _ => (hWs q).contDiffOn), fun z hz => ?_⟩
    obtain ⟨b,hb⟩ := hS hz
    have hn (q : AuxiliarySlot) : u z q = ⇑(b q) := by
      change auxiliarySlot (nativeAuxiliaryIncrement z.2) q = _
      rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    have hW (q : AuxiliarySlot) : ⇑(W q z) =ᵐ[volume]
        (L ∘ auxValueSlot q) ∘ spatialDifferentialWord (u z q) l := by
      have hT := strongScalarDerivativeSix_test l hlen (b q)
      change ⇑((L ∘L auxValueSlot q).compLpL 6 volume
        (strongScalarDerivativeSix l hlen (z.2 q))) =ᵐ[volume] _
      rw [hb, hn, spatialDifferentialWord_real]
      exact ((L ∘L auxValueSlot q).coeFn_compLpL
        (strongScalarDerivativeSix l hlen (includeScalar 6 (b q)))).trans
        (hT.fun_comp (L ∘ auxValueSlot q))
    filter_upwards [Lp.coeFn_add (P + z.1 • Q) (∑ q, W q z), Lp.coeFn_add P (z.1 • Q),
      Lp.coeFn_smul z.1 Q, H.coeFn_toLp, I.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ (W · z),
      ae_all_iff.mpr hW] with x h₁ h₂ h₃ h₄ h₅ hsum hW
    change P x = (L ∘ spatialDifferentialWord A l) x at h₄
    change Q x = (L ∘ spatialDifferentialWord B l) x at h₅
    simp only [h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, h₄, h₅, hsum, hW, he z hz l, Function.comp_apply,
      Finset.sum_apply, map_add, map_smul, map_sum]

end QG.Scalar.Geometry.Dirichlet
