import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Lorentz changes of variables in the conditional two-body phase-space measure. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace Pointwise
namespace QG.Scalar.Scattering
open ScalarModel
open QG.Boson

theorem lorentz_invariantMass (A : Lorentz) (P : Four) :
    invariantMass (A.L P) = invariantMass P := by
  rw [invariantMass, invariantMass, A.metric]

private theorem lorentz_unit_future (A : Lorentz) :
    A.L (1, 0) ∈ futureCone := by
  have h := A.metric (1, 0) (1, 0)
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have he : minkowski ((1, 0) : Four) (1, 0) = -1 := by norm_num [minkowski]
  rw [he] at h
  exact (sq_lt_sq₀ (norm_nonneg _) A.future.le).mp (by nlinarith only [h])

theorem lorentz_mem_futureCone (A : Lorentz) {P : Four} (hP : P ∈ futureCone) :
    A.L P ∈ futureCone := by
  have hP' : ‖P.2‖ < P.1 := hP
  have hP₀ : 0 < P.1 := (norm_nonneg _).trans_lt hP'
  have hT : ‖(A.L.symm (1, 0)).2‖ < (A.L.symm (1, 0)).1 :=
    lorentz_unit_future (inverseBoost A)
  have h := A.metric P (A.L.symm (1, 0))
  rw [A.L.apply_symm_apply] at h
  have he : minkowski (A.L P) (1, 0) = -(A.L P).1 := by simp [minkowski]
  rw [he, minkowski] at h
  have hi := (real_inner_le_norm P.2 (A.L.symm (1, 0)).2).trans_lt
    ((mul_le_mul_of_nonneg_right hP'.le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hT hP₀))
  have hpos : 0 < (A.L P).1 := by linarith only [h, hi]
  have hm := A.metric P P
  simp only [minkowski, real_inner_self_eq_norm_sq] at hm
  have hs := (sq_lt_sq₀ (norm_nonneg _) hP₀.le).mpr hP'
  exact (sq_lt_sq₀ (norm_nonneg _) hpos.le).mp (by nlinarith only [hm, hs])

/-- A proper future Lorentz transformation preserves the future timelike cone. -/
theorem lorentz_mem_futureCone_iff (A : Lorentz) (P : Four) :
    A.L P ∈ futureCone ↔ P ∈ futureCone := by
  refine ⟨fun h => ?_, lorentz_mem_futureCone A⟩
  have h' := lorentz_mem_futureCone (inverseBoost A) h
  change A.L.symm (A.L P) ∈ futureCone at h'
  simpa only [A.L.symm_apply_apply] using h'

private theorem time_of_rest_fix (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (q : Four) : (A.L q).1 = q.1 := by
  have h := A.metric q (1, 0)
  rw [hA] at h
  simpa [minkowski] using h

private def restSpatialIsometry (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Space3 ≃ₗᵢ[ℝ] Space3 where
  toLinearEquiv := LinearEquiv.ofLinearMap
    ((LinearMap.snd ℝ ℝ Space3).comp (A.L.toLinearMap.comp (LinearMap.inr ℝ ℝ Space3)))
    ((LinearMap.snd ℝ ℝ Space3).comp (A.L.symm.toLinearMap.comp (LinearMap.inr ℝ ℝ Space3)))
    (LinearMap.ext fun v => by
      change (A.L (0, (A.L.symm (0, v)).2)).2 = v
      have hs : (inverseBoost A).L (1, 0) = (1, 0) := by
        change A.L.symm (1, 0) = (1, 0)
        simpa only [A.L.symm_apply_apply] using (congrArg A.L.symm hA).symm
      rw [show ((0 : ℝ), (A.L.symm (0, v)).2) = A.L.symm (0, v) from
        Prod.ext (time_of_rest_fix (inverseBoost A) hs (0, v)).symm rfl,
        A.L.apply_symm_apply])
    (LinearMap.ext fun v => by
      change (A.L.symm (0, (A.L (0, v)).2)).2 = v
      rw [show ((0 : ℝ), (A.L (0, v)).2) = A.L (0, v) from
        Prod.ext (time_of_rest_fix A hA (0, v)).symm rfl, A.L.symm_apply_apply])
  norm_map' v := by
    change ‖(A.L (0, v)).2‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [minkowski, time_of_rest_fix A hA (0, v), neg_zero, zero_mul, zero_add,
      real_inner_self_eq_norm_sq] using A.metric (0, v) (0, v)

private theorem restFix_apply (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (q : Four) :
    A.L q = (q.1, restSpatialIsometry A hA q.2) := by
  refine Prod.ext (time_of_rest_fix A hA q) ?_
  change (A.L q).2 = (A.L (0, q.2)).2
  have hq : A.L q = q.1 • ((1, 0) : Four) + A.L (0, q.2) := by
    rw [← hA, ← map_smul, ← map_add]
    congr 1
    simp
  rw [hq]
  simp

def angleIsometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (a : Angle) : Angle :=
  ⟨R a.val, by simp⟩

private theorem angleIsometry_measurable (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    Measurable (angleIsometry R) :=
  (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem cone_angleIsometry_preimage (R : Space3 ≃ₗᵢ[ℝ] Space3) (s : Set Angle) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (angleIsometry R ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext v
  constructor
  · rintro ⟨r, hr, u, ⟨a, ha, rfl⟩, rfl⟩
    change R (r • a.val) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s)
    exact Set.mem_smul.mpr ⟨r, hr, R a.val, ⟨angleIsometry R a, ha, rfl⟩, (map_smul R r a.val).symm⟩
  · intro hv
    change R v ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s) at hv
    obtain ⟨r, hr, _, ⟨a, ha, rfl⟩, he⟩ := Set.mem_smul.mp hv
    let b := angleIsometry R.symm a
    have hab : angleIsometry R b = a :=
      Subtype.ext (R.apply_symm_apply a.val)
    exact Set.mem_smul.mpr ⟨r, hr, b.val, ⟨b, by simpa only [mem_preimage, hab] using ha, rfl⟩,
      R.injective ((map_smul R r b.val).trans (by rw [show R b.val = a.val from congrArg Subtype.val hab, he]))⟩

theorem angleIsometry_measurePreserving (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (angleIsometry R) phaseTwo phaseTwo := by
  have hm := angleIsometry_measurable R
  have hsolid : Measure.map (angleIsometry R) solid = solid := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hm hs, solid, Measure.toSphere_apply' _ (hm hs),
      Measure.toSphere_apply' _ hs, cone_angleIsometry_preimage R s]
    let S : Set Space3 := Ioo (0 : ℝ) 1 • (Subtype.val '' s)
    have hmap : Measure.map R (volume : Measure Space3) = volume := R.measurePreserving.map_eq
    have he : (volume : Measure Space3) (R ⁻¹' S) = volume S :=
      (R.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_apply volume S).symm.trans
        (congrArg (fun μ : Measure Space3 => μ S) hmap)
    exact congrArg ((Module.finrank ℝ Space3 : ℝ≥0∞) * ·) he
  exact ⟨hm, by rw [phaseTwo, Measure.map_smul _ hm.aemeasurable, hsolid]⟩

private def residualPairBoost (A : Lorentz) (P : Four) (hP : P ∈ futureCone) : Lorentz :=
  composeBoost (inverseBoost (pairBoost (A.L P) (lorentz_mem_futureCone A hP)))
    (composeBoost A (pairBoost P hP))

private theorem residualPairBoost_fixes_unit (A : Lorentz) (P : Four) (hP : P ∈ futureCone) :
    (residualPairBoost A P hP).L (1, 0) = (1, 0) := by
  let m := invariantMass P
  have hm := invariantMass_pos_of_future P hP
  let B := residualPairBoost A P hP
  have he : B.L (m, 0) = (m, 0) := by
    change rest (A.L P) (A.L (boostTo P (invariantMass P, 0))) = (invariantMass P, 0)
    rw [boostTo_mass_rest P hP, rest_totalMomentum _ (lorentz_mem_futureCone A hP), lorentz_invariantMass]
  have hmul : m • B.L (1, 0) = m • ((1, 0) : Four) := by
    rw [← map_smul]
    simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using he
  exact (smul_right_injective Four hm.ne') hmul

private theorem pair_fibre_direction_change (A : Lorentz) (P : Four) (hP : P ∈ futureCone)
    (a : Angle) :
    let B := residualPairBoost A P hP
    let R := restSpatialIsometry B (residualPairBoost_fixes_unit A P hP)
    (fun j => momentumMap A (boostedRestPair P a j)) =
      boostedRestPair (A.L P) (angleIsometry R a) := by
  dsimp only
  let B := residualPairBoost A P hP
  let hB := residualPairBoost_fixes_unit A P hP
  let R := restSpatialIsometry B hB
  have hP' := lorentz_mem_futureCone A hP
  funext j
  let k := opposite (invariantMass P) a.val j
  have htransport : momentumMap B k = opposite (invariantMass (A.L P)) (angleIsometry R a).val j := by
    change (B.L (nullVec k)).2 = _
    rw [restFix_apply B hB, lorentz_invariantMass]
    change R (opposite (invariantMass P) a.val j) = opposite (invariantMass P) (R a.val) j
    fin_cases j
    · exact map_smul R (invariantMass P/2) a.val
    · exact map_smul R (-invariantMass P/2) a.val
  have hnull := momentum_null B k
  change (A.L (nullVec (momentumMap (pairBoost P hP) k))).2 =
    (boostTo (A.L P) (nullVec (opposite (invariantMass (A.L P)) (angleIsometry R a).val j))).2
  rw [← momentum_null (pairBoost P hP), ← htransport, ← hnull]
  change (A.L ((pairBoost P hP).L (nullVec k))).2 =
    (boostTo (A.L P) (rest (A.L P) (A.L ((pairBoost P hP).L (nullVec k))))).2
  rw [boostTo_rest _ hP']

/-- The canonical conditional phase-space fibre is Lorentz covariant, with
the same normalized rest-sphere measure on both sides. -/
theorem lintegral_boostedRestPair_lorentz (A : Lorentz) (P : Four) (hP : P ∈ futureCone)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a : Angle, F (boostedRestPair (A.L P) a) ∂phaseTwo) =
      ∫⁻ a : Angle, F (fun j => momentumMap A (boostedRestPair P a j)) ∂phaseTwo := by
  let B := residualPairBoost A P hP
  let R := restSpatialIsometry B (residualPairBoost_fixes_unit A P hP)
  have h := angleIsometry_measurePreserving R
  have hpair : Measurable (boostedRestPair (A.L P)) := by
    change Measurable ((fun z : Four × Angle => boostedRestPair z.1 z.2) ∘
      (fun a : Angle => (A.L P, a)))
    exact measurable_boostedRestPair.comp (measurable_prodMk_left (x := A.L P))
  have hm : Measurable (fun a => F (boostedRestPair (A.L P) a)) := hF.comp hpair
  calc
    _ = ∫⁻ a : Angle, F (boostedRestPair (A.L P) (angleIsometry R a)) ∂phaseTwo := by
      exact (h.lintegral_comp hm).symm
    _ = _ := lintegral_congr fun a => congrArg F (pair_fibre_direction_change A P hP a).symm

private theorem boostTo_scale_total {s : ℝ} (hs : 0 < s) (P : Four)
    (hP : P ∈ futureCone) (q : Four) : boostTo (s • P) q = boostTo P q := by
  have hm := invariantMass_pos_of_future P hP
  have hP' : ‖P.2‖ < P.1 := hP
  have hE : 0 < P.1 + invariantMass P := add_pos ((norm_nonneg _).trans_lt hP') hm
  apply Prod.ext
  · simp only [boostTo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, invariantMass_smul s hs.le,
      real_inner_smul_left]
    field_simp [hs.ne', hm.ne']
  · simp only [boostTo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, invariantMass_smul s hs.le,
      real_inner_smul_left, smul_smul, ← mul_add]
    congr 2
    field_simp [hs.ne', hm.ne', hE.ne']

/-- Positive dilation scales each leg of the rest-sphere fibre and preserves
its angular coordinate. -/
theorem boostedRestPair_smul {s : ℝ} (hs : 0 < s) (P : Four)
    (hP : P ∈ futureCone) (a : Angle) :
    boostedRestPair (s • P) a = s • boostedRestPair P a := by
  have hop (j : Fin 2) :
      opposite (s * invariantMass P) a.val j = s • opposite (invariantMass P) a.val j := by
    fin_cases j
    · change (s * invariantMass P/2) • a.val = s • ((invariantMass P/2) • a.val)
      rw [smul_smul, mul_div_assoc]
    · change (-(s * invariantMass P)/2) • a.val = s • ((-invariantMass P/2) • a.val)
      rw [smul_smul]
      congr 1
      ring
  have hnull (k : Space3) : nullVec (s • k) = s • nullVec k := by
    apply Prod.ext
    · simp [nullVec, norm_smul, Real.norm_of_nonneg hs.le]
    · rfl
  funext j
  simp only [boostedRestPair, Pi.smul_apply, invariantMass_smul s hs.le, hop, hnull,
    boostTo_scale_total hs P hP]
  have he := map_smul (pairBoost P hP).L s (nullVec (opposite (invariantMass P) a.val j))
  exact congrArg Prod.snd he

end QG.Scalar.Scattering
