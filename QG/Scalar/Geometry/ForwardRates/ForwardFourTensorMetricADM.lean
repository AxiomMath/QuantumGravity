import QG.Scalar.Geometry.ForwardRates.ForwardFourScalarADM

/-! The unprojected ADM tensor configuration-gradient velocity. -/

noncomputable section
open Set Metric MeasureTheory Matrix ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry.Hamiltonian

open private matrix_det_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth
open private spatialDerivative_partialD from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private abbrev MetricRateIndex := (Axis × Axis) ⊕ Axis ⊕ Axis ⊕ Axis

private def metricADMRateIndex (p q : Axis) : MetricRateIndex → RateIndex
  | .inl (i,j) => .inr (.inl (i,j))
  | .inr (.inl k) => .inl (k,p,q)
  | .inr (.inr (.inl k)) => .inr (.inr (.inr (.inr (.inr (p,k)))))
  | .inr (.inr (.inr k)) => .inr (.inr (.inr (.inr (.inr (q,k)))))

private def metricADMCoefficient (c : Constants) (p q : Axis) (k : MetricRateIndex)
    (v : ValueCoordinates) : ℝ :=
  let H := DensityValues.ofCoords v
  match k with
  | .inl (i,j) => (1 + H.lapseCorrection) * (2*c.gamma / Real.sqrt H.metric.det) *
      (H.metric p i * H.metric j q - H.metric i j / 2 * H.metric p q)
  | .inr (.inl k) => H.shift k
  | .inr (.inr (.inl k)) => H.metric k q
  | .inr (.inr (.inr k)) => H.metric p k

private theorem metricADMCoefficient_contDiffAt (c : Constants) (p q : Axis) (b : MetricRateIndex)
    (v : ValueCoordinates) (hp : 0 < (DensityValues.ofCoords v).metric.det) (n : ℕ) :
    ContDiffAt ℝ n (metricADMCoefficient c p q b) v := by
  have hA (i j : Axis) : ContDiffAt ℝ n (fun w : ValueCoordinates => (DensityValues.ofCoords w).metric i j) v :=
    ((ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.fst ℝ _ _ : ValueCoordinates →L[ℝ] ℝ).contDiff).contDiffAt
  have hN : ContDiffAt ℝ n (fun w : ValueCoordinates => 1 + (DensityValues.ofCoords w).lapseCorrection) v :=
    contDiffAt_const.add contDiffAt_snd.fst
  have hV (i : Axis) : ContDiffAt ℝ n (fun w : ValueCoordinates => (DensityValues.ofCoords w).shift i) v :=
    ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _ : ValueCoordinates →L[ℝ] ℝ).contDiff).contDiffAt
  have hS := (matrix_det_smooth hA).sqrt hp.ne'
  rcases b with ⟨i,j⟩ | k | k | k
  · exact (hN.mul (contDiffAt_const.div hS (Real.sqrt_pos.2 hp).ne')).mul
      (((hA p i).mul (hA j q)).sub (((hA i j).div_const 2).mul (hA p q)))
  · exact hV k
  · exact hA k q
  · exact hA p k

private theorem metricADM_normal_expand (C : ℝ) (h P : Mat3) (p q : Axis) :
    C * ((h*P*h) p q - dot3 h P / 2 * h p q) =
      ∑ i, ∑ j, (C * (h p i * h j q - h i j / 2 * h p q)) * P i j := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dot3, mul_sub, sub_mul, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem metricADMCoefficient_sum (c : Constants) (y : Amp) (a : Aux) (p q : Axis) :
    (fun x => ∑ b, metricADMCoefficient c p q b (baseDensityValues c y a x).coords *
      (baseDensityRates c y a x).entry (metricADMRateIndex p q b)) =
    (fun x => (Hamiltonian.generator c (Energy.data y) (Energy.potentials a)
      (1 + a.2.1) a.2.2 x).metric p q) := by
  funext x
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, metricADMCoefficient, metricADMRateIndex,
    DensityRates.entry, baseDensityValues, baseDensityRates, densityValues, densityRates, DensityValues.coords,
    DensityValues.ofCoords, Energy.multipliers, Hamiltonian.generator, Hamiltonian.speed, metricLie, lieMetric,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
    Pi.add_apply, Pi.one_apply]
  rw [← metricADM_normal_expand]
  simp only [Finset.sum_add_distrib]
  ring

/-- On a compact family of physical Schwartz comparison sets with common
positive determinant bounds, the order-four ball supplies the exact
unprojected tensor metric rate, with one spatial gradient and up to three
commutations represented in spatial Lebesgue L². -/
theorem continuation_phaseFour_metricADM_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (n : ℕ) (r : ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hDet : ∀ t z, z ∈ S t → ∀ x,
      m ≤ (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ∧
      (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ≤ M)
    (p q k : Axis) (l : List Axis) (hl : l.length ≤ 3) :
    HasUniformLpRepresentative n (ball 0 r) S 2 (fun t z =>
      spatialDerivative (partialD (fun x =>
        (Hamiltonian.generator units (Energy.data (Y t z))
          (Energy.potentials (phaseFourAuxiliary (A.a t) z))
          (1 + (phaseFourAuxiliary (A.a t) z).2.1) (phaseFourAuxiliary (A.a t) z).2.2 x).metric p q) k) l) := by
  let V (t : K) (z : StrongPhaseFourParameter) := fun x =>
    (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).coords
  let R (t : K) (z : StrongPhaseFourParameter) (i : RateIndex) := fun x =>
    (baseDensityRates units (Y t z) (phaseFourAuxiliary (A.a t) z) x).entry i
  obtain ⟨hV,hTop,h₆⟩ := continuation_phaseFourValue_uniform_of_smooth A hK hy he hb n r
  obtain ⟨hRates,hR⟩ := continuation_phaseFourRate_uniform_of_smooth A hK hy he hb n r
  let _ : Fact (UniqueDiffOn ℝ (ball (0 : StrongPhaseFourParameter) r)) := ⟨isOpen_ball.uniqueDiffOn⟩
  have hCoeff (b : MetricRateIndex) :
      ∃ G : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n G) ∧
        ∀ t z, z ∈ S t → G ∘ V t z = metricADMCoefficient units p q b ∘ V t z := by
    obtain ⟨G,hG,hEq⟩ := valueCoefficient_smooth_extension hm hM (metricADMCoefficient units p q b)
      (fun v hp n => metricADMCoefficient_contDiffAt units p q b v hp n)
    refine ⟨G,hG,fun t z hz => ?_⟩
    funext x
    exact hEq _ (hDet t z hz x).1 (hDet t z hz x).2
  choose G hG hEq using hCoeff
  let F (b : MetricRateIndex) (t : K) (z : StrongPhaseFourParameter) (x : Space3) :=
    (G b ∘ V t z) x * R t z (metricADMRateIndex p q b) x
  have hSmooth (b : MetricRateIndex) (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) (n : ℕ) :
      ContDiff ℝ n (F b t z) :=
    ((hG b n).comp ((hV t z hz) n)).mul
      ((hR t z hz (metricADMRateIndex p q b)).1 n)
  have hTerm (b : MetricRateIndex) : HasUniformLpRepresentative n (ball 0 r) S 2
        (fun t z => spatialDerivative (F b t z) (l ++ [k])) := by
    obtain ⟨ht,hs⟩ :=
      fourUniformValueCoefficient_comp (G b) (hG b) V (fun t z hz => (hV t z hz)) hTop h₆
    exact four_gradient_load_product _ (by simp; omega)
      (fun t z hz k => (hG b k).comp ((hV t z hz) k))
      (fun t z hz => (hR t z hz (metricADMRateIndex p q b)).1)
      ht hs (hRates (metricADMRateIndex p q b)).two (hRates (metricADMRateIndex p q b)).three
  refine (HasUniformLpRepresentative.spatialWord_sum (l ++ [k]) hSmooth hTerm).congr_on fun t z hz => ?_
  rw [← spatialDerivative_partialD]
  congr 2
  rw [← metricADMCoefficient_sum]
  funext x
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  change (G b ∘ V t z) x * R t z (metricADMRateIndex p q b) x =
    (metricADMCoefficient units p q b ∘ V t z) x * R t z (metricADMRateIndex p q b) x
  rw [hEq b t z hz]

end QG.Scalar.Geometry.Dirichlet
