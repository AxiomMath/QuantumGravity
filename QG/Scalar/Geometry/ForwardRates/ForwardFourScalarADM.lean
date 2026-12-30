import QG.Scalar.Geometry.ForwardRates.ForwardFourUniformRate
import QG.Scalar.Geometry.ForwardRates.ForwardFourUniformValue
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff
import QG.Geometry.Constraints.LocalGenerator

/-! The scalar ADM velocity in the order-three spatial Lebesgue rows. -/

noncomputable section
open Set Metric MeasureTheory Matrix ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private matrix_det_smooth matrix_inv_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth
open private spatialDerivative_partialD from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private def scalarADMCoefficient (a b : Option Axis) (v : ValueCoordinates) : ℝ :=
  let H := DensityValues.ofCoords v
  match a,b with
  | none,none => (1 + H.lapseCorrection) / Real.sqrt H.metric.det
  | none,some k => H.shift k
  | some i,none => H.shift i
  | some i,some j => (1 + H.lapseCorrection) * (Real.sqrt H.metric.det * H.metric⁻¹ i j)

private def scalarADMRateIndex (i : Option Axis) : RateIndex :=
  match i with
  | none => .inr (.inr (.inl ()))
  | some j => .inr (.inr (.inr (.inl j)))

private theorem scalarADMCoefficient_contDiffAt (a b : Option Axis)
    (v : ValueCoordinates) (hp : 0 < (DensityValues.ofCoords v).metric.det) (n : ℕ) :
    ContDiffAt ℝ n (scalarADMCoefficient a b) v := by
  have hA (i j : Axis) : ContDiffAt ℝ n (fun w : ValueCoordinates => (DensityValues.ofCoords w).metric i j) v :=
    ((ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.fst ℝ _ _ : ValueCoordinates →L[ℝ] ℝ).contDiff).contDiffAt
  have hN : ContDiffAt ℝ n (fun w : ValueCoordinates => 1 + (DensityValues.ofCoords w).lapseCorrection) v :=
    contDiffAt_const.add contDiffAt_snd.fst
  have hV (i : Axis) : ContDiffAt ℝ n (fun w : ValueCoordinates => (DensityValues.ofCoords w).shift i) v :=
    ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _ : ValueCoordinates →L[ℝ] ℝ).contDiff).contDiffAt
  have hS := (matrix_det_smooth hA).sqrt hp.ne'
  rcases a with _ | i <;> rcases b with _ | j
  · exact hN.div hS (Real.sqrt_pos.2 hp).ne'
  · exact hV j
  · exact hV i
  · exact hN.mul (hS.mul (matrix_inv_smooth hA hp.ne' i j))

/-- The scalar momentum velocity and the components of the gradient
of the scalar configuration velocity. -/
def scalarADMRow (c : Constants) (y : Amp) (a : Aux) (slot : Option Axis) : Function3 :=
  let gen (x : Space3) := Hamiltonian.generator c (Energy.data y) (Energy.potentials a)
    (1 + a.2.1) a.2.2 x
  match slot with
  | none => fun x => (gen x).pi
  | some k => partialD (fun x => (gen x).phi) k

private theorem scalarADMCoefficient_sum (c : Constants) (y : Amp) (a : Aux)
    (j : Option Axis) :
    (fun x => ∑ i, scalarADMCoefficient j i (baseDensityValues c y a x).coords *
      (baseDensityRates c y a x).entry (scalarADMRateIndex i)) =
      match j with
      | none => fun x => (Hamiltonian.generator c (Energy.data y) (Energy.potentials a)
          (1 + a.2.1) a.2.2 x).phi
      | some k => Hamiltonian.scalarFlow ((Energy.data y).metric c (Energy.potentials a))
          (Energy.data y) (1 + a.2.1) a.2.2 k := by
  funext x
  cases j with
  | none =>
    simp [Fintype.sum_option, scalarADMCoefficient, scalarADMRateIndex, DensityRates.entry,
      baseDensityValues, baseDensityRates, densityValues, densityRates, DensityValues.coords,
      DensityValues.ofCoords, Energy.multipliers, Hamiltonian.generator]
    rw [div_mul_eq_mul_div, mul_div_assoc]
  | some k =>
    simp [Fintype.sum_option, scalarADMCoefficient, scalarADMRateIndex, DensityRates.entry,
      baseDensityValues, baseDensityRates, densityValues, densityRates, DensityValues.coords,
      DensityValues.ofCoords, Energy.multipliers, Hamiltonian.scalarFlow, densInv,
      Finset.mul_sum, mul_assoc, add_comm]

/-- On physical comparison sets with Schwartz auxiliary increments, the
order-four parameter map realizes the exact commuted scalar ADM rows
through order three, with uniform derivatives on the completed ball. -/
theorem continuation_phaseFour_scalarADM_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (n : ℕ) (r : ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hDet : ∀ t z, z ∈ S t → ∀ x,
      m ≤ (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ∧
      (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ≤ M) :
    ∀ (a : Option Axis) (l : List Axis), l.length ≤ 3 →
      HasUniformLpRepresentative n (ball 0 r) S 2 (fun t z =>
        spatialDerivative (scalarADMRow units (Y t z) (phaseFourAuxiliary (A.a t) z) a) l) := by
  let V (t : K) (z : StrongPhaseFourParameter) := fun x =>
    (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).coords
  let R (t : K) (z : StrongPhaseFourParameter) (i : RateIndex) := fun x =>
    (baseDensityRates units (Y t z) (phaseFourAuxiliary (A.a t) z) x).entry i
  obtain ⟨hV,hTop,h₆⟩ := continuation_phaseFourValue_uniform_of_smooth A hK hy he hb n r
  obtain ⟨hRates,hR⟩ := continuation_phaseFourRate_uniform_of_smooth A hK hy he hb n r
  let _ : Fact (UniqueDiffOn ℝ (ball (0 : StrongPhaseFourParameter) r)) := ⟨isOpen_ball.uniqueDiffOn⟩
  have hF (a b : Option Axis) :
      ∃ G : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n G) ∧
        ∀ t z, z ∈ S t → G ∘ V t z = scalarADMCoefficient a b ∘ V t z := by
    obtain ⟨G,hG,hEq⟩ := valueCoefficient_smooth_extension hm hM (scalarADMCoefficient a b)
      (fun v hp n => scalarADMCoefficient_contDiffAt a b v hp n)
    refine ⟨G,hG,fun t z hz => ?_⟩
    funext x
    exact hEq _ (hDet t z hz x).1 (hDet t z hz x).2
  choose G hG hEq using hF
  let T (a b : Option Axis) (t : K) (z : StrongPhaseFourParameter) (x : Space3) :=
    (G a b ∘ V t z) x * R t z (scalarADMRateIndex b) x
  have hTs (a b : Option Axis) (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) (k : ℕ) :
      ContDiff ℝ k (T a b t z) :=
    ((hG a b k).comp ((hV t z hz) k)).mul
      ((hR t z hz (scalarADMRateIndex b)).1 k)
  have hTerm (a b : Option Axis) (l : List Axis) (hl : l.length ≤ 4) :
      HasUniformLpRepresentative n (ball 0 r) S 2
        (fun t z => spatialDerivative (T a b t z) l) := by
    obtain ⟨ht,hs⟩ :=
      fourUniformValueCoefficient_comp (G a b) (hG a b) V (fun t z hz => (hV t z hz)) hTop h₆
    exact four_gradient_load_product l hl
      (fun t z hz k => (hG a b k).comp ((hV t z hz) k))
      (fun t z hz => (hR t z hz (scalarADMRateIndex b)).1)
      ht hs (hRates (scalarADMRateIndex b)).two (hRates (scalarADMRateIndex b)).three
  let F (a : Option Axis) (t : K) (z : StrongPhaseFourParameter) := ∑ b, T a b t z
  have hSum (a : Option Axis) (l : List Axis) (hl : l.length ≤ 4) :
      HasUniformLpRepresentative n (ball 0 r) S 2 (fun t z => spatialDerivative (F a t z) l) :=
    HasUniformLpRepresentative.spatialWord_sum l (fun b => hTs a b) (fun b => hTerm a b l hl)
  have hFeq (a : Option Axis) (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) :
      F a t z = match a with
        | none => fun x => (Hamiltonian.generator units (Energy.data (Y t z))
            (Energy.potentials (phaseFourAuxiliary (A.a t) z))
            (1 + (phaseFourAuxiliary (A.a t) z).2.1) (phaseFourAuxiliary (A.a t) z).2.2 x).phi
        | some k => Hamiltonian.scalarFlow ((Energy.data (Y t z)).metric units
            (Energy.potentials (phaseFourAuxiliary (A.a t) z))) (Energy.data (Y t z))
            (1 + (phaseFourAuxiliary (A.a t) z).2.1) (phaseFourAuxiliary (A.a t) z).2.2 k := by
    rw [← scalarADMCoefficient_sum]
    funext x
    simp only [F, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    change (G a b ∘ V t z) x * R t z (scalarADMRateIndex b) x =
      (scalarADMCoefficient a b ∘ V t z) x * R t z (scalarADMRateIndex b) x
    rw [hEq a b t z hz]
  intro a l hl
  have hlen (k : Axis) : (l ++ [k]).length ≤ 4 := by simp; omega
  cases a with
  | none =>
    refine (HasUniformLpRepresentative.spatialWord_sum l
      (f := fun k t z => partialD (F (some k) t z) k) (fun k t z hz j => ?_) (fun k => ?_)).congr_on
      (fun t z hz => ?_)
    · apply partialD_smooth (m := j)
      change ContDiff ℝ (j+1 : ℕ) ((∑ b, T (some k) b t z) : Function3)
      rw [show (∑ b, T (some k) b t z) = (fun x => ∑ b, T (some k) b t z x) by
        funext x; rw [Finset.sum_apply]]
      simpa only [Nat.cast_add, Nat.cast_one] using
        ContDiff.sum (s := Finset.univ) (fun b _ => hTs (some k) b t z hz (j+1))
    · exact (hSum (some k) (l ++ [k]) (hlen k)).congr_on fun t z hz => by
        exact (spatialDerivative_partialD _ _ _).symm
    · simp only [scalarADMRow, Hamiltonian.generator, divergence]
      congr 1
      funext x
      simp only [Finset.sum_apply, hFeq _ t z hz]
  | some k =>
    exact (hSum none (l ++ [k]) (hlen k)).congr_on fun t z hz => by
      rw [← spatialDerivative_partialD, hFeq none t z hz]
      rfl

end QG.Scalar.Geometry.Dirichlet
