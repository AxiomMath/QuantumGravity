import QG.Scalar.Geometry.Dirichlet.CoefficientDerivative
import QG.Scalar.Geometry.MassVariation.RateExpansionFirst

/-! Analytic B₂ coefficients for all rate monomials in the actual ADM
density, including differentiation in undifferentiated auxiliary values. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Coefficient.div_const {f : X → Function3} (hf : Coefficient f) (d : ℝ) :
    Coefficient (fun z x => f z x / d) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _)

private theorem coeffSum {ι : Type*} [Fintype ι] {f : ι → X → Function3}
    (h : ∀ i, Coefficient (f i)) : Coefficient (fun z x => ∑ i, f i z x) :=
  Coefficient.sum _ fun i _ => h i

private def MatrixFamily (A : X → Space3 → Mat3) : Prop :=
  ∀ i j, Coefficient (fun p x => A p x i j)

private theorem MatrixFamily.det {A : X → Space3 → Mat3} (h : MatrixFamily A) :
    Coefficient (fun p x => (A p x).det) := by
  simp only [Matrix.det_fin_three]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
    (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add
    (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub
    (((h 0 2).mul (h 1 1)).mul (h 2 0))

private theorem MatrixFamily.inv {A : X → Space3 → Mat3} (h : MatrixFamily A)
    (hd : (A 0 0).det ≠ 0) : MatrixFamily (fun p x => (A p x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply (h.det.inv hd).mul
  apply MatrixFamily.det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact Coefficient.const _
  · simpa only [Matrix.updateRow_ne ha] using h a b

private theorem MatrixFamily.mul {A B : X → Space3 → Mat3} (h : MatrixFamily A)
    (k : MatrixFamily B) : MatrixFamily (fun p x => A p x * B p x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact coeffSum fun a => (h i a).mul (k a j)

private theorem MatrixFamily.dot {A B : X → Space3 → Mat3} (h : MatrixFamily A)
    (k : MatrixFamily B) : Coefficient (fun p x => dot3 (A p x) (B p x)) :=
  coeffSum fun i => coeffSum fun j => (h i j).mul (k i j)

structure ValueFamily (H : X → Space3 → DensityValues) : Prop where
  metric : ∀ i j, Coefficient (fun p x => (H p x).metric i j)
  lapse : Coefficient (fun p x => (H p x).lapseCorrection)
  shift : ∀ i, Coefficient (fun p x => (H p x).shift i)

variable {H : X → Space3 → DensityValues}

theorem ValueFamily.pair (h : ValueFamily H) (hd : 0 < (H 0 0).metric.det)
    (c : Constants) (D E : DensityRates) :
    Coefficient (fun p x => densityRatePair c (H p x) D E) := by
  let A := fun p x => (H p x).metric
  let v := fun p x => Real.sqrt (A p x).det
  let C := fun p x => v p x • (A p x)⁻¹
  let G := fun p x => connectionOfRates (A p x)⁻¹ D
  let J := fun p x => connectionOfRates (A p x)⁻¹ E
  let L := fun p x => metricLieOfRates (H p x) D
  have hA : MatrixFamily A := h.metric
  have hv : Coefficient v := hA.det.sqrt hd
  have hv0 : v 0 0 ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hB := hA.inv hd.ne'
  have hC : MatrixFamily C := fun i j => hv.mul (hB i j)
  have hΓ (S : DensityRates) (a i j : Axis) :
      Coefficient (fun p x => connectionOfRates (A p x)⁻¹ S a i j) :=
    coeffSum fun b => (hB a b).mul (.const _)
  have hG (a i j : Axis) : Coefficient (fun p x => G p x a i j) := hΓ D a i j
  have hJ (a i j : Axis) : Coefficient (fun p x => J p x a i j) := hΓ E a i j
  have hL : MatrixFamily L := by
    intro i j
    simp only [L, metricLieOfRates, Matrix.of_apply]
    exact coeffSum fun k => (((h.shift k).mul (.const _)).add
      ((hA k j).mul (.const _))).add ((hA i k).mul (.const _))
  have hbulk : Coefficient (fun p x => connectionPair (C p x) (G p x) (J p x)) := by
    unfold connectionPair
    exact coeffSum fun i => coeffSum fun j => (hC i j).mul
      (coeffSum fun k => coeffSum fun l =>
        ((hG k j l).mul (hJ l i k)).sub ((hG k k l).mul (hJ l i j)))
  have hflux (i : Axis) : Coefficient (fun p x => connFlux (C p x) (G p x) i) := by
    unfold connFlux
    exact (coeffSum fun j => coeffSum fun k => (hC j k).mul (hG i j k)).sub
      (coeffSum fun j => coeffSum fun k => (hC j i).mul (hG k j k))
  have hP : MatrixFamily (fun (_ : X) _ => D.momentum) := fun _ _ => .const _
  have hQ : MatrixFamily (fun (_ : X) _ => E.momentum) := fun _ _ => .const _
  have hkin := ((Coefficient.const c.gamma).div hv hv0).mul
    ((hP.dot ((hA.mul hQ).mul hA)).sub (((hA.dot hP).mul (hA.dot hQ)).div_const 2))
  have hpi := (Coefficient.const (D.scalarMomentum * E.scalarMomentum)).div
    ((Coefficient.const 2).mul hv) (mul_ne_zero (by norm_num) hv0)
  have hphi : Coefficient (fun p x => v p x / 2 *
      (∑ i, ∑ j, (A p x)⁻¹ i j * D.scalarGrad i * E.scalarGrad j)) :=
    (hv.div_const 2).mul (coeffSum fun i => coeffSum fun j =>
      ((hB i j).mul (.const _)).mul (.const _))
  have hN := (Coefficient.const 1).add h.lapse
  have hV := coeffSum fun i => (h.shift i).mul (.const (D.scalarMomentum * E.scalarGrad i))
  exact (((hN.mul (((hkin.add hpi).add hphi).sub (hbulk.div_const c.gamma))).add
    ((coeffSum fun i => (hflux i).mul (.const (E.lapseGrad i))).div_const c.gamma)).add
    (hL.dot hQ)).add hV

theorem ValueFamily.shiftBy (h : ValueFamily H) (V : DensityValues) :
    ValueFamily (fun p : X × ℝ => fun x => (H p.1 x).shiftBy V p.2) := by
  have ht (a : ℝ) : Coefficient (fun p : X × ℝ => fun _ => p.2 * a) :=
    (Coefficient.uniform analyticAt_snd).mul (.const a)
  exact ⟨fun i j => ((h.metric i j).comp analyticAt_fst rfl).add (ht (V.metric i j)),
    (h.lapse.comp analyticAt_fst rfl).add (ht V.lapseCorrection),
    fun i => ((h.shift i).comp analyticAt_fst rfl).add (ht (V.shift i))⟩

theorem ValueFamily.rateEntryVariation (h : ValueFamily H) (hd : 0 < (H 0 0).metric.det)
    (he : ∀ x, H 0 x = H 0 0) (c : Constants) (l : AuxiliarySlot) (i j : RateIndex) :
    Coefficient (fun p x => rateEntryVariation c (H p x) l i j) := by
  let V := valuesOfJet (unitJet (.inl l))
  have h0 : 0 < ((H 0 0).shiftBy V 0).metric.det := by simpa [DensityValues.shiftBy] using hd
  refine ((h.shiftBy V).pair h0 c (rateBasis i) (rateBasis j)).derivative ?_
  intro t x
  dsimp only
  rw [he x]

end QG.Scalar.Geometry.Dirichlet
