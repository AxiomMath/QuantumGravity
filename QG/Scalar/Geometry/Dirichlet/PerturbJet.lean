import QG.Scalar.Geometry.Dirichlet.PerturbAffine
import QG.Scalar.Geometry.Dirichlet.PerturbSmooth
import QG.Canonical.RegularPoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exact finite jet representation of pointwise canonical mixed
variation, with no norms on the compact test support. -/

noncomputable section
open Matrix MeasureTheory

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

abbrev AuxiliaryJetSpace := AuxiliaryJet → ℝ

def auxiliaryJetAt (v : Aux) (x : Space3) : AuxiliaryJetSpace := fun i => auxiliaryJet v i x

def valuesOfJet (j : AuxiliaryJetSpace) : DensityValues where
  metric := Matrix.of fun i k => j (.inl (false,none)) * kr i k
  lapseCorrection := j (.inl (true,none))
  shift i := j (.inl (true,some i))

def ratesOfJet (j : AuxiliaryJetSpace) : DensityRates where
  metricGrad i k l := j (.inr ((false,none),i)) * kr k l
  momentum := Matrix.of fun i k =>
    j (.inr ((false,some k),i)) + j (.inr ((false,some i),k)) -
      (2/3) * kr i k * ∑ l, j (.inr ((false,some l),l))
  scalarMomentum := 0
  scalarGrad _ := 0
  lapseGrad i := j (.inr ((true,none),i))
  shiftGrad i k := j (.inr ((true,some k),i))

theorem valuesOfJet_at (v : Aux) (x : Space3) :
    valuesOfJet (auxiliaryJetAt v x) = densityValuesDirection v x := rfl

theorem ratesOfJet_at (v : Aux) (x : Space3) :
    ratesOfJet (auxiliaryJetAt v x) = densityRatesDirection v x := rfl

theorem valuesOfJet_shiftBy {H : DensityValues} (u v : AuxiliaryJetSpace) (s t : ℝ) :
    H.shiftBy (valuesOfJet (s • u + t • v)) 1 =
      (H.shiftBy (valuesOfJet u) s).shiftBy (valuesOfJet v) t := by
  cases H
  simp only [DensityValues.shiftBy, valuesOfJet, one_mul, one_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_assoc]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem ratesOfJet_shiftBy {D : DensityRates} (u v : AuxiliaryJetSpace) (s t : ℝ) :
    D.shiftBy (ratesOfJet (s • u + t • v)) 1 =
      (D.shiftBy (ratesOfJet u) s).shiftBy (ratesOfJet v) t := by
  cases D
  simp only [DensityRates.shiftBy, ratesOfJet, one_mul, one_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_zero, add_zero, add_assoc]
  congr 1
  · funext i j k
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

def densityAtJet (c : Constants) (H : DensityValues) (D : DensityRates) (j : AuxiliaryJetSpace) : ℝ :=
  densityRatePair c (H.shiftBy (valuesOfJet j) 1)
    (D.shiftBy (ratesOfJet j) 1) (D.shiftBy (ratesOfJet j) 1)

theorem firstAuxDensity_eq_densityAtJet (c : Constants) (z : Fields) (a v w : Aux)
    (x : Space3) (t s : ℝ)
    (ha : ∀ f ∈ auxFields a, DifferentiableAt ℝ f x)
    (hv : ∀ f ∈ auxFields v, DifferentiableAt ℝ f x)
    (hw : ∀ f ∈ auxFields w, DifferentiableAt ℝ f x)
    (hm : ∀ i j, DifferentiableAt ℝ (fun y => z.metric c (Energy.potentials a) y i j) x) :
    firstDensity c z (Energy.potentials (a+t•v+s•w)) (Energy.multipliers (a+t•v+s•w)) x =
      densityAtJet c (densityValues c z (Energy.potentials a) (Energy.multipliers a) x)
        (densityRates c z (Energy.potentials a) (Energy.multipliers a) x)
        (t • auxiliaryJetAt v x + s • auxiliaryJetAt w x) := by
  have ha' : ∀ f ∈ auxFields (a + t • v), DifferentiableAt ℝ f x := by
    have H (i : AuxiliarySlot) :
        DifferentiableAt ℝ (auxiliarySlot a i + t • auxiliarySlot v i) x :=
      (ha _ (auxiliarySlot_mem a i)).add ((hv _ (auxiliarySlot_mem v i)).const_smul t)
    intro f hf
    simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hf
    rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact H (false,none)
    · exact H (true,none)
    · exact H (false,some i)
    · exact H (true,some i)
  have hm' (i j : Axis) :
      DifferentiableAt ℝ (fun y => z.metric c (Energy.potentials (a+t•v)) y i j) x := by
    have he (y : Space3) :
        z.metric c (Energy.potentials (a+t•v)) y i j =
          z.metric c (Energy.potentials a) y i j + t * (v.1.1 y * kr i j) := by
      have h := congrArg (fun z : DensityValues => z.metric i j) (densityValues_affine c z a v t y)
      exact h
    simp only [he]
    exact (hm i j).add (((hv _ (auxiliarySlot_mem v (false,none))).mul_const (kr i j)).const_mul t)
  simp only [firstDensity_eq_ratePair, densityAtJet, valuesOfJet_shiftBy, ratesOfJet_shiftBy,
    valuesOfJet_at, ratesOfJet_at, densityValues_affine, densityRates_affine c z (a+t•v) w s x ha' hw hm',
    densityRates_affine c z a v t x ha hv hm]

theorem densityAtJet_smooth_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) {H : E → DensityValues} {D : E → DensityRates} {J : E → AuxiliaryJetSpace}
    {p : E} {n : WithTop ℕ∞} (hH : DensityValuesSmoothAt H n p)
    (hD : DensityRatesSmoothAt D n p) (hc : ∀ i, ContDiffAt ℝ n (fun x => J x i) p)
    (hp : 0 < ((H p).shiftBy (valuesOfJet (J p)) 1).metric.det) :
    ContDiffAt ℝ n (fun x => densityAtJet c (H x) (D x) (J x)) p := by
  have hH' : DensityValuesSmoothAt (fun x => (H x).shiftBy (valuesOfJet (J x)) 1) n p := by
    constructor
    · intro i j
      simp only [DensityValues.shiftBy, valuesOfJet, Matrix.add_apply, one_smul, Matrix.of_apply]
      exact (hH.metric i j).add ((hc _).mul contDiffAt_const)
    · simpa only [DensityValues.shiftBy, valuesOfJet, one_mul] using hH.lapse.add (hc (.inl (true,none)))
    · intro i
      simpa only [DensityValues.shiftBy, valuesOfJet, one_mul] using (hH.shift i).add (hc (.inl (true,some i)))
  have hD' : DensityRatesSmoothAt (fun x => (D x).shiftBy (ratesOfJet (J x)) 1) n p := by
    constructor
    · intro k i l
      simp only [DensityRates.shiftBy, ratesOfJet, one_mul]
      exact (hD.metric k i l).add ((hc _).mul contDiffAt_const)
    · intro i j
      simp only [DensityRates.shiftBy, ratesOfJet, Matrix.add_apply, one_smul, Matrix.of_apply]
      exact (hD.momentum i j).add (((hc _).add (hc _)).sub
        ((contDiffAt_const (c := (2/3) * kr i j)).mul (ContDiffAt.sum fun l _ => hc (.inr ((false,some l),l)))))
    · simpa only [DensityRates.shiftBy, ratesOfJet, mul_zero, add_zero] using hD.scalarMomentum
    · intro i
      simpa only [DensityRates.shiftBy, ratesOfJet, mul_zero, add_zero] using hD.scalarGrad i
    · intro i
      simpa only [DensityRates.shiftBy, ratesOfJet, one_mul] using (hD.lapse i).add (hc (.inr ((true,none),i)))
    · intro i j
      simpa only [DensityRates.shiftBy, ratesOfJet, one_mul] using (hD.shift i j).add (hc (.inr ((true,some j),i)))
  exact densityRatePair_smooth c hH' hD' hD' hp

theorem densityAtJet_smooth (c : Constants) (H : DensityValues) (D : DensityRates)
    (p : AuxiliaryJetSpace) (hp : 0 < (H.shiftBy (valuesOfJet p) 1).metric.det) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (densityAtJet c H D) p := by
  have hH : DensityValuesSmoothAt (fun _ : AuxiliaryJetSpace => H) n p := by
    constructor <;> intros <;> exact contDiffAt_const
  have hD : DensityRatesSmoothAt (fun _ : AuxiliaryJetSpace => D) n p := by
    constructor <;> intros <;> exact contDiffAt_const
  exact densityAtJet_smooth_family c hH hD
    (fun i => ((ContinuousLinearMap.proj (R := ℝ) i) : AuxiliaryJetSpace →L[ℝ] ℝ).contDiff.contDiffAt) hp

/-- The 32 by 32 pointwise Hessian in unit first-jet coordinates. -/
def densityJetCoefficient (c : Constants) (H : DensityValues) (D : DensityRates)
    (i j : AuxiliaryJet) : ℝ :=
  fderiv ℝ (fderiv ℝ (densityAtJet c H D)) 0 (Pi.single i 1) (Pi.single j 1)

theorem densityJet_hessian_expand (c : Constants) (H : DensityValues) (D : DensityRates)
    (u v : AuxiliaryJetSpace) :
    fderiv ℝ (fderiv ℝ (densityAtJet c H D)) 0 u v =
      ∑ i, ∑ j, densityJetCoefficient c H D i j * u i * v j := by
  let L := fderiv ℝ (fderiv ℝ (densityAtJet c H D)) 0
  have h (a : AuxiliaryJetSpace) : a = ∑ i, a i • Pi.single i 1 := by
    funext j
    simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  change L u v = _
  conv_lhs => rw [h u, h v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, densityJetCoefficient, L]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QG.Scalar.Geometry
