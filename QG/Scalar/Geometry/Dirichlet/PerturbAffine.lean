import QG.Scalar.Geometry.Dirichlet.PerturbDensity
import QG.Scalar.Geometry.Dirichlet.PerturbKernel
import QG.Canonical.FirstOrder

/-! Dependence of the spatial jets on the independent auxiliaries. -/

noncomputable section
open Matrix MeasureTheory

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

/-- Affine shift by a direction in the undifferentiated arguments. -/
def DensityValues.shiftBy (H J : DensityValues) (t : ℝ) : DensityValues where
  metric := H.metric + t • J.metric
  lapseCorrection := H.lapseCorrection + t * J.lapseCorrection
  shift i := H.shift i + t * J.shift i

/-- Affine shift by a direction in the differentiated arguments. -/
def DensityRates.shiftBy (D E : DensityRates) (t : ℝ) : DensityRates where
  metricGrad k i j := D.metricGrad k i j + t * E.metricGrad k i j
  momentum := D.momentum + t • E.momentum
  scalarMomentum := D.scalarMomentum + t * E.scalarMomentum
  scalarGrad i := D.scalarGrad i + t * E.scalarGrad i
  lapseGrad i := D.lapseGrad i + t * E.lapseGrad i
  shiftGrad i j := D.shiftGrad i j + t * E.shiftGrad i j

def densityValuesDirection (a : Aux) (x : Space3) : DensityValues where
  metric := Matrix.of fun i j => a.1.1 x * kr i j
  lapseCorrection := a.2.1 x
  shift i := a.2.2 i x

def densityRatesDirection (a : Aux) (x : Space3) : DensityRates where
  metricGrad k i j := partialD a.1.1 k x * kr i j
  momentum := Matrix.of fun i j => longitudinal a.1.2 i j x
  scalarMomentum := 0
  scalarGrad _ := 0
  lapseGrad i := partialD a.2.1 i x
  shiftGrad i j := partialD (a.2.2 j) i x

theorem densityValues_affine (c : Constants) (z : Fields) (a b : Aux) (t : ℝ) (x : Space3) :
    densityValues c z (Energy.potentials (a + t • b)) (Energy.multipliers (a + t • b)) x =
      (densityValues c z (Energy.potentials a) (Energy.multipliers a) x).shiftBy
        (densityValuesDirection b x) t := by
  have hm : z.metric c (Energy.potentials (a + t • b)) x =
      z.metric c (Energy.potentials a) x + t • (densityValuesDirection b x).metric := by
    ext i j
    change (1 + (a.1.1 x + t * b.1.1 x)) * kr i j + c.kappa * z.q i j x = _
    simp only [Fields.metric, Energy.potentials, densityValuesDirection, Matrix.add_apply,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold densityValues DensityValues.shiftBy
  rw [hm]
  rfl

private theorem partialD_affine {f g : Function3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (t : ℝ) (i : Axis) :
    partialD (f + t • g) i x = partialD f i x + t * partialD g i x := by
  rw [partialD, fderiv_add hf (hg.const_smul _), _root_.add_apply, fderiv_const_smul_field]
  rfl

private theorem entryD_affine (c : Constants) (z : Fields) (a b : Aux)
    (x : Space3) (t : ℝ) (k i j : Axis)
    (ha : DifferentiableAt ℝ (fun x => z.metric c (Energy.potentials a) x i j) x)
    (hb : DifferentiableAt ℝ b.1.1 x) :
    entryD (z.metric c (Energy.potentials (a + t • b))) k i j x =
      entryD (z.metric c (Energy.potentials a)) k i j x +
      t * (densityRatesDirection b x).metricGrad k i j := by
  have he : (fun y => z.metric c (Energy.potentials (a + t • b)) y i j) =
      (fun y => z.metric c (Energy.potentials a) y i j) + t • (kr i j • b.1.1) := by
    funext y
    simp only [Fields.metric, Energy.potentials, Matrix.of_apply, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [entryD, he, partialD_affine ha (hb.const_smul _) t k]
  change _ = _ + t * (partialD b.1.1 k x * kr i j)
  have hscale : partialD (kr i j • b.1.1) k x = kr i j * partialD b.1.1 k x :=
    congrFun (partialD_scale (kr i j) b.1.1 k) x
  rw [hscale, entryD]
  ring

private theorem densityMomentum_affine (c : Constants) (z : Fields) (a b : Aux)
    (x : Space3) (t : ℝ) (ha : ∀ j, DifferentiableAt ℝ (a.1.2 j) x)
    (hb : ∀ j, DifferentiableAt ℝ (b.1.2 j) x) :
    z.momentum c (Energy.potentials (a + t • b)) x =
      z.momentum c (Energy.potentials a) x + t • (densityRatesDirection b x).momentum := by
  have hd (i j : Axis) := partialD_affine (ha j) (hb j) t i
  ext i j
  simp only [Fields.momentum, Energy.potentials, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, densityRatesDirection, longitudinal, divergence,
    hd, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem densityRates_affine (c : Constants) (z : Fields) (a b : Aux) (t : ℝ) (x : Space3)
    (ha : ∀ f ∈ auxFields a, DifferentiableAt ℝ f x)
    (hb : ∀ f ∈ auxFields b, DifferentiableAt ℝ f x)
    (hmetric : ∀ i j, DifferentiableAt ℝ (fun y => z.metric c (Energy.potentials a) y i j) x) :
    densityRates c z (Energy.potentials (a + t • b)) (Energy.multipliers (a + t • b)) x =
      (densityRates c z (Energy.potentials a) (Energy.multipliers a) x).shiftBy
        (densityRatesDirection b x) t := by
  have hY (u : Aux) (i : Axis) : u.1.2 i ∈ auxFields u := auxiliarySlot_mem u (false, some i)
  have hV (u : Aux) (i : Axis) : u.2.2 i ∈ auxFields u := auxiliarySlot_mem u (true, some i)
  have hn (u : Aux) : u.2.1 ∈ auxFields u := auxiliarySlot_mem u (true, none)
  have hu (u : Aux) : u.1.1 ∈ auxFields u := auxiliarySlot_mem u (false, none)
  have hm := densityMomentum_affine c z a b x t (fun i => ha _ (hY _ i)) (fun i => hb _ (hY _ i))
  have hg (k i j : Axis) := entryD_affine c z a b x t k i j (hmetric i j) (hb _ (hu b))
  have hl (i : Axis) := partialD_affine (ha _ (hn a)) (hb _ (hn b)) t i
  have hs (i j : Axis) := partialD_affine (ha _ (hV a j)) (hb _ (hV b j)) t i
  unfold densityRates DensityRates.shiftBy
  rw [hm]
  congr 1
  · funext k i j
    exact hg k i j
  · simp [densityRatesDirection]
  · funext i
    simp [densityRatesDirection]
  · exact funext hl
  · exact funext fun i => funext (hs i)

end QG.Scalar.Geometry
