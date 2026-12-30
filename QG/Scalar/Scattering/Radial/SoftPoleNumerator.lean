import QG.Scalar.Scattering.Trees.Vertices.FastFiveInputs
import QG.Scalar.Scattering.Trees.Vertices.FastPairSource
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRicci
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTT

/-! The zero-momentum soft pole on both hard species, before division
by the signed mass of the pair. The gauge is for the hard leg. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem softMetricFactor {v : ℂ} (hv : v ≠ 0) (p y : Index → ℂ)
    (H : CTensor) (Q : ℂ) :
    v • ((-(2 / v ^ 2)) • (((2 : ℂ)⁻¹ * Q) • (v • H) + flatGauge p y)) =
      (-Q) • H + flatGauge p ((-(2 / v)) • y) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, flatGauge, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp
  ring

/-- With the soft TT mode on slot b, the residue numerator on a has
one common coefficient on the metric and scalar components of the hard
mode. No angular or inverse-mass bound enters the symbol identity. -/
theorem softPoleNumerator (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hn : ∀ a, minkowski (k a) (k a) = 0)
    (h : ∀ a, CovariantScreen (k a) (u a).1) {a b : ι} (hab : a ≠ b)
    (hk : k b = 0) (l : Space3) (i j : Axis) (hu : u b = basisMode l (.inl (i,j))) :
    ∃ y : Index → ℂ, pairSeedNumerator c k u {a,b} =
      ((c.vertex : ℂ) * (TTproject l (Matrix.of fun d e => (k a).2 d * (k a).2 e) i j : ℝ)) • u a +
        (flatGauge (derivativeMultiplier k {a}) y, 0) := by
  let p := derivativeMultiplier k {a}
  let v : ℂ := c.vertex
  let H := v • (u a).1
  let K := v • (u b).1
  let Q := ∑ d, ∑ e, flatRaise K d e * p d * p e
  have hv : v ≠ 0 := by
    change (c.vertex : ℂ) ≠ 0
    exact_mod_cast (vertex_pos c).ne'
  have hs (d : ι) := (h d).1
  have ht (d : ι) : flatTrace (u d).1 = 0 := (h d).2.1
  have hd (d : ι) (r : Index) : flatDivergence (derivativeMultiplier k {d}) (u d).1 r = 0 := by
    rw [flatDivergence_multiplier_singleton, (h d).2.2, mul_zero]
  have he (d : ι) : wardEuler c k (jetSeed u) {d} = 0 :=
    seedEuler_null c k u d (hn d) (hs d) (ht d) (h d).2.2
  have hq : derivativeMultiplier k {b} = 0 := by
    ext d
    simp [derivativeMultiplier, hk, minkowski]
  have hsymm (d : ι) (r s : Index) : (v • (u d).1) r s = (v • (u d).1) s r := by
    rw [Matrix.smul_apply, Matrix.smul_apply, hs d]
  have htr (d : ι) : flatTrace (v • (u d).1) = 0 := by rw [flatTrace_smul, ht, mul_zero]
  obtain ⟨y, hy⟩ := softRicci_zero p H K (hsymm a) (hsymm b) (htr a) (htr b)
    (fun r => by rw [flatDivergence_smul, hd a, mul_zero])
  have hsft : -Q =
      (c.vertex : ℂ) * (TTproject l (Matrix.of fun d e => (k a).2 d * (k a).2 e) i j : ℝ) := by
    unfold Q K
    rw [hu]
    exact softTT_symbol c k a l i j
  refine ⟨(-(2 / v)) • y, ?_⟩
  rw [← hsft]
  apply Prod.ext
  · have hzero : pairScalarGradient p 0 (u a).2 (u b).2 = 0 := by
      ext d e
      simp [pairScalarGradient]
    rw [pairSeedNumerator_metric c k u hab he hs ht hd, hq, hzero, smul_zero, add_zero, hy]
    exact softMetricFactor hv p y (u a).1 Q
  · rw [pairSeedNumerator_scalar c k u hab he hs ht hd, hq]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_mul, zero_sub,
      Prod.snd_add, add_zero]
    change -(Q * (u a).2) = -Q * (u a).2
    rw [neg_mul]

end QG.Scalar.Scattering
