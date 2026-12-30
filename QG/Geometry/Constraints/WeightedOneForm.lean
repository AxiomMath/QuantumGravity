import QG.Geometry.Constraints.WeightedCharges
import QG.Geometry.Hamiltonian.FlatKinetic

/-! The canonical one-form paired with a Schwartz variation on the weighted space. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

def Fields.canonicalDensity (z : Fields) (c : Constants) (p : Potentials) (v : Slice)
    (du : Function3) (x : Space3) : ℝ :=
  z.pi x * v.2 x + ∑ i, ∑ j, z.momentum c p x i j *
    (du x * kr i j + c.kappa * v.1.val i j x)

def Fields.flatPair (z : Fields) (v : Slice) (x : Space3) : ℝ :=
  z.pi x * v.2 x + ∑ i, ∑ j, z.p i j x * v.1.val i j x

private theorem weighted_momentum_trace {z : Fields} (ht : TensorTT z.p)
    (c : Constants) (p : Potentials) (x : Space3) : ∑ i, z.momentum c p x i i = 0 := by
  simp [Fields.momentum, kr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ht.trace, Axis]
  ring

private theorem weighted_canonical_eq {z : Fields} (ht : TensorTT z.p) (c : Constants)
    (p : Potentials) (v : Slice) (du : Function3) (x : Space3) :
    z.canonicalDensity c p v du x = z.flatPair v x +
      c.kappa * (∑ i, ∑ j, v.1.val i j x * longitudinal p.Y i j x) := by
  have hcancel : (∑ i, ∑ j, z.momentum c p x i j * (du x * kr i j)) = 0 := by
    simp [kr, ← Finset.sum_mul, weighted_momentum_trace ht]
  have hpair (i j : Axis) : z.momentum c p x i j * (c.kappa * v.1.val i j x) =
      z.p i j x * v.1.val i j x + c.kappa * (v.1.val i j x * longitudinal p.Y i j x) := by
    have hsplit : z.momentum c p x i j = z.p i j x / c.kappa + longitudinal p.Y i j x := by
      simp only [Fields.momentum, Matrix.of_apply, longitudinal, divergence]
      ring
    rw [hsplit, add_mul, ← mul_assoc (z.p i j x / c.kappa), div_mul_cancel₀ _ (kappa_pos c).ne']
    ring
  simp only [Fields.canonicalDensity, Fields.flatPair, mul_add, Finset.sum_add_distrib,
    hcancel, zero_add, hpair, ← Finset.mul_sum]
  ring

private theorem weighted_test_pair {s : ℕ} (U : Sob (s+2) 1) (g : Test) :
    Integrable (fun x => sobValue (s+1) 1 U x * g x) := by
  have h : Falls 7 (sobValue (s+1) 1 U) := sobValue_falls _ _ U
  exact (Falls.mul (d := 7) (e := 7) (f := sobValue (s+1) 1 U) (g := g)
    h (test_falls 1 g)).integrable (by decide)

theorem weighted_one_form {s : ℕ} {Z : FreeData s} (c : Constants) (u : Unknown s)
    (ht : (readData Z).IsTT) (v : Slice) (du : Function3) :
    let z := readData Z
    let p := readPotential u
    Integrable (z.canonicalDensity c p v du) ∧ Integrable (z.flatPair v) ∧
      (∫ x, z.canonicalDensity c p v du x) = ∫ x, z.flatPair v x := by
  intro z p
  have hY (i : Axis) : EndField (p.Y i) := by
    refine ⟨(readPotential_smooth u).2 i, sobValue_falls _ _ (u.2 i), fun j => ?_⟩
    change Falls 7 (partialD (sobValue (s+2) 0 (u.2 i)) j)
    rw [sobValue_deriv]
    exact sobValue_falls _ _ _
  obtain ⟨hL, hLzero⟩ := tt_longitudinal_pair v.1 hY
  have hflat : Integrable (z.flatPair v) :=
    (weighted_test_pair Z.2.2 v.2).fun_add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        weighted_test_pair (Z.2.1 i j) (v.1.val i j))
  rw [funext (weighted_canonical_eq ht.2 c p v du)]
  refine ⟨hflat.fun_add (hL.const_mul _), hflat, ?_⟩
  rw [integral_add hflat (hL.const_mul _), integral_const_mul, hLzero, mul_zero, add_zero]

end QG.Geometry
