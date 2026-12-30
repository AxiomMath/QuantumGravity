import QG.Approximation.GramKernels.WordProbe

/-! Write the vacuum quadratic form and the Weyl phase using one ordered bilinear form. The left argument of the scalar product is conjugate-linear. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

abbrev FormPair := Label →ₗ[ℝ] Label →ₗ[ℝ] ℂ

variable {ι : Type} {H : Hilbert} {A : Snapshot H} {G : FormPair}
    {x y : H.E} {z : ι → Label} {a b : Label}

def twist (G : FormPair) (a b : Label) := Complex.exp (G a b - G b a)

def shared (G : FormPair) (a b : Label) := Complex.exp (G a a + G b b - 2*G a b)

def readings (G : FormPair) (z : ι → Label) (a b : Label) : Scores ι :=
  (fun i => 2*(G (z i) b - G a (z i)),fun i j => G (z i) (z j))

def vacuumPair (A : Snapshot H) (G : FormPair) (x y : H.E) : Prop :=
  ∀ z, ⟪x,A.W z y⟫_ℂ = Complex.exp (G z z) * ⟪x,y⟫_ℂ

structure WeylLaw (A : Snapshot H) (G : FormPair) : Prop where
  inverse : ∀ z x, A.W z (A.W (-z) x) = x
  product : ∀ z w x, A.W z (A.W w x) = twist G z w • A.W (z+w) x
  field : ∀ z x y, Graph (A.X z) x y →
    HasDerivAt (fun t : ℝ => A.W (t • z) x) (Complex.I • y) 0
  symm : ∀ z, (A.X z).IsFormalAdjoint (A.X z)

theorem readings_turn (G : FormPair) (z : ι → Label) (a b : Label) (i) (t : ℝ) :
    readings G z (a - t • z i) b = Script.turn (readings G z a b) i t := by
  refine Prod.ext ?_ rfl
  funext j
  simp [readings,Script.turn,Complex.real_smul]
  ring

theorem shared_scale (G : FormPair) (z : ι → Label) (a b : Label) (i) (t : ℝ) :
    twist G (-a) (t • z i) * shared G (a-t • z i) b =
      shared G a b * Script.scale (readings G z a b) i t := by
  simp only [twist,shared,Script.scale,readings,← Complex.exp_add]
  congr 1
  simp only [map_smul,map_neg,map_sub,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,Complex.real_smul]
  ring

namespace WeylLaw

variable (law : WeylLaw A G)
include law

theorem undo (z : Label) (x y : H.E) : ⟪A.W z x,y⟫_ℂ = ⟪x,A.W (-z) y⟫_ℂ := by
  rw [← (A.W z).inner_map_map x,law.inverse]

theorem start (hv : vacuumPair A G x y) (a b : Label) :
    ⟪A.W a x,A.W b y⟫_ℂ = shared G a b * ⟪x,y⟫_ℂ := by
  rw [law.undo,law.product,inner_smul_right,hv,← mul_assoc,twist,shared,← Complex.exp_add]
  congr 2
  simp only [map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply]
  ring

theorem shift (x y : H.E) (a b : Label) :
    ⟪A.W a x,A.W b y⟫_ℂ = twist G (-a) b * ⟪A.W (a-b) x,y⟫_ℂ := by
  rw [law.undo,law.product,inner_smul_right,law.undo,show -(a-b) = -a+b by abel]

end WeylLaw
end QG.Approximation
