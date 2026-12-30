import QG.Approximation.GramKernels.PlaneMoves
import QG.Approximation.GramKernels.GraphGrowth

/-! The active Gaussian integral on every energy graph. Commute the bounded inverse power through the integral to identify the graph. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

open QG.Boson.Removal

namespace ActivePlane

variable (V D)

def lifted (p : ℕ) (x : H.E) (a : PhaseSpace V.dim) :=
  (weightG h a : ℂ) • applied (D.energy.power p) (V.jump D a x)

theorem jump_graph (hs : SmoothActions D D.energy) (hx : x ∈ regularSet D.energy) (p : ℕ) :
    Continuous fun a => applied (D.energy.power p) (V.jump D a x) := by
  obtain ⟨y,hy,hz⟩ := hs.disp V.label.continuous (regular_constant hx) p
  exact hy.congr fun a => (applied_eq (hz a)).symm

theorem lifted_cont (hs : SmoothActions D D.energy) (hx : x ∈ regularSet D.energy) (p : ℕ) :
    Continuous (V.lifted D p x) :=
  (Complex.continuous_ofReal.comp (weightG_continuous h)).smul (V.jump_graph D hs hx p)

theorem lifted_int (hs : SmoothActions D D.energy) (hg : ExpGrowth D)
    (hx : x ∈ regularSet D.energy) (p : ℕ) : Integrable (V.lifted D p x) := by
  obtain ⟨l,K,R,hK,hR,hb⟩ := hg p x hx
  let U := (gauge l).comp V.label
  apply ((exp_weight_int D.S.hbar_pos (K * ‖U‖)).mul_const R).mono'
    (V.lifted_cont D hs hx p).aestronglyMeasurable
  filter_upwards with a
  rw [lifted,norm_smul,Complex.norm_real,Real.norm_of_nonneg (weightG_pos ..).le,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hb (V.label a)).trans ?_) (weightG_pos ..).le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (U.le_opNorm a) hK)) hR

theorem invert_lifted (hs : SmoothActions D D.energy) (hx : x ∈ regularSet D.energy)
    (p : ℕ) (a : PhaseSpace V.dim) :
    graphInverse D.energy p (V.lifted D p x a) = V.packet D x a := by
  rw [lifted,packet,map_smul]
  exact congrArg _ ((graphInverse_iff D.positive p _ _).mp
    (reg_graph (V.jump_regular D (smooth_preserved hs) hx a) _)).symm

theorem average_graph (hs : SmoothActions D D.energy) (hg : ExpGrowth D)
    (hx : x ∈ regularSet D.energy) (p : ℕ) :
    Graph (D.energy.power p) (V.average D x) (∫ a, V.lifted D p x a) := by
  rw [graphInverse_iff D.positive p,← (graphInverse D.energy p).integral_comp_comm
    (V.lifted_int D hs hg hx p)]
  simp_rw [V.invert_lifted D hs hx,average]

theorem average_regular (hs : SmoothActions D D.energy) (hg : ExpGrowth D)
    (hx : x ∈ regularSet D.energy) : V.average D x ∈ regularSet D.energy :=
  fun p => ⟨_,V.average_graph D hs hg hx p⟩

end ActivePlane
end QG.Approximation
