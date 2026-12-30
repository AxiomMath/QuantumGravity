import QG.Approximation.GramKernels.PlaneGraphs
import Mathlib.Analysis.Fourier.Inversion

/-! Conjugating the Gaussian integral gives every frequency of the lifted vector, with the same physical Planck constant as the field. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open scoped FourierTransform
open QG.Boson.Removal

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

def modulation {n : ℕ} (w a : PhaseSpace n) : ℂ :=
  Complex.exp ((-2 * Real.pi * ⟪a,w⟫_ℝ : ℝ) * Complex.I)

theorem modulation_int {n : ℕ} {f : PhaseSpace n → H.E}
    (hf : Integrable f) (hc : Continuous f) (w : PhaseSpace n) :
    Integrable fun a => modulation w a • f a := by
  refine hf.norm.mono' ((show Continuous (modulation w) by unfold modulation; fun_prop).smul
    hc).aestronglyMeasurable ?_
  filter_upwards with a
  simp [modulation,norm_smul,Complex.norm_exp]

namespace ActivePlane

variable (V D)

def frequency {n : ℕ} (h : ℝ) (w : PhaseSpace n) := (-(2*Real.pi*h)) • quarter w

def orbitPoint (x : H.E) (w : PhaseSpace V.dim) :=
  V.jump D (frequency h w) (V.average D (V.jump D (-frequency h w) x))

theorem rotate_jump (hs : D.S.sigma = sigma) (x : H.E) (u a : PhaseSpace V.dim) :
    V.jump D u (V.jump D a (V.jump D (-u) x)) =
      phase h (2*⟪quarter u,a⟫_ℝ) • V.jump D a x := by
  rw [V.weyl D hs,V.weyl D hs,smul_smul,show u+a+ -u = a by abel,
    map_add,inner_add_left,inner_neg_right,inner_neg_right,quarter_diag,
    quarter_skew a u]
  congr 1
  rw [phase_temp,phase_temp,phase_temp,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem rotate_freq (hh : 0 < h) {n : ℕ} (w a : PhaseSpace n) :
    phase h (2*⟪quarter (frequency h w),a⟫_ℝ) = modulation w a := by
  rw [frequency,map_smul,quarter_sq,real_inner_smul_left,inner_neg_left,real_inner_comm a w,
    modulation]
  unfold phase
  push_cast
  congr 1
  have hp : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem orbit_packet (hs : D.S.sigma = sigma)
    (hc : ∀ x, Continuous fun z => pushLabel D z x) (x : H.E) (w : PhaseSpace V.dim) :
    V.orbitPoint D x w = ∫ a, modulation w a • V.packet D x a := by
  let U := (V.jump D (frequency h w)).toLinearIsometry.toContinuousLinearMap
  change U (∫ a, V.packet D (V.jump D (-frequency h w) x) a) = _
  rw [← U.integral_comp_comm (V.packet_int D hc _)]
  apply integral_congr_ae
  filter_upwards with a
  change V.jump D (frequency h w) _ = _
  rw [packet,map_smul,V.rotate_jump D hs,rotate_freq D.S.hbar_pos,packet,smul_comm]

theorem orbit_graph (hs : D.S.sigma = sigma) (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (ha : SmoothActions D D.energy) (hg : ExpGrowth D) (hx : x ∈ regularSet D.energy)
    (p : ℕ) (w : PhaseSpace V.dim) :
    Graph (D.energy.power p) (V.orbitPoint D x w) (𝓕 (V.lifted D p x) w) := by
  rw [graphInverse_iff D.positive p,Real.fourier_eq',V.orbit_packet D hs hc]
  have hi := modulation_int (H := H) (V.lifted_int D ha hg hx p) (V.lifted_cont D ha hx p) w
  erw [← (graphInverse D.energy p).integral_comp_comm hi]
  simp_rw [map_smul,V.invert_lifted D ha hx]

end ActivePlane
end QG.Approximation
