import QG.Approximation.GramKernels.GaussianWeight

/-! The active Weyl action and the unnormalized Gaussian integral on the given carrier. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

namespace ActivePlane

variable (V D)

def jump (a : PhaseSpace V.dim) : Unitary H H := pushLabel D (V.label a)

theorem weyl (hs : D.S.sigma = sigma) (a b : PhaseSpace V.dim) (x : H.E) :
    V.jump D a (V.jump D b x) =
      phase h ⟪quarter a,b⟫_ℝ • V.jump D (a+b) x := by
  unfold jump pushLabel
  rw [D.S.weyl,hs,V.label_skew,map_add]

theorem cancel_jump (a : PhaseSpace V.dim) (x : H.E) :
    V.jump D a (V.jump D (-a) x) = x := by
  unfold jump pushLabel
  rw [map_neg]
  exact D.S.cancel (.disp _) x

theorem undo_jump (a : PhaseSpace V.dim) (x y : H.E) :
    ⟪V.jump D a x,y⟫_ℂ = ⟪x,V.jump D (-a) y⟫_ℂ := by
  rw [← (V.jump D a).inner_map_map x,V.cancel_jump]

theorem jump_regular (hs : Preserved (current D) (regularSet D.energy))
    (hx : x ∈ regularSet D.energy) (a : PhaseSpace V.dim) :
    V.jump D a x ∈ regularSet D.energy := hs.move _ hx

def packet (x : H.E) (a : PhaseSpace V.dim) := (weightG h a : ℂ) • V.jump D a x

def average (x : H.E) := ∫ a, V.packet D x a

theorem packet_norm (x : H.E) (a : PhaseSpace V.dim) :
    ‖V.packet D x a‖ = weightG h a * ‖x‖ := by
  rw [packet,norm_smul,LinearIsometryEquiv.norm_map,Complex.norm_real,
    Real.norm_of_nonneg (weightG_pos ..).le]

theorem packet_cont (hs : ∀ x, Continuous fun z => pushLabel D z x) (x : H.E) :
    Continuous (V.packet D x) :=
  (Complex.continuous_ofReal.comp (weightG_continuous h)).smul ((hs x).comp V.label.continuous)

theorem packet_int (hs : ∀ x, Continuous fun z => pushLabel D z x) (x : H.E) :
    Integrable (V.packet D x) :=
  ((weightG_int D.S.hbar_pos).mul_const ‖x‖).mono' (V.packet_cont D hs x).aestronglyMeasurable
    (Eventually.of_forall fun a => (V.packet_norm D x a).le)

end ActivePlane
end QG.Approximation
