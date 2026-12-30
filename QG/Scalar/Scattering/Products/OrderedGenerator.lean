import QG.Scalar.Scattering.Products.OrderedLine
import QG.Scalar.Scattering.Products.OrderedBracket

/-! The finite-occupation derivative and its commutator with a
single annihilator. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

theorem orderedLower_low {H : Hilbert} (S : Sectors H) (N : ℕ)
    (h : realFrameSpace) (v : H.E) : orderedLower S N h v ∈ orderedLow S N := by
  intro m hm
  have he : (orderedCount S m).comp (orderedLower S N h) = 0 := by
    apply onTotal (config_total S)
    intro u
    rw [ContinuousLinearMap.comp_apply, orderedLower, sum_apply, map_sum, zero_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hmk : m ≠ k := by have := Finset.mem_range.mp hk; omega
    rw [ContinuousLinearMap.comp_apply, orderedSplit_exp, orderedInsert_adjoint,
      map_smul]
    simp only [orderedPower, orderedCount_count, ite_eq_right hmk, smul_zero]
  exact DFunLike.congr_fun he v

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H) (T : Op x.H)

def orderedGenerator (N : ℕ) (g : Amp) : Op x.H := orderedAct (orderedLine p S T g) N

variable {S T} {A : Shear c} (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
  {N m : ℕ} {g : Amp}

include hT hF

theorem orderedGenerator_low (hg : Amplitude g)
    (hm : m ≤ N) {z : x.H.E} (hz : z ∈ orderedLow S m) :
    orderedGenerator p S T N g z ∈ orderedLow S (m+2) :=
  (orderedLine_expansion p S T hF hT hg).act_low hm hz

theorem orderedGenerator_lower (hg : Amplitude g) (r : realFrameSpace)
    (hm : m+2 ≤ N) {z : x.H.E} (hz : z ∈ orderedLow S m) :
    orderedLower S N r (orderedGenerator p S T N g z) =
      orderedGenerator p S T N g (orderedLower S N r z) +
        (pairAmp (configuration r) g • z +
          Complex.I • orderedGenerator p S T N (configuration (orderedLeg A (shift g) r)) z) :=
  (orderedLine_expansion p S T hF hT hg).lower_line hg r
    (orderedLine_expansion p S T hF hT (config_valid _)) hm hz

end QG.Scalar.Scattering
