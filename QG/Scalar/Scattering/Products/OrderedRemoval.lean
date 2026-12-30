import QG.Scalar.Scattering.Products.OrderedCrossing
import QG.Scalar.Scattering.Products.OrderedDouble

/-! Each removal term factors through the incident tensor legs.
Both signs follow from the time convention of the cut derivative. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson

section
variable {H : Hilbert} (S : Sectors H) (T : Op H) (N : ℕ) (h : realFrameSpace)

def orderedRemoval (a r : H.E) : Op H :=
  (orderedInsert (orderedPower S 1 h)).adjoint.comp
    (orderedInsert a + Complex.I • (orderedCrossing S T N).comp (orderedInsert r))

def orderedMerge (r s : H.E) : Op H :=
  (orderedInsert (orderedPower S 1 h)).adjoint.comp
    (orderedInsert (-(orderedOpening S T).adjoint (orderedPure r s)))

theorem orderedMerge_apply (r s v : H.E) :
    orderedMerge S T h r s v =
      ⟪orderedPower S 1 h, -(orderedOpening S T).adjoint (orderedPure r s)⟫_ℂ • v := by
  rw [orderedMerge, ContinuousLinearMap.comp_apply, orderedInsert_apply, orderedInsert_adjoint]

end

variable {c : Constants} {x : Realized c} (p : Packets x) {S : Sectors x.H} {T : Op x.H}
    {A : Shear c} (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
    {m N : ℕ} {f g : Amp}

include hT hF

theorem orderedRemoval_line (h : realFrameSpace) (hg : Amplitude g)
    (hm : m ≤ N) {z : x.H.E} (hz : z ∈ orderedLow S m) :
    orderedRemoval S T N h (p.single g) (orderedShift S g) z =
    pairAmp (configuration h) g • z +
      Complex.I • orderedGenerator p S T N (configuration (orderedLeg A (shift g) h)) z := by
  rw [orderedRemoval, ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul,
    ContinuousLinearMap.comp_apply, orderedInsert_apply, orderedInsert_apply, orderedInsert_adjoint,
    orderedPower_single_pair p S hF h hg, orderedShift, hT.crossing, orderedGenerator,
    orderedLine_config p S T hF hT _ (orderedLow_mono S hm hz)]

theorem orderedRemoval_first (h : realFrameSpace) (hg : Amplitude g)
    (hm : m+2 ≤ N) {z : x.H.E} (hz : z ∈ orderedLow S m) :
    orderedLower S N h (orderedGenerator p S T N g z) =
      orderedGenerator p S T N g (orderedLower S N h z) +
        orderedRemoval S T N h (p.single g) (orderedShift S g) z := by
  rw [orderedGenerator_lower p hT hF hg h hm hz, orderedRemoval_line p hT hF h hg
    (show m ≤ N by omega) hz]

omit hF in
private theorem orderedMerge_shift (h : realFrameSpace) (r s : realFrameSpace) (v : x.H.E) :
    orderedMerge S T h (orderedPower S 1 r) (orderedPower S 1 s) v =
      -(⟪orderedLeg A s h,r⟫_ℝ : ℂ) • v := by
  have he : ⟪h,orderedLeg A r s⟫_ℝ = ⟪orderedLeg A s h,r⟫_ℝ := by
    rw [real_inner_comm, orderedLeg_inner, orderedLeg_inner, A.swap₁ r s h, A.swap₂ s r h]
  rw [orderedMerge_apply, hT.crossed, inner_neg_right, orderedPower_inner, he]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]

theorem orderedRemoval_second (B : WhiteBasis) (h : realFrameSpace)
    (hf : Amplitude f) (hg : Amplitude g) (hm : m+6 ≤ N)
    {z : x.H.E} (hz : z ∈ orderedLow S m) :
    let X := orderedGenerator p S T N f
    let D := orderedRemoval S T N h (p.single g) (orderedShift S g)
    X (D z) = D (X z) + orderedMerge S T h (orderedShift S f) (orderedShift S g) z := by
  intro X D
  have hmn : m ≤ N := by omega
  have hx : X z ∈ orderedLow S (m+2) := orderedGenerator_low p hT hF hf hmn hz
  unfold D
  rw [orderedRemoval_line p hT hF h hg hmn hz,
    orderedRemoval_line p hT hF h hg (show m+2 ≤ N by omega) hx,
    map_add, map_smul, map_smul, orderedShift, orderedShift, orderedMerge_shift hT]
  have he := orderedGenerator_config p hT hF B hf (orderedLeg A (shift g) h) hm hz
  dsimp only at he
  unfold X
  rw [he, smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_assoc]

end QG.Scalar.Scattering
