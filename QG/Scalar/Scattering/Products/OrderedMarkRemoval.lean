import QG.Scalar.Scattering.Products.OrderedMark
import QG.Scalar.Scattering.Products.OrderedRemovalLinear
import QG.Scalar.Scattering.Products.MarkSingle

/-! The one- and two-removal commutators for all three physical marks. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private realAmplitude_valid imagAmplitude_valid from QG.Scalar.Scattering.Products.MarkComplex

variable {c : Constants} {x : Realized c} (p : Packets x)
  {S : Sectors x.H} {T : Op x.H} {A : Shear c} {N m : ℕ} {f g : Amp}

private theorem orderedMark_induction (S : Sectors x.H) (T : Op x.H) (N : ℕ)
    (j : MarkKind) (hg : Amplitude g) (P : Op x.H → x.H.E → x.H.E → Prop)
    (hadd : ∀ X a r Y b s, P X a r → P Y b s → P (X+Y) (a+b) (r+s))
    (hsmul : ∀ (d : ℂ) X a r, P X a r → P (d • X) (d • a) (d • r))
    (hline : ∀ u, Amplitude u → P (orderedGenerator p S T N u) (p.single u) (orderedShift S u)) :
    P (orderedMark p S T N j g) (p.single g) (markComplex j (orderedShift S) g) := by
  have hc (u : Amp) (hu : Amplitude u) :
      P (markComponent j (orderedGenerator p S T N) u)
        (markComponent j p.single u) (markComponent j (orderedShift S) u) := by
    have hi := hsmul (-Complex.I) _ _ _ (hline _ (amplitude_smul Complex.I hu))
    cases j with
    | real => exact hline u hu
    | imaginary => exact hi
    | both =>
      simp only [markComponent, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact hsmul _ _ _ _ (hadd _ _ _ _ _ _ (hline u hu) hi)
  rw [← markComplex_single p j hg]
  exact hadd _ _ _ _ _ _ (hc _ (realAmplitude_valid hg))
    (hsmul Complex.I _ _ _ (hc _ (imagAmplitude_valid hg)))

variable (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)

include hT hF

theorem orderedMark_first (h : realFrameSpace) (j : MarkKind) (hg : Amplitude g)
    (hm : m+2 ≤ N) {v : x.H.E} (hv : v ∈ orderedLow S m) :
    orderedLower S N h (orderedMark p S T N j g v) =
      orderedMark p S T N j g (orderedLower S N h v) +
        orderedRemoval S T N h (p.single g) (markComplex j (orderedShift S) g) v := by
  apply orderedMark_induction p S T N j hg (fun X a r =>
    orderedLower S N h (X v) = X (orderedLower S N h v) + orderedRemoval S T N h a r v)
  · intro X a r Y b s hX hY
    rw [orderedRemoval_add, add_apply, map_add, hX, hY, add_apply, add_apply, add_add_add_comm]
  · intro d X a r hX
    rw [orderedRemoval_smul, smul_apply, map_smul, hX, smul_add, smul_apply, smul_apply]
  · exact fun _ hu => orderedRemoval_first p hT hF h hu hm hv

theorem orderedMark_second (B : WhiteBasis) (h : realFrameSpace)
    (i j : MarkKind) (hf : Amplitude f) (hg : Amplitude g)
    (hm : m+6 ≤ N) {v : x.H.E} (hv : v ∈ orderedLow S m) :
    let X := orderedMark p S T N i f
    let D := orderedRemoval S T N h (p.single g) (markComplex j (orderedShift S) g)
    X (D v) = D (X v) + orderedMerge S T h
      (markComplex i (orderedShift S) f) (markComplex j (orderedShift S) g) v := by
  let D := orderedRemoval S T N h (p.single g) (markComplex j (orderedShift S) g)
  apply orderedMark_induction p S T N i hf (fun X _ r =>
    X (D v) = D (X v) + orderedMerge S T h r (markComplex j (orderedShift S) g) v)
  · intro X a r Y b s hX hY
    rw [orderedMerge_add_left, add_apply, hX, hY, add_apply, map_add, add_apply, add_add_add_comm]
  · intro d X a r hX
    rw [orderedMerge_smul_left, smul_apply, hX, smul_add, smul_apply, map_smul, smul_apply]
  intro u hu
  let X := orderedGenerator p S T N u
  apply orderedMark_induction p S T N j hg (fun _ b s =>
    X (orderedRemoval S T N h b s v) =
      orderedRemoval S T N h b s (X v) + orderedMerge S T h (orderedShift S u) s v)
  · intro Y a r Z b s hY hZ
    rw [orderedRemoval_add, orderedMerge_add_right, add_apply, map_add, hY, hZ,
      add_apply, add_apply, add_add_add_comm]
  · intro d Y b s hY
    rw [orderedRemoval_smul, orderedMerge_smul_right, smul_apply, map_smul, hY,
      smul_add, smul_apply, smul_apply]
  · exact fun _ hw => orderedRemoval_second p hT hF B h hu hw hm hv

end QG.Scalar.Scattering
