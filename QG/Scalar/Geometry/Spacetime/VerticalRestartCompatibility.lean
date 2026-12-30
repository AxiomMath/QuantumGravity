import QG.Scalar.Geometry.Spacetime.VerticalBoundarySmooth
import QG.Scalar.Geometry.Spacetime.CausalSeedRestriction
import QG.Scalar.Geometry.Spacetime.ConnectedODEUniqueness

/-! Agreement of a local restart isometry with the transported boundary
state on a cylinder and compatibility on both corresponding overlaps. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

theorem OpenComparison.eqOn_of_restart_orbits {c : Constants} {A B : Wait}
    (P : OpenComparison A B) (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hAt : ∀ p ∈ P.source, p.1 ∈ A.times) (hBt : ∀ q ∈ P.target, q.1 ∈ B.times)
    (hBs : ∀ q ∈ P.target, (B.metric q)ᵀ = B.metric q)
    {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {O : Set Space3}
    {H : Four → Four} {V : Four → VerticalState} {f : Space3 → ℝ}
    (hSub : I ×ˢ O ⊆ P.source) (hf : ∀ w ∈ O, f w ∈ I)
    (hInit : ∀ w ∈ O, P.verticalState (f w,w) = V (f w,w))
    (hImg : EqOn H (fun q => (V q).2.1) (I ×ˢ O))
    (hOrbit : ∀ s r, (s,r) ∈ I ×ˢ O →
      HasDerivAt (fun t => V (t,r)) (verticalTransportField A B (V (s,r))) s) :
    EqOn P.toFun H (I ×ˢ O) := by
  rintro ⟨t,r⟩ ⟨ht,hr⟩
  have hP (s : ℝ) (hs : s ∈ I) :
      ∀ᶠ w in 𝓝 s, HasDerivAt (fun t => P.verticalState (t,r))
        (verticalTransportField A B (P.verticalState (w,r))) w :=
    (show ∀ᶠ w in 𝓝 s, w ∈ I from hI.mem_nhds hs).mono fun w hw =>
      P.verticalState_hasDerivAt hA hB hAt hBt hBs (hSub ⟨hw,hr⟩)
  have hV (s : ℝ) (hs : s ∈ I) :
      ∀ᶠ w in 𝓝 s, HasDerivAt (fun t => V (t,r)) (verticalTransportField A B (V (w,r))) w :=
    (show ∀ᶠ w in 𝓝 s, w ∈ I from hI.mem_nhds hs).mono fun w hw => hOrbit w r ⟨hw,hr⟩
  have hF (s : ℝ) (hs : s ∈ I) : ContDiffAt ℝ 1 (verticalTransportField A B) (P.verticalState (s,r)) :=
    verticalTransportField_contDiffAt hA hB 1 (hAt _ (hSub ⟨hs,hr⟩))
      (hBt _ (P.maps (hSub ⟨hs,hr⟩)))
  have h := ode_eqOn_of_preconnected hIc hP hV (fun s hs _ => hF s hs)
    (hf r hr) (hInit r hr) ht
  exact (congrArg (fun v : VerticalState => v.2.1) h).trans (hImg ⟨ht,hr⟩).symm

/-- The inverse boundary extension keeps every point in the target overlap
inside the corresponding source cylinder. This transfers agreement in
both directions after restricting the restart map. -/
theorem Identification.compatible_restart_restriction {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (P : OpenComparison A B) {U W : Set Four} (hU : IsOpen U) (hW : IsOpen W)
    (hUP : U ⊆ P.source) (hWP : W ⊆ P.target) {H K : Four → Four}
    (hEq : EqOn P.toFun H U) (hH : EqOn H F.toFun (U ∩ F.source))
    (hK : EqOn K F.invFun (W ∩ F.target)) (hKW : MapsTo K W U) :
    (OpenComparison.ofIdentification F).Compatible (P.restrictOpen hU hW hUP hWP) := by
  let Q := P.restrictOpen hU hW hUP hWP
  constructor
  · intro p hp
    exact (hH ⟨hp.2.1,hp.1⟩).symm.trans (hEq hp.2.1).symm
  · intro q hq
    have hInvU : F.invFun q ∈ U := hK ⟨hq.2.1,hq.1⟩ ▸ hKW hq.2.1
    have hInvF := F.invMaps hq.1
    have hr : P.toFun (F.invFun q) = q :=
      (hEq hInvU).trans ((hH ⟨hInvU,hInvF⟩).trans (F.rightInv hq.1))
    change F.invFun q = P.invFun q
    exact (P.leftInv (hUP hInvU)).symm.trans (congrArg P.invFun hr)

end QG.Scalar.Geometry
