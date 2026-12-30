import QG.Scalar.Integration.Charts.FrozenMarkedDevelopment
import QG.Scalar.Fields.Peierls.WaitEulerLagrange

/-! Conservation of the covariant current of the two actual frozen lines. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange QG.Scalar.Fields
open private parameterRate_smooth from QG.Scalar.Integration.Charts.HomogeneousSliceCurrent

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old₁ new₁ old₂ new₂ : Set Four} {p : Four}

/-- Each frozen spacetime tangent is smooth and symmetric on its original
regular overlap. -/
theorem frozenMarkedRate_regular (F : ConstrainedFamily c Z u old₁ new₁ p) :
    let U := developmentParameterRate (frozenMarkedDevelopment F)
    (∀ i j, ContDiffOn ℝ ∞ (fun q => U.1 q i j) new₁) ∧
      ContDiffOn ℝ ∞ U.2 new₁ ∧ ∀ q ∈ new₁, (U.1 q).IsSymm := by
  let A := frozenMarkedDevelopment F
  obtain ⟨O, hO, hBase, hg, hφ, hSym, _, _⟩ := frozenMarkedDevelopment_regularFamily F
  refine ⟨fun i j => parameterRate_smooth hO (hg i j) hBase,
    parameterRate_smooth hO hφ hBase, fun q hq => ?_⟩
  have hn : ∀ᶠ a : ℝ in 𝓝 0, (a,q) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (hO.mem_nhds (hBase hq))
  apply Matrix.ext
  intro i j
  exact Filter.EventuallyEq.deriv_eq (hn.mono fun a ha => (hSym (a,q) ha).apply i j)

/-- Both variations use the same pulled-back central solution and original
marked time. Their exact Lagrange current is divergence free on the
intersection of the two regular spacetime domains. -/
theorem frozenMarked_current_conserved (F : ConstrainedFamily c Z u old₁ new₁ p)
    (T : ConstrainedFamily c Z u old₂ new₂ p) :
    let K := pullback u Z
    let U := developmentParameterRate (frozenMarkedDevelopment F)
    let V := developmentParameterRate (frozenMarkedDevelopment T)
    let J := einsteinScalarLagrangeCurrent c K.1 K.2 U V
    (∀ a, ContDiffOn ℝ ∞ (J a) (new₁ ∩ new₂)) ∧
      ∀ q ∈ new₁ ∩ new₂, (∑ a, d4 (J a) a q) = 0 := by
  let K := pullback u Z
  let U := developmentParameterRate (frozenMarkedDevelopment F)
  let V := developmentParameterRate (frozenMarkedDevelopment T)
  let J := einsteinScalarLagrangeCurrent c K.1 K.2 U V
  let S := new₁ ∩ new₂
  have hF := ProperGauge.baseOverlap F
  have hT := ProperGauge.baseOverlap T
  have hS : IsOpen S := hF.newOpen.inter hT.newOpen
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => K.1 q i j) S :=
    contDiffOn_infty.mpr fun n => (hF.moved.metric i j n).mono inter_subset_left
  have hφ : ContDiffOn ℝ ∞ K.2 S :=
    contDiffOn_infty.mpr fun n => (hF.moved.scalar n).mono inter_subset_left
  have hSig (q : Four) (hq : q ∈ S) := hF.moved.signature q hq.1
  obtain ⟨hu, huφ, huS⟩ := frozenMarkedRate_regular F
  obtain ⟨hv, hvφ, hvS⟩ := frozenMarkedRate_regular T
  have hU (i j : Index) : ContDiffOn ℝ ∞ (fun q => U.1 q i j) S :=
    (hu i j).mono inter_subset_left
  have hV (i j : Index) : ContDiffOn ℝ ∞ (fun q => V.1 q i j) S :=
    (hv i j).mono inter_subset_right
  have hUφ : ContDiffOn ℝ ∞ U.2 S := huφ.mono inter_subset_left
  have hVφ : ContDiffOn ℝ ∞ V.2 S := hvφ.mono inter_subset_right
  refine ⟨fun a => einsteinScalarLagrangeCurrent_smooth hS hg
    (fun q hq => (hSig q hq).2.2) hφ hU hUφ hV hVφ a, ?_⟩
  intro q hq
  obtain ⟨_, _, hBase, _, _, _, _, hEq⟩ := frozenMarkedDevelopment_regularFamily F
  have hSol : fieldEq c K.1 K.2 q = 0 := by
    simpa only [frozenMarkedDevelopment_zero] using hEq (0,q) (hBase hq.1)
  have hE := einsteinScalar_euler_lagrange_at_solution (c := c) hS hg
    (fun q hq => (hSig q hq).1) (fun q hq => (hSig q hq).2.2) hφ
    hU hUφ (fun q hq => huS q hq.1) hV hVφ (fun q hq => hvS q hq.2) hq hSol
  have hEu := frozenMarkedDevelopment_homogeneous F hq.1
  have hEv := frozenMarkedDevelopment_homogeneous T hq.2
  simpa [reciprocityPairDensity, contract, hEu.1, hEu.2, hEv.1, hEv.2, J, K, U, V] using hE.symm

end QG.Scalar.Integration
