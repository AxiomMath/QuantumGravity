import QG.Scalar.Geometry.Spacetime.IsometrySliceJet
import QG.Scalar.Geometry.Spacetime.IsometryUniqueness

/-! Uniqueness of comparison maps along connected traces to the marked slice. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

private theorem continuousOn_fderiv_of_smooth {S : Set Four} (hS : IsOpen S)
    {f : Four → Four} (hf : ContDiffOn ℝ 2 f S) : ContinuousOn (fderiv ℝ f) S := by
  intro p hp
  exact ((hf.contDiffAt (hS.mem_nhds hp)).fderiv_right (m := 1) (by norm_num))
    |>.continuousAt.continuousWithinAt

/-- Agreement of value and derivative at one point propagates across a
preconnected set in the intersection of the two open isometry domains. -/
theorem OpenComparison.eqOn_of_preconnected {A B : Wait} (F G : OpenComparison A B)
    (hA : ∀ x ∈ F.source ∪ G.source, (A.metric x).det ≠ 0)
    (hAg : ∀ i j, ContDiffOn ℝ 2 (fun x => A.metric x i j) (F.source ∩ G.source))
    (hB : ∀ y ∈ F.target ∪ G.target, (B.metric y).det ≠ 0)
    (hBs : ∀ y ∈ F.target ∪ G.target, (B.metric y)ᵀ = B.metric y)
    (hBg : ∀ i j, ContDiffOn ℝ 2 (fun y => B.metric y i j) (F.target ∪ G.target))
    {S : Set Four} (hS : IsPreconnected S) (hsub : S ⊆ F.source ∩ G.source)
    {p : Four} (hp : p ∈ S) (hp₀ : F.toFun p = G.toFun p)
    (hp₁ : fderiv ℝ F.toFun p = fderiv ℝ G.toFun p) : Set.EqOn F.toFun G.toFun S := by
  let J : OpenComparison A B → S → Four × (Four →L[ℝ] Four) :=
    fun P x => (P.toFun x, fderiv ℝ P.toFun x)
  have hJ (P : OpenComparison A B) (hP : S ⊆ P.source) : Continuous (J P) := by
    exact (continuousOn_iff_continuous_domRestrict.mp (((P.smooth 0).1.continuousOn).mono hP)).prodMk
      (continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_fderiv_of_smooth P.source_open (P.smooth 2).1).mono hP))
  let E : Set S := {x | J F x = J G x}
  have hCl : IsClosed E := isClosed_eq (hJ F (hsub.trans inter_subset_left))
    (hJ G (hsub.trans inter_subset_right))
  have hOp : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have he := OpenComparison.eventuallyEq_of_jet F G hA hAg hB hBs hBg (hsub x.property)
      (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    have hjet : ∀ᶠ q in 𝓝 (x : Four), (F.toFun q, fderiv ℝ F.toFun q) =
        (G.toFun q, fderiv ℝ G.toFun q) :=
      (he.and he.fderiv).mono fun _ h => Prod.ext h.1 h.2
    exact continuous_subtype_val.continuousAt.tendsto.eventually hjet
  let _ := isPreconnected_iff_preconnectedSpace.mp hS
  have heq : E = univ := IsClopen.eq_univ ⟨hCl,hOp⟩ ⟨⟨p,hp⟩,Prod.ext hp₀ hp₁⟩
  intro q hq
  have hq' : (⟨q,hq⟩ : S) ∈ E := heq.symm ▸ mem_univ _
  exact congrArg Prod.fst hq'

private theorem subdevelopment_in_strip {A : Wait} {O : Set Space3} {U : Set Four}
    (h : IsSubdevelopment A O U) {p : Four} (hp : p ∈ U) : p.1 ∈ A.times :=
  (interior_subset (h.inside hp)).1

/-- Once every overlap point is connected within the overlap to an identified
marked point, the two comparison maps agree on the whole overlap. -/
theorem forwardConsistency_of_slice_trace {c : Constants} {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (hO : IsOpen O) (hO' : IsOpen O')
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hBs : ∀ p : Four, p.1 ∈ B.times → (B.metric p)ᵀ = B.metric p)
    (hADM : ∀ r ∈ O, ∃ (h k : Mat3) (N P : ℝ) (V W : Space3),
      h.IsSymm ∧ k.PosDef ∧ 0 < N ∧ 0 < P ∧
      A.metric (A.time,r) = assemble h N (fun j => V j) ∧
      B.metric (B.time,σ.toFun r) = assemble k P (fun j => W j))
    (hTrace : ∀ F G : Identification A B σ, ∀ p ∈ F.source ∩ G.source,
      ∃ r ∈ O, ∃ S : Set Four, IsPreconnected S ∧ S ⊆ F.source ∩ G.source ∧
        (A.time,r) ∈ S ∧ p ∈ S) :
    ForwardConsistency A B σ := by
  intro F G p hp
  obtain ⟨r, hr, S, hS, hsub, hrS, hpS⟩ := hTrace F G p hp
  obtain ⟨h, k, N, P, V, W, hh, hk, hN, hP, hma, hmb⟩ := hADM r hr
  let P₁ := OpenComparison.ofIdentification F
  let P₂ := OpenComparison.ofIdentification G
  have hAst (x : Four) (hx : x ∈ P₁.source ∪ P₂.source) : x.1 ∈ A.times :=
    hx.elim (subdevelopment_in_strip F.source_domain) (subdevelopment_in_strip G.source_domain)
  have hBst (x : Four) (hx : x ∈ P₁.target ∪ P₂.target) : x.1 ∈ B.times :=
    hx.elim (subdevelopment_in_strip F.target_domain) (subdevelopment_in_strip G.target_domain)
  exact OpenComparison.eqOn_of_preconnected P₁ P₂
    (fun x hx => (hA.margins x (hAst x hx)).2.2.ne)
    (fun i j => ((hA.metric_smooth i j).of_le (by simp)).mono
      (fun x hx => ⟨hAst x (Or.inl hx.1), mem_univ _⟩))
    (fun x hx => (hB.margins x (hBst x hx)).2.2.ne)
    (fun x hx => hBs x (hBst x hx))
    (fun i j => ((hB.metric_smooth i j).of_le (by simp)).mono
      (fun x hx => ⟨hBst x hx, mem_univ _⟩))
    hS hsub hrS ((F.onSlice r hr).trans (G.onSlice r hr).symm)
    (Identification.fderiv_eq_at_slice F G hO hO' hr hh hk hN hP hma hmb) hpS

end QG.Scalar.Geometry
