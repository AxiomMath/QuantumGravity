import QG.Approximation.Regulators.SiteBlock

/-! Apply the geometric interpolation to the whole enlarged box once. Recover the old intermediate identities and the newest product tests on the same completed jet. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β γ : Series}
    {r : Permanent c} {t : BlockTests} {J D i : ℕ} {μ ε : ℝ} {U : EnvelopeSymbols i}

namespace Ready

variable (h : Ready r P C t β i J D U μ) (hej : Even J) (hed : Even D) (hj : J < D)
    (ha : AgreesThrough J γ.coeff β.coeff)

include h hej hed hj ha in
theorem site (A : Counts) (hA : A.index ≤ i+1) (θ : Box (i+2) (i+2))
    (hc : quadratic c.quantum (coordinates (A.g+A.s)) (r.here A θ).r
        (weyl c.hbar (baseFamily P C β J U A θ)) +
      μ * (r.here A θ).cost (J/2) (D/2) + ε ≤ (r.here A θ).limit)
    {e : ℕ → SymbolPoly (A.g+A.s)}
    (hf : LayerFit P C γ A.g A.s A.both J D μ (onCount A U θ) θ e) :
    SiteBlock r P C t γ i J D μ ε (A.box θ) := by
  let T := weyl c.hbar (baseFamily P C β J U A θ)
  have ht (d) (hd : d ∈ Ioc J D) (he : Even d) (hb : (onCount A U θ).totalDegree ≤ d) :
      siteJet P C γ d (A.box θ) = addPairs c J d μ T e := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    have hh : Above J (onCount A U θ) := (h.adjusted.high θ).resize
    have hw := hf.action (plane_bounds C _) hej he hl.le hu hh hb
    rw [jetSymbol_agree P C β ha θ] at hw
    exact hw
  have hD := ht D (mem_Ioc.mpr ⟨hj,le_rfl⟩) hed ((resize_degree _).trans (h.degree θ).le)
  have hz (ho : OldSite (A.box θ) i) : onCount A U θ = 0 := h.old A ho.1 θ ho.2
  have hi (ho : OldSite (A.box θ) i) (d) (hd : d ∈ Ioc J D) (he : Even d) :
      siteJet P C γ d (A.box θ) = addPairs c J d μ T e :=
    ht d hd he (by rw [hz ho]; simp)
  have hj' : siteJet P C γ J (A.box θ) = siteJet P C β J (A.box θ) := siteJet_agree ha le_rfl ..
  have heq (ho : OldSite (A.box θ) i) : T = siteJet P C β J (A.box θ) := by
    unfold T baseFamily
    rw [hz ho,add_zero,siteJet_box]
  refine ⟨⟨T,pairError c.hbar e,⟨h.valid A hA θ,hc,fun _ hl => hf.pair hl hej⟩,
    hD,fun ho => ⟨(heq ho).trans hj'.symm,hi ho⟩⟩,?_,?_,?_⟩
  · intro ha'
    have he : A = Counts.visit i := Counts.index_injective
      ((show A.index = i+1 from ha').trans (Counts.index_visit i).symm)
    rw [hD]
    subst A
    exact h.first θ e hf.small
  · intro ho d hd he
    rw [hj',hi ho d hd he,heq ho]
    exact h.retain _ ho.1 ho.2 e hf.small d hd he
  intro ho d hd
  exact hf.small_old (hz ho) hd (h.costs A ho.1)

include h hej hed hj ha in
theorem reached (hμ : 0 < μ)
    (hf : ∀ A : Counts, A.index ≤ i+1 → ∀ θ,
      ∃ e, LayerFit P C γ A.g A.s A.both J D μ (onCount A U θ) θ e) :
    Reached r P C t γ i J D := by
  refine ⟨μ,hμ,h.radial,fun A hA => ?_⟩
  obtain ⟨ε,hε,hc⟩ := h.room A hA
  refine ⟨ε,hε,fun s hs hb => ?_⟩
  subst A
  obtain ⟨e,he⟩ := hf (counts s) hA (inside s hb)
  exact h.site hej hed hj ha (counts s) hA _ (hc _) he

end Ready

theorem advance (hi : Interpolates P c) (h : CanCompare r P C t)
    (hv : Active r P C β i J) (he : Even J) (hj : 4 ≤ J)
    (hb : Through J β) (m : ℕ) :
    ∃ D, Even D ∧ J < D ∧ ∃ γ : Series, Through D γ ∧ AgreesThrough J γ.coeff β.coeff ∧
      (∑ d ∈ Ioc J D, blockPrice (γ.coeff d)) < allowance i ∧
      (∀ d ∈ Ioc J D, permitted m (γ.coeff d)) ∧ Reached r P C t γ i J D := by
  obtain ⟨ε,hε,hw⟩ := common_width c (i+1)
  obtain ⟨D,hd,hD,U,μ,hμ,hr⟩ := h.prepare hv he hj
  have hδ : 0 < allowance i := by unfold allowance; positivity
  obtain ⟨γ,hγ,ha,hp,hf,hu⟩ := hi.padded C hj hb hD.le hδ m hr.adjusted.box hμ
    (ε := ε) (fun d _ => hε d)
  exact ⟨D,hd,hD,γ,hγ,ha,hp,hf,hr.reached he hd hD ha hμ fun A hA =>
    hu A.g A.s (Counts.bounds hA).1 (Counts.bounds hA).2 A.both (fun d _ => hw A hA d)⟩

end QG.Approximation
