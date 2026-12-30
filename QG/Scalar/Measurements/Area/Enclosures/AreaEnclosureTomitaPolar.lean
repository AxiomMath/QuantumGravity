import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
import Mathlib.Analysis.Normed.Operator.Extend

/-! Polar factor of the closed Tomita graph of the physical enlargement. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private linearizedTomita tomitaInclusion from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum

variable {Y : Hilbert}

private theorem tomita_polar_of_root (K : Submodule ℝ Y.E) (hK : IsClosed (K : Set Y.E))
    (hDense : Dense (Prod.fst '' tomitaGraph K))
    (J₀ : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E) (R : LinearPMap (RingHom.id ℂ) Y.E Y.E)
    (hR : DenseRange R.toFun)
    (hDom : ∀ v : Y.E, v ∈ R.domain ↔ ∃ a, (v,a) ∈ tomitaGraph K)
    (hNorm : ∀ v a r : Y.E, (v,a) ∈ tomitaGraph K → Graph R v r → ‖r‖ = ‖a‖) :
    ∃ J : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E, ∀ v a : Y.E,
      (v,a) ∈ tomitaGraph K ↔ Graph R v (J.symm a) := by
  let _ : CompleteSpace Y.E := Y.complete
  let V := linearizedTomita K hK J₀
  let I := tomitaInclusion K hK J₀
  let lift (v a : Y.E) (ha : (v,a) ∈ tomitaGraph K) : V :=
    ⟨WithLp.toLp 2 (v,J₀ a), by
      change (v,J₀.symm (J₀ a)) ∈ tomitaGraph K
      rwa [J₀.symm_apply_apply]⟩
  have hGraph (p : V) : (I p,J₀.symm p.val.ofLp.2) ∈ tomitaGraph K := p.property
  have hInR (p : V) : I p ∈ R.domain := (hDom (I p)).2 ⟨_,hGraph p⟩
  let L : V →ₗ[ℂ] Y.E := R.toFun.comp (I.toLinearMap.codRestrict R.domain hInR)
  let F : V →ₗ[ℂ] Y.E :=
    (WithLp.sndL 2 ℂ Y.E Y.E).toLinearMap.comp V.toSubmodule.subtype
  have hLGraph (p : V) : Graph R (I p) (L p) := ⟨hInR p,rfl⟩
  have hLiftR (v a r : Y.E) (ha : (v,a) ∈ tomitaGraph K) (hr : Graph R v r) :
      L (lift v a ha) = r := graphUnique (hLGraph (lift v a ha)) hr
  have hLDense : DenseRange L := by
    apply hR.mono
    rintro _ ⟨v,rfl⟩
    obtain ⟨a,ha⟩ := (hDom v).mp v.property
    exact ⟨lift v a ha, hLiftR v a (R.toFun v) ha ⟨v.property,rfl⟩⟩
  have hIso (p : V) : ‖F p‖ = ‖L p‖ := by
    have hn := hNorm (I p) (J₀.symm p.val.ofLp.2) (L p) (hGraph p) (hLGraph p)
    rw [J₀.symm.norm_map] at hn
    exact hn.symm
  let U := F.extendOfIsometry hLDense hIso
  have hU (v a r : Y.E) (ha : (v,a) ∈ tomitaGraph K) (hr : Graph R v r) :
      U r = J₀ a := by
    rw [← hLiftR v a r ha hr]
    exact F.extendOfIsometry_eq hLDense hIso (lift v a ha)
  have hURange : DenseRange U := by
    apply (J₀.surjective.denseRange.dense_image J₀.continuous hDense).mono
    rintro _ ⟨_, ⟨⟨a,v⟩,hv,rfl⟩,rfl⟩
    have ha := tomitaGraph_involution hv
    obtain ⟨r,hr⟩ := graphExists.mp ((hDom v).2 ⟨a,ha⟩)
    exact ⟨r,hU v a r ha hr⟩
  have hUs : Function.Surjective U := by
    intro a
    change a ∈ Set.range U
    have hClosed := U.isometry.isClosedEmbedding.isClosed_range
    exact hClosed.closure_eq ▸ hURange a
  let J := (LinearIsometryEquiv.ofSurjective U hUs).trans J₀.symm
  have hJ (v a r : Y.E) (ha : (v,a) ∈ tomitaGraph K) (hr : Graph R v r) : J r = a := by
    change J₀.symm (U r) = a
    rw [hU v a r ha hr,J₀.symm_apply_apply]
  refine ⟨J,fun v a => ⟨fun ha => ?_,fun hr => ?_⟩⟩
  · obtain ⟨r,hr⟩ := graphExists.mp ((hDom v).2 ⟨a,ha⟩)
    have he := J.injective ((hJ v a r ha hr).trans (J.apply_symm_apply a).symm)
    exact he ▸ hr
  · obtain ⟨b,hb⟩ := (hDom v).mp hr.choose
    have he := hJ v b (J.symm a) hb hr
    rw [J.apply_symm_apply] at he
    exact he.symm ▸ hb

private theorem exponential_half_denseRange (K : Spectrum Y) :
    DenseRange (K.mult (fun t => (Real.exp (-t/2) : ℂ))).toFun := by
  let f (t : ℝ) : ℂ := Real.exp (-t/2)
  let g (t : ℝ) : ℂ := Real.exp (t/2)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hDense : Dense ((K.mult g).domain : Set Y.E) := by
    exact (K.real (fun t => Real.exp (t/2)) (by fun_prop)).dense_domain
  apply hDense.mono
  intro v hv
  obtain ⟨r,hr⟩ := graphExists.mp hv
  have hOne : Graph (K.mult (f*g)) v v := by
    have he : f*g = 1 := by
      funext t
      change (Real.exp (-t/2) : ℂ) * (Real.exp (t/2) : ℂ) = 1
      rw [← Complex.ofReal_mul, ← Real.exp_add,
        show -t/2+t/2=0 by ring, Real.exp_zero, Complex.ofReal_one]
    rw [he]
    have hb : Graph (K.mult (1 : ℝ → ℂ)) v (K.bounded 1 v) :=
      graphBounded K (bbConst (1 : ℂ)) v
    simpa only [boundedOne, one_apply_eq_self] using hb
  have h := (graphProduct hg hf hr).mpr hOne
  exact ⟨⟨r,h.choose⟩,h.2⟩

set_option maxHeartbeats 900000 in
/-- The same logarithm that realizes the Gaussian enlargement's closed
form has an onto antiunitary polar factor on the full physical screen. -/
theorem physical_enlargement_logitPolar {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    let K := screenInterval B t ⊔ screenWhiteBand R
    ∃ KR : Spectrum areaEnclosureScreenHilbert,
      (∀ v w : dialScreen, Graph (KR.mult (fun u => (Real.exp (-u) : ℂ))) v w ↔
        ∃ a, (v,a) ∈ tomitaGraph K ∧
          ∀ y b : dialScreen, (y,b) ∈ tomitaGraph K → ⟪a,b⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      ∃ J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen, ∀ v a : dialScreen,
        (v,a) ∈ tomitaGraph K ↔ Graph (KR.mult (fun u => (Real.exp (-u/2) : ℂ))) v (J.symm a) := by
  dsimp only
  obtain ⟨_,hClosed,_,_,hDense,_⟩ := physical_enlargement B t R hR
  obtain ⟨KR,hExact,hDom,hNorm⟩ := physical_enlargement_logitSpectrum B t R hR
  let E := areaEnclosureChiralScreenEquiv B t
  let J₀ : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen :=
    (E.symm.trans (areaAngularLogitModularConj ModeIndex c)).trans E
  exact ⟨KR,hExact,tomita_polar_of_root (Y := areaEnclosureScreenHilbert)
    _ hClosed hDense J₀ _ (exponential_half_denseRange KR) hDom hNorm⟩

end QG.Scalar.Laboratory.Enlargement
