import QG.Scalar.Fields.Probes.Moments.ResponseAdjoint
import QG.Spectral.Weights

/-! The response operators supplied by bounds on incident vectors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem responseSlope_linear (w : Field x) (s : TestsAtMarks) {L : ℝ}
    (D : x.H.E → x.H.E) (hD : SlopeAt w s L D) :
    (∀ (u v : x.H.E), u ∈ (x.F.energy.power (23 / 15)).domain →
      v ∈ (x.F.energy.power (23 / 15)).domain → D (u + v) = D u + D v) ∧
    (∀ (r : ℂ) (v : x.H.E), v ∈ (x.F.energy.power (23 / 15)).domain →
      D (r • v) = r • D v) := by
  let P := (x.F.energy.power (23 / 15)).domain
  constructor
  · intro u v hu hv
    have hd := hD (u + v) (P.add_mem hu hv)
    have hh := (hD u hu).add (hD v hv)
    simp_rw [map_add] at hd
    exact hd.unique hh
  · intro r v hv
    have hd := hD (r • v) (P.smul_mem r hv)
    have hh := (hD v hv).const_smul r
    simp_rw [map_smul] at hd
    exact hd.unique hh

/-- Construct the right-weighted operator from the norm bound on physical
residuals at the same fixed `L`, `b`, and genuine slope. -/
theorem response_formExtension_right (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) {L b C p : ℝ} (D : ℝ → x.H.E → x.H.E)
    (hp : 23 / 15 ≤ p) (hC : 0 ≤ C) (hD : SlopeAt w s L (D L))
    (hNorm : ∀ v z, Graph (x.F.energy.power p) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C * ‖z‖) :
    ∃ B : Op x.H, FormExtension (x := x) (Canonical.residual w e s D L b) p 0 B ∧ ‖B‖ ≤ C := by
  let A := x.F.energy
  let R := Canonical.residual w e s D L b
  let I := inversePower A p
  have hA := (Boson.freeOrbit x.F c.quantum).positive
  have hp₀ := (by norm_num : (0 : ℝ) ≤ 23 / 15).trans hp
  have gI (z : x.H.E) : Graph (A.power p) (I z) z :=
    (inversePowerGraph hA hp₀ _ _).mpr rfl
  have hDom (z : x.H.E) : I z ∈ (A.power (23 / 15)).domain :=
    powerDomainAnti hA hp (gI z).choose
  obtain ⟨hAdd, hSmul⟩ := responseSlope_linear w s (D L) hD
  let F : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := fun z => R (I z)
      map_add' := fun z y => by
        simp only [R, map_add I, Canonical.residual, map_add, hAdd _ _ (hDom z) (hDom y),
          smul_add, smul_sub]
        abel
      map_smul' := fun r z => by
        simp only [R, map_smul I, Canonical.residual, map_smul, hSmul _ _ (hDom z),
          smul_sub, RingHom.id_apply]
        simp only [smul_comm _ r] }
  have hF (z : x.H.E) : ‖F z‖ ≤ C * ‖z‖ := hNorm _ _ (gI z)
  refine ⟨F.mkContinuous C hF, ?_, F.mkContinuous_norm_le hC hF⟩
  intro a v a' v' ha hv _
  change ⟪a', R (I v')⟫_ℂ = ⟪a, R v⟫_ℂ
  have ha' := (powerZero A _ _).mp ha
  have hv' : Graph (A.power p) v v' := by rwa [sub_zero] at hv
  rw [← ha', show I v' = v from (inversePowerGraph hA hp₀ _ _).mp hv']

/-- The reversed experiment's right-weighted operator supplies the
forward experiment's left-weighted operator. -/
theorem response_formExtension_left_of_reverse (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) {L b p : ℝ} (hL : 0 < L) (hp : 23 / 15 ≤ p)
    {D Dr : ℝ → x.H.E → x.H.E} (hD : SlopeAt w s L (D L))
    (hDr : SlopeAt w (reverseResponseTests s) L (Dr L)) {B : Op x.H}
    (hB : FormExtension (x := x)
      (Canonical.residual w e (reverseResponseTests s) Dr L b) p 0 B) :
    FormExtension (x := x) (Canonical.residual w e s D L b) p p B.adjoint := by
  intro a v a' v' ha hv hvDom
  have haDom := powerDomainAnti (Boson.freeOrbit x.F c.quantum).positive hp ha.choose
  rw [sub_self] at hv
  have hv' := (powerZero x.F.energy _ _).mp hv
  subst v'
  rw [responseResidual_adjoint w e s hL hD hDr haDom hvDom,
    ContinuousLinearMap.adjoint_inner_right]
  have hh := hB v a v a' ((powerZero x.F.energy _ _).mpr rfl) (by rwa [sub_zero]) haDom
  exact (inner_conj_symm _ _).symm.trans (by rw [hh, inner_conj_symm])

end QG.Scalar.Fields
