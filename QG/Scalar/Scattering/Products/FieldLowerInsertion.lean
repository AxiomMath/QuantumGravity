import QG.Scalar.Scattering.Products.FieldLowerTotal
import QG.Scalar.Scattering.Products.FieldClockBand
import QG.Scalar.Scattering.LowerClock.LowerInsertionPowers

/-! Transport through the actual lower insertion. On one finite family
the gate gives an input on the collision core at every date. This
identifies the bounded correction without a second propagation estimate. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (gate gateCore gate_finiteCount gate_boundedEnergy gate_mul_self totalAction)
open private flow_run_eq_of_splice from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {w : ℕ → Option ℝ} {B : ℝ} {d : ActiveBands.Data} {out : Bool}

private theorem fieldSpliceAction (g : GeneratorLaw p A true) (T : Carrier x ϑ w)
    (G : LowerClockGatedOperator p A ϑ d B)
    (hG : FieldAction out (fieldFamilies x) (fieldFamilies x) G.op)
    (hD : ∀ n, ∃ D : Op x.H, FieldAction out (fieldFamilies x) (fieldFamilies x) D ∧
      ∀ u : collisionCoreSubmodule x, finiteCount x n u → totalAction g T B u = D u)
    {V : Op x.H} (hV : gate x B * V * gate x B = V)
    (hrel : ∀ u : collisionCoreSubmodule x,
      lowerClock_spliceAction g T G u = totalAction g T B u + V u) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) V := by
  let P := gate x B
  have hP := fieldFamilies_gate x B out
  intro u hu
  obtain ⟨n, hn⟩ := fieldFamilies_count hu
  obtain ⟨D, hd, he⟩ := hD n
  have hmap := (hP.mul (hG.sub (hP.mul hd))).mul hP
  have eq : (fun t => V (u t)) = fun t => (P * (G.op - P*D) * P) (u t) := by
    funext t
    have hy := gate_finiteCount x B (hn t)
    let y : collisionCoreSubmodule x := ⟨P (u t), n, B, gate_boundedEnergy x B _, hy⟩
    have hfix : gateCore B y = y := Subtype.ext (DFunLike.congr_fun (gate_mul_self x B) (u t))
    have ha := hrel y
    change totalAction g T B y + (G.op y - P (totalAction g T B (gateCore B y))) = _ at ha
    rw [hfix, he y hy] at ha
    have hv : V (u t) = P (V y) := (DFunLike.congr_fun hV (u t)).symm
    rw [hv, ← add_left_cancel ha]
    rfl
  rw [eq]
  exact hmap u hu

namespace FullCollisionCoreBounds
attribute [local irreducible] fullSignedRealization
variable (h : FullCollisionCoreBounds p A)

/-- One positive ceiling suffices for every compatible carrier and every
real flow parameter, for both choices of the date end. -/
theorem fieldLowerInsertion (ϑ : Cutoff) (d : ActiveBands.Data)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A) (hr : OrdinaryBandReserve p A) :
    let x' := h.fullSignedRealization
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ L : LowerClock.Data h.fullSignedPackets A ϑ d B,
      ∀ out s, FieldAction out (fieldFamilies x') (fieldFamilies x') (unitaryOp (L.insert.run s)) := by
  let x' := h.fullSignedRealization
  let g := h.fullSignedRealization_generator
  have hr' : OrdinaryBandReserve h.fullSignedPackets A := by with_unfolding_all exact hr
  obtain ⟨δ,hδ,C,hC,hsmall⟩ := lowerClock_full_smallGraph h hr
  obtain ⟨E₀,hE₀,hangular⟩ := exists_lowerClockGatedOperator h.fullSignedPackets A ϑ d
    h.ratio_eq h.mark_radius hrows
  obtain ⟨E₁,hE₁,hfield⟩ := fieldFamilies_gated h.fullSignedPackets A d
    h.ratio_eq h.mark_radius hrows ϑ
  refine ⟨min (min E₀ E₁) (min δ 1),lt_min (lt_min hE₀ hE₁) (lt_min hδ zero_lt_one),?_⟩
  intro B hB L out s
  have hb := hB.2.trans (min_le_left _ _)
  obtain ⟨G⟩ := hangular B ⟨hB.1,hb.trans (min_le_left _ _)⟩
  have hG := hfield B ⟨hB.1,hb.trans (min_le_right _ _)⟩ G out
  let T := L.total
  have hT : star T.op = -T.op := UpperClock.carrier_star_eq_neg T
  obtain ⟨V,hV,hgate,hrel⟩ := exists_lowerClock_spliceCorrection g T hT G hC hsmall
    ⟨hB.1,hB.2.trans (min_le_right _ _)⟩
  let F := h.lowerClockInsertion T hT B V hV
  have hF : F.entries (LowerClock.splice h.fullSignedPackets A ϑ d B T.op) := by
    intro N D u v y hu hv hNu hNv hy
    let u' : collisionCoreSubmodule x' := ⟨u,N,D,hu,hNu⟩
    let v' : collisionCoreSubmodule x' := ⟨v,N,D,hv,hNv⟩
    have he := hy.unique (h.lowerClockSpliceGroup_derivative T hT B V hV u')
    apply (lowerClock_splice_iff_action g T G h.ratio_eq h.mark_radius hrows N u' v' hNu hNv _).mpr
    rw [hrel, he]
  have hsame : L.insert.run = F.run := flow_run_eq_of_splice L.insert F L.lifted hF
  rw [hsame]
  have hd := fieldSpliceAction g T G hG (h.fieldLowerCore hr' hrows T hB.1.le out) hgate hrel
  obtain ⟨hc,hg⟩ := h.fieldLowerTotal hr' hrows T hT hB.1.le out
  have hv : IsSelfAdjoint ((-Complex.I) • V) := by
    change star ((-Complex.I) • V) = (-Complex.I) • V
    rw [star_smul, show star V = -V from hV, star_neg, Complex.star_def, Complex.conj_I,
      neg_neg, smul_neg, neg_smul]
  exact (fieldPerturb _ _ hv hc hg (hd.smul (-Complex.I))).2 s

end FullCollisionCoreBounds

end QG.Scalar.Scattering
