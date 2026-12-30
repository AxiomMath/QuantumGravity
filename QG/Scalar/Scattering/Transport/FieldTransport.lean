import QG.Scalar.Scattering.Transport.FieldPlacement
import QG.Scalar.Scattering.Products.FieldGroupExcess
import QG.Scalar.Scattering.Products.FieldColourPole
import QG.Scalar.Scattering.Products.FieldLowOutput

/-! From escape of the placements, separate label transport in the two
colours and the action on split families to the physical field limits. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass Canonical.RadialGroup

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z} {n : ℕ}
  {S : Sectors x.H} {T : Op x.H} {Z Q : Unitary x.H x.H}
  {A : CollisionData} {full : Bool} {out : Bool} {ϑ : Cutoff}

theorem FieldApproximation.transport {P R : (ℝ → x.H.E) → Prop} {u v : ℝ → x.H.E}
    (h : FieldApproximation x P out u) (L : ℝ → x.H.E → x.H.E)
    (hL : ∀ t a b, ‖L t a - L t b‖ ≤ ‖a-b‖)
    (hlim : Tendsto (fun t => v t - L t (u t)) (times out) (𝓝 0))
    (hmap : ∀ d, P d → FieldApproximation x R out (fun t => L t (d t))) :
    FieldApproximation x R out v := by
  intro ε hε
  obtain ⟨d, hd, he⟩ := h (ε/3) (by positivity)
  obtain ⟨e, he', hb⟩ := hmap _ hd (ε/3) (by positivity)
  refine ⟨e, he', ?_⟩
  filter_upwards [he, hb, (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))] with t hu hd' ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L t (u t)) _).trans
    ((add_le_add ht.le ((norm_sub_le_norm_sub_add_norm_sub _ (L t (d t)) _).trans
      (add_le_add ((hL t _ _).trans hu) hd'))).trans_eq (by ring))

/-- Free inversion after the exterior regular map and the fitted radial map. -/
def fieldOuter (x : Realized c) (f : Factors x) (Q : Unitary x.H x.H)
    (t : ℝ) (v : x.H.E) := x.F.free (-t) (f.radial (Q v))

theorem fieldOuter_sub (x : Realized c) (f : Factors x) (Q : Unitary x.H x.H)
    (t : ℝ) (u v : x.H.E) :
    ‖fieldOuter x f Q t u - fieldOuter x f Q t v‖ = ‖u-v‖ := by
  rw [fieldOuter, fieldOuter, ← map_sub, free_norm, ← map_sub, f.radial.norm_map,
    ← map_sub, Q.norm_map]

/-- Both signed half phases come from the same radial factor. -/
theorem fieldOuter_free (hR : RadialEnds f)
    (hQ : ∀ out v, Tendsto (fun t => Q (x.F.free t v) - x.F.free t v) (times out) (𝓝 0))
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => fieldOuter x f Q t (x.F.free t v)) (times out)
      (𝓝 (collision x (if out then -1/2 else 1/2) v)) := by
  have hd : Tendsto (fun t => fieldOuter x f Q t (x.F.free t v) -
      x.F.free (-t) (f.radial (x.F.free t v))) (times out) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (hQ out v)).congr fun t => ?_
    rw [fieldOuter, ← map_sub, free_norm, ← map_sub, f.radial.norm_map]
  have h := hd.add ((hR out).1.1 v)
  simpa only [sub_add_cancel, zero_add] using h

theorem fieldColour_excess (hT : OrderedVertex S (lateShear c) T)
    (B : WhiteBasis) (hx : x.θ.boundary = (lateShear c).boundary S B)
    (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hZ : f.regular = Z.trans Q) (hQ : ∀ v, finiteCount x 1 v → Q v = v)
    (hact : FieldGroupAction (x := x) S n out Z)
    (z : Residues p f w) (j : Fin n → MarkKind) {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) :
    FieldApproximation x (FieldExcess x n) out (fun t =>
      Z (fieldNormalized (x := x) S 2 (fieldInput z S B j g) t) -
        x.F.free t (p.inject n (invariant c (productLabel g)))) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  have hcount := fieldInput_counts z hT B hF j hg
  have hpole := fieldColour_counts z hT B hx ha hs hpl hgen hR hZ hQ j hg
  have happ := hact 2 _ (fun i => (hcount i).1) (fun i => (hcount i).2.1)
  simpa only [fieldNormalized, ← Complex.coe_smul, map_smul] using
    happ.excess p S hF hg (fun i => (hpole i).2)

private theorem fieldOuter_remainder (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (ha : Assigned x f) (he : FieldCutEscape x (fieldPlacement f)) (hn : 2 ≤ n)
    (hR : RadialEnds f) (hZ : f.regular = Z.trans Q)
    (hfree : ∀ out v, Tendsto (fun t => Q (x.F.free t v) - x.F.free t v) (times out) (𝓝 0))
    (j : Fin n → MarkKind) {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) (out : Bool) :
    Tendsto (fun t => fieldError M (some j) out t (invariant c (productLabel g)) -
      fieldOuter x f Q t (Z (fieldNormalized (x := x) S 2 (fieldInput z S B j g) t) -
        x.F.free t (p.inject n (invariant c (productLabel g))))) (times out) (𝓝 0) := by
  let u := invariant c (productLabel g)
  let a := fieldNormalized (x := x) S 2 (fieldInput z S B j g)
  have hc := hm.placedProduct hT B hx ha he hn j hg out
  have hd : Tendsto (fun t => x.F.free (-t) (x.energyMap (M.C n j t u)) -
      fieldOuter x f Q t (Z (a t))) (times out) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hc).congr fun t => ?_
    rw [fieldOuter, ← map_sub, free_norm, hZ]
    rfl
  have h := hd.add ((fieldOuter_free hR hfree out (p.inject n u)).sub_const
    (fieldReference p out u))
  rw [show collision x (if out then -1/2 else 1/2) (p.inject n u) =
    fieldReference p out u from rfl, sub_self, add_zero] at h
  refine h.congr fun t => ?_
  change x.F.free (-t) (x.energyMap (M.C n j t u)) - fieldOuter x f Q t (Z (a t)) +
    (fieldOuter x f Q t (x.F.free t (p.inject n u)) - fieldReference p out u) =
    x.F.free (-t) (x.energyMap (M.C n j t u)) - fieldReference p out u -
      fieldOuter x f Q t (Z (a t) - x.F.free t (p.inject n u))
  simp only [fieldOuter, map_sub]
  abel

/-- Physical marked waves reduce to placement escape, the colour action
on finite products and the outer transport of genuine split families. -/
theorem OrderedColumns.fieldExpansion (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hz : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hZ : f.regular = Z.trans Q) (hQ : ∀ v, finiteCount x 1 v → Q v = v)
    (he : FieldCutEscape x (fieldPlacement f))
    (hact : ∀ n ≥ 2, ∀ out, FieldGroupAction (x := x) S n out Z)
    (hfree : ∀ out v, Tendsto (fun t => Q (x.F.free t v) - x.F.free t v) (times out) (𝓝 0))
    (houter : ∀ n ≥ 2, ∀ out d, FieldExcess x n d →
      FieldApproximation x (FieldOutput x ϑ) out (fun t => fieldOuter x f Q t (d t))) :
    FieldExpansion M ϑ := by
  apply fieldExpansion_of_multiple S B hx ha hz hgen M
  intro n hn j out g hg
  have hv (i) := (hg i).1
  exact (fieldColour_excess hT B hx ha hs hpl hgen hR hZ hQ (hact n hn out) z j hv).transport
    (fieldOuter x f Q) (fun t a b => (fieldOuter_sub x f Q t a b).le)
    (fieldOuter_remainder hm hT B hx ha he hn hR hZ hfree j hv out) (houter n hn out)

end QG.Scalar.Scattering
