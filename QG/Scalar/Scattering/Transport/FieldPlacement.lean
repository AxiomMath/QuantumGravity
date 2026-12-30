import QG.Scalar.Scattering.Products.FieldBlockCount
import QG.Scalar.Scattering.Transport.FieldCutProduct

/-! Placement escape acts on the dated cut, before either splitting
colour. All five factors are applied in the final-map order. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z} {n : ℕ}
  {S : Sectors x.H} {T : Op x.H} {U V : Unitary x.H x.H}

def fieldPlacement (f : Factors x) : Unitary x.H x.H :=
  (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans f.placement

theorem fieldPlacement_spectral (ha : Assigned x f) (v : x.H.E) :
    x.energyMap (x.J v) = f.radial (f.regular (fieldPlacement f v)) := by
  rw [ha.1, ha.2.1]
  simp only [Factors.finalMap, fieldPlacement, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- The support test for a placement or any of its constituent unitaries.
A length n fixes both the maximum occupation and the positive block count. -/
def FieldCutEscape (x : Realized c) (U : Unitary x.H x.H) : Prop :=
  ∀ n ≥ 2, ∀ v : ℝ → x.H.E, (∀ t, finiteCount x (2*n) (v t)) →
    (∀ k, FieldCutPhase c n (fun t => x.F.wave k (v t))) →
    ∀ out, Tendsto (fun t => U (v t) - v t) (times out) (𝓝 0)

theorem FieldCutEscape.symm (h : FieldCutEscape x U) : FieldCutEscape x U.symm := by
  intro n hn v hv hp out
  have hlim := (U.symm.continuous.tendsto (-(0 : x.H.E))).comp (h n hn v hv hp out).neg
  rw [neg_zero, map_zero] at hlim
  exact hlim.congr fun t => by simp [map_sub]

theorem FieldCutEscape.trans (hU : FieldCutEscape x U) (hV : FieldCutEscape x V) :
    FieldCutEscape x (U.trans V) := by
  intro n hn v hv hp out
  have hlim := ((V.continuous.tendsto (0 : x.H.E)).comp (hU n hn v hv hp out)).add
    (hV n hn v hv hp out)
  rw [map_zero, zero_add] at hlim
  exact hlim.congr fun t => by simp [map_sub]

theorem FieldCutEscape.normalized (h : FieldCutEscape x U) (hF : x.F = S.fock c.hbar)
    (hn : 2 ≤ n) {v : Fin n → x.H.E} (hv : ∀ i, v i ∈ orderedLow S 2)
    (h₀ : ∀ i, orderedCount S 0 (v i) = 0) (out : Bool) :
    Tendsto (fun t => U (fieldNormalized (x := x) S 2 v t) -
      fieldNormalized (x := x) S 2 v t) (times out) (𝓝 0) := by
  let d := fieldGroup (x := x) S 2 v
  have hN (t : ℝ) : finiteCount x (2*n) (d t) := by
    apply (field_count_iff S hF).mp
    simpa only [d, fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_low S 2 (fun i => fieldFlight x t (v i)) Finset.univ
  have hP (k : ℕ) : FieldCutPhase c n (fun t => x.F.wave k (d t)) := by
    simpa only [d, fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_cutPhase S hF hv (fun i => (field_count_wave S hF 0).mp (h₀ i)) Finset.univ k
  have hlim := (h n hn d hN hP out).const_smul (Real.sqrt (n.factorial : ℝ))⁻¹
  rw [smul_zero] at hlim
  exact hlim.congr fun t => by simp only [fieldNormalized, d, smul_sub, ← Complex.coe_smul, map_smul]

/-- Once the five placement supports escape, the actual spectral
column has only the regular rotation and the radial factor left. -/
theorem OrderedColumns.placedProduct (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (ha : Assigned x f) (he : FieldCutEscape x (fieldPlacement f)) (hn : 2 ≤ n)
    (j : Fin n → MarkKind) {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) (out : Bool) :
    Tendsto (fun t => x.energyMap (M.C n j t (invariant c (productLabel g))) -
      f.radial (f.regular (fieldNormalized (x := x) S 2 (fieldInput z S B j g) t)))
      (times out) (𝓝 0) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  have hcount := fieldInput_counts z hT B hF j hg
  have hpl := he.normalized hF hn (fun i => (hcount i).1) (fun i => (hcount i).2.1) out
  have hcut := hm.cutProduct hT B hx j hg out
  have hlim := ((x.energyMap.continuous.tendsto (0 : x.H.E)).comp hcut).add
    (((f.regular.trans f.radial).continuous.tendsto (0 : x.H.E)).comp hpl)
  rw [map_zero, map_zero, add_zero] at hlim
  refine hlim.congr fun t => ?_
  simp only [Function.comp_apply, map_sub, fieldPlacement_spectral ha,
    LinearIsometryEquiv.trans_apply]
  abel

end QG.Scalar.Scattering
