import QG.Scalar.Scattering.Products.FieldCreateLimit
import QG.Scalar.Scattering.Products.MarkOccupations
import QG.Scalar.Scattering.Transport.FieldMergeDecay
import QG.Scalar.Scattering.Products.FieldGroupOutput

/-! Factorization of the actual vacuum-divided, residue-normalized cut
column into independently modulated fields, at either time end. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private flight_norm from QG.Scalar.Scattering.Products.OrderedIncident

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H} {T : Op x.H}
  {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z} {n : ℕ}

/-- Before applying the remaining field identifications there is one
factor per label. Each factor has count one or two. -/
def fieldInput (z : Residues p f w) (S : Sectors x.H) (B : WhiteBasis)
    (j : Fin n → MarkKind) (g : Fin n → Amp) (i : Fin n) : x.H.E :=
  cutMark (lateShear c) S B (j i) (z.undo (j i) (g i))

theorem fieldInput_counts (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (j : Fin n → MarkKind)
    {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) (i : Fin n) :
    fieldInput z S B j g i ∈ orderedLow S 2 ∧
    orderedCount S 0 (fieldInput z S B j g i) = 0 ∧
    orderedCount S 1 (fieldInput z S B j g i) = p.single (z.undo (j i) (g i)) := by
  have hu := (z.positive (j i) _ (hg i)).2.1
  exact ⟨(field_count_iff S hF).mpr (cutMark_counts p (lateShear c) S B hF (j i) hu).2,
    cutMark_count_zero p hT B hF (j i) hu, cutMark_count_one p hT B hF (j i) hu⟩

set_option maxHeartbeats 800000 in
theorem OrderedColumns.cutProduct (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (j : Fin n → MarkKind)
    {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) (out : Bool) :
    Tendsto (fun t => M.C n j t (invariant c (productLabel g)) -
      x.J (fieldNormalized (x := x) S 2 (fieldInput z S B j g) t)) (times out) (𝓝 0) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  let N := 2*n+6
  let q (t : ℝ) (i : Fin n) := freeFlight t (z.undo (j i) (g i))
  let u (t : ℝ) (i : Fin n) := p.single (q t i)
  let r (t : ℝ) (i : Fin n) := markComplex (j i) (orderedShift S) (q t i)
  let v (t : ℝ) (i : Fin n) := fieldFlight x t (fieldInput z S B j g i)
  let d (t : ℝ) := fieldProduct S 2 (v t)
  have hq (t : ℝ) (i : Fin n) : Amplitude (q t i) := incident_valid z (j i) t (hg i)
  have hv (t : ℝ) : v t = fun i => u t i + Complex.I • orderedCount S 2 (T (r t i)) := by
    funext i
    exact (cutMark_freeFlight p S B hx (j i) t (z.positive _ _ (hg i)).2.1).symm.trans
      (cutMark_ordered p hT B hF (j i) (hq t i))
  choose b hb he using fun t => hm.product n j t g hg
  have hu (i : Fin n) : ∃ C, ∀ t, ‖u t i‖ ≤ C := by
    refine ⟨normAmp (z.undo (j i) (g i)), fun t => ?_⟩
    exact ((single_norm p (hq t i)).trans (flight_norm t _)).le
  have hr (i : Fin n) : ∃ C, ∀ t, ‖r t i‖ ≤ C := by
    obtain ⟨R, hR, hShift, _⟩ := exists_orderedShift p S hF (j i)
    obtain ⟨C, hC⟩ := hu i
    refine ⟨4*C, fun t => ?_⟩
    change ‖markComplex (j i) (orderedShift S) (q t i)‖ ≤ 4*C
    rw [← hShift _ (hq t i)]
    exact (R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left (hC t) (by norm_num))
  have hdiff := fieldCreate_limit S T N out u r b d hu hr
    (fun i => fieldMerge_decay p hT B hx (j i) (z.positive _ _ (hg i)).2.1 out)
    (fun t => ⟨(hb t).empty, fieldProduct_empty S 2 (v t)⟩)
    (fun t => (hb t).step)
    (fun t A hA => by
      have hc : A.card ≤ n := by simpa using Finset.card_le_univ A
      dsimp only [d]
      rw [hv]
      exact fieldProduct_create S T (u t) (r t)
        (fun i => orderedCount_one_single p hF (hq t i)) A hA (by unfold N; omega))
    Finset.univ
  have hlim := (x.J.continuous.tendsto (0 : x.H.E)).comp hdiff
  rw [map_zero] at hlim
  have hscaled := hlim.const_smul (Real.sqrt (n.factorial : ℝ))⁻¹
  rw [smul_zero] at hscaled
  refine hscaled.congr fun t => ?_
  rw [he t, Function.comp_apply, map_sub, smul_sub, fieldNormalized]
  simp only [← Complex.coe_smul, map_smul]
  rfl

end QG.Scalar.Scattering
