import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideCoherent
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideNormalized

/-! Original guide columns on every mode occupation of the native receiver list. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.OldExchange QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

variable (A : Guides U oldModes oldCount) (dates : t.Port → ℝ)
variable (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
variable (old : A.old.E)

theorem FlightReceiverGuideWord.blank_degree (n : FlightReceiverGuideWord t) (u : t.Port) :
    (n.putActive u 0).counts.degree u = (n.counts u).2 := by
  simp only [FlightGuideWord.degree, counts, putActive, ite_true, zero_add]
  apply Finset.sum_congr rfl
  intro m hm
  exact ite_eq_right (fun h => Finset.ne_of_mem_erase hm (congrArg Prod.snd h))

/-- The exact physical old/fresh vector for every retained occupation is the
original active column with one common zero-active remainder. The remainder
has the actual whole-port tail number and may occupy many nonzero modes. -/
theorem flightReceiverGuideColumn (n : FlightReceiverGuideWord t) {u : t.Port}
    {g : ℕ → U.guides.E} (B : Guide U u (dates u) g) (hold : ‖old‖ ≤ 1) :
    let row := fun k => (flightReceiverGuideRow A dates (n.putActive u k) hR hgap).physical old
    let rem := guideZeroActiveRemainder B (row 0)
    B.remainder (n.counts u).2 rem = rem ∧ ∀ k, B.V k rem = row k := by
  let row := fun k => (flightReceiverGuideRow A dates (n.putActive u k) hR hgap).physical old
  let rem := guideZeroActiveRemainder B (row 0)
  change B.remainder (n.counts u).2 rem = rem ∧ ∀ k, B.V k rem = row k
  have hf : MemLp (detuned L u (dates u) 0) 2 volume := by
    rw [← (D₀.basis u (dates u)).2.2]
    exact (A.freshBand u (dates u) 0).1
  have hadj (z : ℂ) : (unitaryOp (U.modes u (z • detuned L u (dates u) 0))).adjoint =
      unitaryOp (U.modes u ((-z) • detuned L u (dates u) 0)) := by
    rw [guideModes_adjoint_neg u _ (hf.const_smul z), neg_smul]
  have hn (k : ℕ) : ‖row k‖ ≤ 1 := by
    change ‖A.split.pair old (flightReceiverGuideRow A dates (n.putActive u k) hR hgap).fresh‖ ≤ 1
    rw [pairNorm, flightReceiverGuideRow_norm, mul_one]
    exact hold
  have hs (z : ℂ) := flightReceiverGuide_Weyl_series A dates n hR hgap u old hn z
  have hcols (k : ℕ) : B.V k rem = row k := by
    apply guideColumn_eq_of_weyl_series B (row 0) row hadj
    intro z
    simpa only [(D₀.basis u (dates u)).2.2] using hs z
  refine ⟨?_, hcols⟩
  apply (B.V 0).injective
  rw [← B.whole (n.counts u).2 0 rem, hcols 0]
  rw [(flightReceiverGuideRow A dates (n.putActive u 0) hR hgap).physical_population
    old u _ (measurableSet_singleton _)]
  simp only [FlightReceiverGuideWord.blank_degree, zero_add, mem_singleton_iff, ite_true, row]

variable {g : t.Port → ℕ → U.guides.E}

/-- A refinement of the mounted word gives a chart in the original guides.
The refinement records every tail mode and must commute with changing the
active count, since the mounted read keeps the physical tail fixed. -/
def flightReceiverJointGuideOccupation (B : ∀ u, Guide U u (dates u) (g u)) (hold : ‖old‖ ≤ 1)
    (refineWord : FlightGuideWord t → FlightReceiverGuideWord t)
    (hcounts : ∀ w, (refineWord w).counts = w)
    (hactive : ∀ u (off : FlightOffGuideWord u) l k,
      (refineWord (off.fill (0,l))).putActive u k = refineWord (off.fill (k,l))) :
    FlightJointGuideOccupation B where
  vector w := (flightReceiverGuideRow A dates (refineWord w) hR hgap).physical old
  port u := by
    let row := fun w => (flightReceiverGuideRow A dates (refineWord w) hR hgap).physical old
    let rem := fun l (off : FlightOffGuideWord u) => guideZeroActiveRemainder (B u) (row (off.fill (0,l)))
    have hc (off : FlightOffGuideWord u) (l : ℕ) :
        (B u).remainder l (rem l off) = rem l off ∧
          ∀ k, (B u).V k (rem l off) = row (off.fill (k,l)) := by
      have h := flightReceiverGuideColumn A dates hR hgap old (refineWord (off.fill (0,l))) (B u) hold
      dsimp only at h
      rw [hactive u off l 0] at h
      have ht : ((refineWord (off.fill (0,l))).counts u).2 = l := by
        rw [hcounts, FlightOffGuideWord.fill_at]
      have htail := h.1
      rw [ht] at htail
      refine ⟨htail, ?_⟩
      intro k
      have hk := h.2 k
      rw [hactive u off l k] at hk
      exact hk
    refine ⟨rem, fun l off => (hc off l).1, ?_⟩
    intro w
    simpa only [Prod.mk.eta, FlightGuideWord.off_fill] using
      (hc (w.off u) (w u).2).2 (w u).1
  norm_le_one w := by
    change ‖A.split.pair old (flightReceiverGuideRow A dates (refineWord w) hR hgap).fresh‖ ≤ 1
    rw [pairNorm, flightReceiverGuideRow_norm, mul_one]
    exact hold


end QG.Scalar.Records
