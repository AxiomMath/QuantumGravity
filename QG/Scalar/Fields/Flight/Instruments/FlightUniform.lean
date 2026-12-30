import QG.Scalar.Fields.Flight.Instruments.FlightReturned
import QG.Scalar.Fields.Flight.Instruments.FlightAdjoint
import QG.Scalar.Fields.Flight.Instruments.FlightCompact
import QG.Scalar.Fields.Flight.Instruments.FlightSelect

/-! Choose a common physical character before testing compact lists of
vectors. The same choice serves every truncation of the mode integrals,
the full signed family, and both orientations of each Weyl letter. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Witness QG.Scalar.Laboratory QG.Approximation QG.Scalar.Dynamics.Einstein
open _root_.QG.Scalar.Geometry (x_zero)
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {S : Sectors x.H} {A : Shear c} {B : WhiteBasis}
    {e : Canonical.Background x} {T : History → Tangent}
    {factors : Factors x} {U : Set History}

/-- The signed singleton family is arbitrary. A countable collection
of compact label sets can include all bounded pieces of an unbounded
Gaussian integral. One centre fits the entire collection. -/
theorem flight_uniform
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (hAssigned : Assigned x factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀)
    (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) {F : Geometry.EinsteinFlow c}
    {M : ℝ} (hM : 1 ≤ M) (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (hU : Canonical.GoodFamily e U) (hlen : ∀ d ∈ U, d.length = 1)
    (marks : ExtractedMarks w e T factors S U)
    {α : Type} (z : α → Label) (t : α → ℝ) (hd : ∀ i, [(z i,t i)] ∈ U)
    (K : ℕ → Set Amp) (hK : ∀ m, IsCompact (ampLp '' K m))
    (hValid : ∀ m f, f ∈ K m → Amplitude f) :
    ∃ y : ℝ → α → Amp, (∀ l i, SmoothEnergy (y l i) ∧ Amplitude (toAmp c (y l i))) ∧
      (∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i, xNorm 6 (y l i - Canonical.follow e [(z i,t i)]) ≤ ε) ∧
      ∀ m (V : Set x.H.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
        ∀ i f, f ∈ K m → ∀ v ∈ V,
          let W := cis (-2*l*(pairAmp (toAmp c (y l i)) f).im) •
            (faceFlight w (z i) l (t i)).pull (unitaryOp (w.W (dilate l f)))
          let D := unitaryOp (x.F.D ((T [(z i,t i)]).inverse f))
          ‖W v - D v‖ ≤ ε ∧ ‖W.adjoint v - D.adjoint v‖ ≤ ε := by
  let history (i : α) : History := [(z i,t i)]
  let labels (m : ℕ) := insert (0 : Amp) (K m ∪ Neg.neg '' (K m))
  have hLabels (m : ℕ) : IsCompact (ampLp '' labels m) ∧ ∀ f ∈ labels m, Amplitude f := by
    obtain ⟨hc,hv⟩ := flight_compact_signed (hK m) (hValid m)
    refine ⟨?_,?_⟩
    · unfold labels
      rw [image_insert_eq]
      exact hc.insert _
    · rintro f (rfl | hf)
      · exact zero_amplitude
      exact hv f hf
  let E (l : ℝ) (i : α) (a f : Amp) (v : x.H.E) :=
    ‖(cis (-2*l*(pairAmp (toAmp c a) f).im) •
      (faceFlight w (z i) l (t i)).pull (unitaryOp (w.W (dilate l f)))) v -
        x.F.D ((T (history i)).inverse f) v‖
  let cost (l : ℝ) (i : α) (a f : Amp) (v : x.H.E) :=
    max (xNorm 6 (a - Canonical.follow e (history i))) (E l i a f v)
  let P (_ : ℝ) (_ : α) (a : Amp) := SmoothEnergy a ∧ Amplitude (toAmp c a)
  have h₀ (l : ℝ) (i : α) : P l i 0 :=
    ⟨x_zero,by rw [toAmp_zero]; exact zero_amplitude⟩
  have hLip (l : ℝ) (_ : 0 < l) (i : α) (a : Amp) (_ : P l i a) (m : ℕ)
      (f : Amp) (_ : f ∈ labels m) (v u : x.H.E) :
      cost l i a f v ≤ cost l i a f u + 2 * ‖v-u‖ :=
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      ((flight_error_lipschitz w l (z i) (t i) (toAmp c a) f (T (history i)) v u).trans
        (add_le_add_left (le_max_right _ _) _))
  have hMark (i : α) : Mark (history i) (history i) :=
    Or.inr ⟨0,by simp [history],1,⟨zero_le_one,le_rfl⟩,by simp [history,prefixAt]⟩
  obtain ⟨C,hC,hBound⟩ := markedInverseBound_of_signedGreen e T hT hM hGreen hU
  have hSelect := flight_select (H := x.H) labels P cost h₀ hLip
  suffices h : ∃ y : ℝ → α → Amp, (∀ l i, P l i (y l i)) ∧
      ∀ m (V : Set x.H.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
        ∀ i f, f ∈ labels m → ∀ v ∈ V, cost l i (y l i) f v ≤ ε by
    obtain ⟨y,hy,hu⟩ := h
    refine ⟨y,hy,?_,?_⟩
    · intro ε hε
      filter_upwards [hu 0 {0} isCompact_singleton ε hε] with l hl i
      exact (max_le_iff.mp (hl i 0 (mem_insert _ _) 0 (mem_singleton _))).1
    intro m V hV ε hε
    filter_upwards [hu m V hV ε hε,eventually_gt_atTop (0:ℝ)] with l hu hl i f hf v hv
    have hE (g : Amp) (hg : g ∈ labels m) : E l i (y l i) g v ≤ ε :=
      (max_le_iff.mp (hu i g hg v hv)).2
    refine ⟨hE f (mem_insert_of_mem _ (Or.inl hf)),?_⟩
    rw [flight_negative_pull w hl _ _ (hy l i).2 (hValid m f hf),
      flight_negative_target hF _ (hValid m f hf)]
    exact hE (-f) (mem_insert_of_mem _ (Or.inr (mem_image_of_mem _ hf)))
  apply hSelect
  intro l i hl hp
  obtain ⟨σ,hσ,hFit⟩ := marks 1 hlen l (history ∘ i) (history ∘ i) hl hp
    (fun n => hd (i n)) (fun n => hMark (i n))
  obtain ⟨y,hy,hClose,hReturned⟩ := flight_returned hx hF orders hAssigned
    hProtect hLow hT hU (z := z ∘ i ∘ σ) (t := t ∘ i ∘ σ)
    (d := history ∘ i ∘ σ) (hl.comp hσ.tendsto_atTop) (fun n => hp (σ n))
    (fun n => hd (i (σ n))) (fun n => hMark (i (σ n))) hC
    (fun n => hBound _ (hd (i (σ n))) _ (hMark (i (σ n)))) hFit
  refine ⟨σ,y,hσ,fun n => ⟨hy.smooth n,hy.valid n⟩,?_⟩
  intro m v ε hε
  have hColumn := flight_compact_labels (hLabels m).1 (hLabels m).2
    (fun n f => E (l (σ n)) (i (σ n)) (y n) f v)
    (fun f g hf hg ht => hReturned f g hf hg ht v)
  filter_upwards [hClose.eventually_le_const hε,hColumn ε hε] with n hn h f hf
  exact max_le hn (h f hf)

end QG.Scalar.Fields
