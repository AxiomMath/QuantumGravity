import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedPull
import QG.Scalar.Dynamics.Einstein.Fluctuations.WaitPowers
import QG.Scalar.Dynamics.Einstein.Fluctuations.VanishingFrame
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedWords
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFaces
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedKick
import QG.Scalar.Dynamics.Einstein.Fluctuations.UnplacedWait
import QG.Witness.PaddedAssignment

/-! From the one-wait expansion to the simultaneous trajectory and
fluctuation tests. The segment ending at the moving observation date
is included in the product. Both energy tests use its reached column. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Witness Boson Fields QG.Approximation
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open private WaitRankCutoff.common_length from QG.Scalar.Fields.Peierls.WaitRankCutoff
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {A : Shear c} {B : WhiteBasis} {T : History → Tangent}
    {factors : Factors x} {U : Set History}

/-- The fitted physical centres, inverse tangents, and per-segment comparison of
`sp:II:dy:fit` and `sp:II:dy:moving`. Shorter prefixes use the zero impulses and durations
of the default extension. -/
def FittedTrack (w : Field x) (e : Canonical.Background x) (T : History → Tangent)
    (factors : Factors x) (S : Sectors x.H) (N : ℕ) (L : ℕ → ℝ) (h : ℕ → History)
    (reading : (ℕ → Amp) → Prop := fun y =>
      FrameReadings w factors S L y (fun n => Canonical.follow e (h n))
        (fun n => e.E (Canonical.follow e (h n)))) : Prop :=
  ∃ (y : ℕ → ℕ → Amp) (R : ℕ → ℕ → Tangent),
    (∀ n, y 0 n = 0) ∧
    (∀ i ≤ N, FittedCentre c L (y i) ∧
      Tendsto (fun n => xNorm 6 (y i n - Canonical.follow e ((h n).take i))) atTop (𝓝 0)) ∧
    (∀ i < N, ∃ K ≥ (0 : ℝ),
      (∀ᶠ n in atTop, ∀ a, Amplitude a → normAmp ((R i n).inverse a) ≤ K * normAmp a) ∧
      ∀ f, Probe c f →
        Tendsto (fun n => normAmp ((R i n).inverse (suffixLabel T h (i+1) n f) -
          suffixLabel T h i n f)) atTop (𝓝 0)) ∧
    reading (y N) ∧
    ∀ i < N,
      let t := fun n => waitTime (h n) i
      let a := fun n => y i n + energyData c ((h n)[i]?.getD (0,0)).1
      let b := y (i+1)
      ∃ V, UnplacedExpansion w factors S L t a b V ∧
        ∀ n f, Amplitude f → ∀ (s : ℝ) v,
          S.displacement (s • f) (V n v) = V n (S.displacement (s • (R i n).inverse f) v)

def FittedMarks (w : Field x) (e : Canonical.Background x) (T : History → Tangent)
    (factors : Factors x) (S : Sectors x.H) (U : Set History) : Prop :=
  ∀ N, (∀ d ∈ U, d.length = N) →
  ∀ (L : ℕ → ℝ) (d h : ℕ → History), Tendsto L atTop atTop →
    (∀ n, 0 < L n) → (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    FittedTrack w e T factors S N L h

def TerminalFrame (w : Field x) (e : Canonical.Background x) (f : Factors x)
    (S : Sectors x.H) (L : ℕ → ℝ) (h : ℕ → History) (y : ℕ → Amp) : Prop :=
  let z := fun n => Canonical.follow e (h n)
  FrameReadings w f S L y z (fun n => e.E (z n)) ∨ VanishingFrame w f S L y z

theorem FittedTrack.terminal {N : ℕ} {L : ℕ → ℝ} {k : ℕ → History}
    (h : FittedTrack w e T factors S N L k) :
    FittedTrack w e T factors S N L k (TerminalFrame w e factors S L k) := by
  obtain ⟨y,R,hZero,hy,hInv,hRead,hStep⟩ := h
  exact ⟨y,R,hZero,hy,hInv,Or.inl hRead,hStep⟩

/-- One strict extraction per moving mark. The word argument will
choose a common further subsequence for any finite list. -/
def ExtractedMarks (w : Field x) (e : Canonical.Background x) (T : History → Tangent)
    (factors : Factors x) (S : Sectors x.H) (U : Set History) : Prop :=
  ∀ N, (∀ d ∈ U, d.length = N) →
  ∀ (L : ℕ → ℝ) (d h : ℕ → History), Tendsto L atTop atTop →
    (∀ n, 0 < L n) → (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ FittedTrack w e T factors S N (L ∘ φ) (h ∘ φ)
      (TerminalFrame w e factors S (L ∘ φ) (h ∘ φ))

theorem FittedMarks.extract (h : FittedMarks w e T factors S U) :
    ExtractedMarks w e T factors S U :=
  fun N hN L d k hL hp hd hm => ⟨id,strictMono_id,(h N hN L d k hL hp hd hm).terminal⟩

private theorem marked_length {d h : History} (hm : Mark d h) : h.length ≤ d.length := by
  rcases hm with rfl | ⟨i, hi, s, _, rfl⟩
  · exact Nat.zero_le _
  rw [prefixAt_eq d hi, List.length_append, List.length_take, min_eq_left hi.le]
  exact hi

private def markedEnergies (w : Field x) (e : Canonical.Background x) (L : ℝ) (k : History) (ε : ℝ) : Prop :=
  let u := run w L k x.o
  let z := Canonical.follow e k
  chargeRms x u (L • (e.E z, flux z)) (L * ε) ∧
    rms x.F.energy u (L * normAmp z ^ 2) (L * ε)

theorem FittedTrack.transport (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hAssigned : Assigned x factors) (hBounds : Canonical.FactorBounds factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) (hU : Canonical.GoodFamily e U)
    {N : ℕ} (hN : ∀ d ∈ U, d.length = N) {L : ℕ → ℝ} {d k : ℕ → History}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hd : ∀ n, d n ∈ U)
    (hm : ∀ n, Mark (d n) (k n))
    (h : FittedTrack w e T factors S N L k (TerminalFrame w e factors S L k)) :
    MarkTransport w e S T L k ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, markedEnergies w e (L n) (k n) ε := by
  obtain ⟨y, R, hZero, hy, hInv, hRead, hStep⟩ := h
  have hs : SignedSegments w S L k N y R := by
    intro i hi
    obtain ⟨V, hV, hDisp⟩ := hStep i hi
    choose r hr he using fun n => marked_restart e (regular_of_goodFamily e hU (hd n)) (hm n) i
    obtain ⟨hy₀, hyStart⟩ := hy i hi.le
    obtain ⟨hb, hyEnd⟩ := hy (i+1) hi
    have ha := hy₀.kick hU hL hd hm i
    have hStart : Tendsto (fun n => xNorm 6 (y i n +
        energyData c ((k n)[i]?.getD (0,0)).1 - Canonical.follow e (r n))) atTop (𝓝 0) := by
      apply hyStart.congr
      intro n
      rw [xNorm_eq_of_ae 6 (Filter.EventuallyEq.rfl.sub (he n)), Canonical.restart,
        add_sub_add_right_eq_sub]
    have hInstalled := hV.install hAssigned hx hF hProtect hLow hU hL hp hd hr
      (fun n => marked_take (hm n) (i+1)) ha hb hStart hyEnd
    exact ⟨V, wait_transport hL hp (cutWait_powers w hx hF orders hL ha.moments hb.moments)
      (cutWait_powers w hx hF orders hL hb.moments ha.moments) hInstalled, hDisp⟩
  have hLen (n : ℕ) : (k n).length ≤ N := (marked_length (hm n)).trans_eq (hN _ (hd n))
  obtain ⟨hyN, hClose⟩ := hy N le_rfl
  simp only [fun n => List.take_of_length_le (hLen n)] at hClose
  have hAmp (n : ℕ) := (Geometry.Dirichlet.amplitude_norm_of_X (hyN.smooth n 2)).1
  have hCentre := hyN.amplitude_close (fun n => (mark_bound e hU (hd n) (hm n)).1 6) hClose
  have hPull (f : Amp) (hf : Probe c f) :
      Tendsto (fun n => normAmp (signedPull R N n f - (T (k n)).inverse f)) atTop (𝓝 0) := by
    apply signedPull_tendsto e T hT k N hLen R f hf.1
    intro i hi
    obtain ⟨K,hK,hBound,hConv⟩ := hInv i hi
    exact ⟨K,hK,hBound,hConv f hf⟩
  obtain ⟨ht, hRun⟩ := hs.mark hx hp hLen hZero (fun i hi => (hy i hi).1.valid) hAmp hCentre hPull
  have hv : JointColumn (S.jointEnergy c.hbar 1) L (fun _ => x.o) := by
    have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
    rw [ho]
    exact JointColumn.vacuum S c.hbar hL
  refine ⟨ht,?_⟩
  rcases hRead with hRead | hRead
  · exact hRead.rms hx hF hJ orders hAssigned hBounds hProtect hLow hU hL hp hd hm hyN
      hClose (hRun _ hv)
  · exact hRead.rms hx hF hJ hAssigned hBounds hProtect hLow hU hL hp hd hm hyN
      hClose (hRun _ hv)

/-- The field reading, four charge readings and oscillator energy hold
at one family threshold. The same signed product supplies all the
column comparisons needed before and after insertions. -/
theorem extracted_transport_and_moves (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hAssigned : Assigned x factors) (hBounds : Canonical.FactorBounds factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) (hU : Canonical.GoodFamily e U) (h : ExtractedMarks w e T factors S U) :
    ExtractedTransport w e S T U ∧
    ∀ f, Probe c f → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ U, Canonical.Moves w e L ε d f := by
  obtain ⟨N, hN⟩ := WaitRankCutoff.common_length hU
  have both (L : ℕ → ℝ) (d k : ℕ → History) (hL : Tendsto L atTop atTop)
      (hp : ∀ n, 0 < L n) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (k n)) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ MarkTransport w e S T (L ∘ φ) (k ∘ φ) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, markedEnergies w e (L (φ n)) (k (φ n)) ε := by
    obtain ⟨φ,hφ,H⟩ := h N hN L d k hL hp hd hm
    exact ⟨φ,hφ,H.transport hx hF hJ orders hAssigned hBounds hProtect hLow hT hU hN
      (d := d ∘ φ) (hL.comp hφ.tendsto_atTop) (fun n => hp (φ n))
      (fun n => hd (φ n)) (fun n => hm (φ n))⟩
  have ht : ExtractedTransport w e S T U := by
    intro L d k hL hp hd hm
    obtain ⟨φ,hφ,hMark,_⟩ := both L d k hL hp hd hm
    exact ⟨φ,hφ,hMark⟩
  refine ⟨ht, fun f hf ε hε => ?_⟩
  have hEnergy : ∀ᶠ L in atTop, ∀ d ∈ U, ∀ k, Mark d k → markedEnergies w e L k ε := by
    refine eventually_marked_extract (U := U) Mark (fun L k => markedEnergies w e L k ε) ?_
    intro L d k hL hp hd hm
    obtain ⟨φ,hφ,_,hE⟩ := both L d k hL hp hd hm
    exact ⟨φ,hφ,hE ε hε⟩
  filter_upwards [field_rms_of_extracted hx hF hJ hU ht hf ε hε, hEnergy] with L hField hE
  exact fun d hd k hk => ⟨hField d hd k hk, hE d hd k hk⟩

theorem transport_and_moves (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hAssigned : Assigned x factors) (hBounds : Canonical.FactorBounds factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) (hU : Canonical.GoodFamily e U) (h : FittedMarks w e T factors S U) :
    FamilyTransport w e S T U ∧
    ∀ f, Probe c f → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ U, Canonical.Moves w e L ε d f := by
  refine ⟨?_,(extracted_transport_and_moves hx hF hJ orders hAssigned hBounds hProtect hLow
    hT hU h.extract).2⟩
  obtain ⟨N,hN⟩ := WaitRankCutoff.common_length hU
  intro L d k hL hp hd hm
  exact ((h N hN L d k hL hp hd hm).terminal.transport hx hF hJ orders hAssigned hBounds hProtect hLow
    hT hU hN hL hp hd hm).1

variable {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "W" => D.field F p o
local notation "E" => D.background F p o

set_option backward.isDefEq.respectTransparency false in
theorem trajectories_of_extracted_marks (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (h : ∀ U, Canonical.GoodFamily E U →
      ExtractedMarks W E D.S (D.factors F p o) completedSectors U) :
    Canonical.Trajectories W E D.S := by
  refine ⟨D.linearizes, fun U hU => ?_⟩
  have hAssigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds (D.factors F p o) :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  obtain ⟨ht, hMoves⟩ := extracted_transport_and_moves (x := D.final F p o) (w := W) (e := E)
    (A := lateShear c) (S := completedSectors) (B := whiteBasis) (T := D.S) (factors := D.factors F p o)
    rfl rfl F.finalLaws.field.1 orders hAssigned hBounds (D.centres F p o le_rfl) hLow D.linearizes hU (h U hU)
  exact ⟨hMoves, registeredWordsOfExtracted D F p o hU ht⟩

set_option backward.isDefEq.respectTransparency false in
theorem trajectories_of_fitted_marks (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (h : ∀ U, Canonical.GoodFamily E U →
      FittedMarks W E D.S (D.factors F p o) completedSectors U) :
    Canonical.Trajectories W E D.S :=
  trajectories_of_extracted_marks D F p o orders hLow (fun U hU => (h U hU).extract)

end QG.Scalar.Dynamics.Einstein
