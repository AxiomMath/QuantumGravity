import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Integration.Operations.Reach
import QG.Canonical.BlackHoles.PoweredAdmission
import QG.Witness.GridTransfer

/-! Two compared uses have their own grants and actual stocks, prices, and registered
tables. Each operation is evaluated with its retained idle and its actual later operations.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration
open ScalarModel Witness Recognition
open Canonical.Admission
open Canonical.OperatedLimits (Realizes)
open Canonical.ChargeCeilings (Kind)

variable {c : Constants} {x y : Realized c}

section Access

/-- One fixed use at the specified contextual inputs. The registration
refers to exactly the family selected by the common rule. -/
structure ReachedAccess (rule : Rule x) (k : Command) (r : Request x.H)
    (b : Label) (ρ : State x.H) (u : Record) : Prop where
  selected : rule.answer k b ρ u = some r
  registered : Realizes (rule.family k r)

namespace ReachedAccess

variable {rule : Rule x} {k : Command} {r : Request x.H}
  {b : Label} {ρ σ : State x.H} {u : Record}

theorem inputs (h : ReachedAccess rule k r b ρ u) :
    r.background = b ∧ r.stock = ρ ∧ r.history = u :=
  rule.inputs k b ρ u r h.selected

theorem grant (h : ReachedAccess rule k r b ρ u) : rule.grant k r := by
  obtain ⟨hb, hρ, hu⟩ := h.inputs
  change rule.answer k r.background r.stock r.history = _
  rw [hb, hρ, hu]
  exact h.selected

theorem operation (h : ReachedAccess rule k r b ρ u) :
    x.Q.operation r = some r.proposed :=
  rule.installed h.grant

theorem ofAnswer (h : rule.answer k b ρ u = some r)
    (registered : Canonical.OperatedLimits.Installed rule) :
    ReachedAccess rule k r b ρ u := by
  have he := rule.inputs k b ρ u r h
  have hg : rule.grant k r := by
    change rule.answer k r.background r.stock r.history = _
    rw [he.1, he.2.1, he.2.2]
    exact h
  exact ⟨h, registered k r hg⟩

/-- Equivalent presentations preserve the operation, its finite
manufacturer and both prices. The finite preparation and the idle
promise are read against the new presentation of the same state. -/
theorem replace (h : ReachedAccess rule k r b ρ u) (he : SameState ρ σ) :
    ReachedAccess rule k {r with stock := σ} b σ u := by
  have hs : SameState r.stock σ := h.inputs.2.1.symm ▸ he
  refine ⟨?_, ?_⟩
  · rw [rule.presentation k b ρ σ u he, h.selected]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨F⟩ := h.registered.uses i
    exact ⟨⟨F.stock, fun B => (F.prepared B).trans (hs _), F.trace, F.registration⟩⟩
  · intro ε hε bg bs
    obtain ⟨ng, ns, hn⟩ := h.registered.wholeLimit ε hε bg bs
    refine ⟨ng, ns, fun i hg hs' R _ w hw n D hd hd' B hb => ?_⟩
    have hw' : HasMarginal w r.stock :=
      marginalIff.mpr fun T => (marginalIff.mp hw T).trans (hs T).symm
    exact hn i hg hs' R w hw' n D hd hd' B hb
  · obtain ⟨τ, hτ⟩ := h.registered.reached
    exact ⟨τ, fun B => (hτ B).trans (hs _)⟩

end ReachedAccess

variable {Y Z E : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace E] [StandardBorelSpace E]
  {L : Hilbert} {m n : ℕ}

/-- Each prefix law contributes its own grants at its actual posteriors.
This permits different recorded settings, different fields, and a
different suffix on each side of the comparison. -/
theorem independently_used {r : Request x.H} {s : Request y.H}
    (X : Rule x) (Y' : Rule y) (k l : Command)
    (V : Ensemble x.H Y) (W : Ensemble y.H Z)
    (u : Y → Record) (v : Z → Record) (hu : Measurable u) (hv : Measurable v)
    (hx : ∀ᵐ a ∂V.law, X.grant k {r with history := u a, stock := V.state a})
    (hy : ∀ᵐ b ∂W.law, Y'.grant l {s with history := v b, stock := W.state b}) :
    Used x V r u (controlled r.proposed u hu) ∧
      Used y W s v (controlled s.proposed v hv) :=
  ⟨X.used V k r u hu hx, Y'.used W l s v hv hy⟩

/-- Replace the two measurable implementations by their own controlled
versions, up to their respective null sets, through the true suffixes. -/
theorem independently_used_suffix {r : Request x.H} {s : Request y.H}
    {V : Ensemble x.H Y} {W : Ensemble y.H Z} {u : Y → Record} {v : Z → Record}
    {I : Instrument x.H r.port Y r.outcome} {J : Instrument y.H s.port Z s.outcome}
    (hi : Used x V r u I) (hj : Used y W s v J) (hu : Measurable u) (hv : Measurable v)
    (P : Adaptive r.port (Y × r.outcome) L E m)
    (Q : Adaptive s.port (Z × s.outcome) L E n) {δ : ℝ}
    (bound : ReadingBound (P.run (advance V (controlled r.proposed u hu)))
      (Q.run (advance W (controlled s.proposed v hv))) δ) :
    ReadingBound (P.run (advance V I)) (Q.run (advance W J)) δ := by
  intro A ha hA
  rw [((hi.control hu).follow P).evaluate, ((hj.control hv).follow Q).evaluate]
  exact bound A ha hA

end Access

section Registered

/-- The two native grids have independent floors, thresholds and
eligible indices. The thresholds are chosen before either index. -/
def EventuallyBothGrids
    (P : Canonical.Native.Index x → Canonical.Native.Index y → Prop) : Prop :=
  ∀ a b d e, ∃ ag bs dg es : ℕ,
    ∀ (i : QG.Cutoffs.LevelSetting a b x.Q.cutoff.series.threshold)
      (j : QG.Cutoffs.LevelSetting d e y.Q.cutoff.series.threshold),
      ag ≤ i.setting.g → bs ≤ i.setting.s →
      dg ≤ j.setting.g → es ≤ j.setting.s → P ⟨a,b,i⟩ ⟨d,e,j⟩

theorem EventuallyBothGrids.ofEach {P : Canonical.Native.Index x → Prop}
    {Q : Canonical.Native.Index y → Prop}
    (hP : Canonical.Native.EventuallyBoth P) (hQ : Canonical.Native.EventuallyBoth Q) :
    EventuallyBothGrids (fun i j => P i ∧ Q j) := by
  intro a b d e
  obtain ⟨ag, bs, hx⟩ := hP a b
  obtain ⟨dg, es, hy⟩ := hQ d e
  exact ⟨ag, bs, dg, es, fun i j hig his hjg hjs => ⟨hx i hig his, hy j hjg hjs⟩⟩

theorem EventuallyBothGrids.mono
    {P Q : Canonical.Native.Index x → Canonical.Native.Index y → Prop}
    (h : EventuallyBothGrids P) (imp : ∀ i j, P i j → Q i j) : EventuallyBothGrids Q := by
  intro a b d e
  obtain ⟨ag, bs, dg, es, he⟩ := h a b d e
  exact ⟨ag, bs, dg, es, fun i j hig his hjg hjs =>
    imp _ _ (he i j hig his hjg hjs)⟩

variable {r : Request x.H} {s : Request y.H} {X : Rule x} {Y : Rule y}
  {k l : Command} {b d : Label} {ρ : State x.H} {σ : State y.H} {u v : Record}
  {R : Type} [Countable R] {L : Hilbert}
  {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {m n : ℕ}

/-- A full experiment read after its own actual suffix. Both the
native run and the continuum use the same supplied idle state here. -/
def afterTrial (P : Adaptive r.port r.outcome L Z m) (ω : State (joint x.H R))
    (I : Canonical.OperatedLimits.Run x r) : Ensemble (joint L R) Z :=
  (P.idle R).run (outcome (extendInstrument R I) r.history ω)

/-- After the two separate registrations, bridge the actual continuum
experiments by the supplied bound. The native comparisons retain both
failure branches and the two true suffixes. -/
theorem independently_registered_suffix
    (hx : ReachedAccess X k r b ρ u) (hy : ReachedAccess Y l s d σ v)
    (ω : State (joint x.H R)) (ζ : State (joint y.H R))
    (hω : HasMarginal ω ρ) (hζ : HasMarginal ζ σ)
    (P : Adaptive r.port r.outcome L Z m) (Q : Adaptive s.port s.outcome L Z n)
    {δ η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (bridge : ReadingBound (afterTrial P ω r.proposed) (afterTrial Q ζ s.proposed) δ) :
    EventuallyBothGrids fun i j =>
      ReadingBound (afterTrial P ω (X.family k r i)) (afterTrial Q ζ (Y.family l s j))
        (η + δ + θ) := by
  have hω' : HasMarginal ω r.stock := hx.inputs.2.1.symm ▸ hω
  have hζ' : HasMarginal ζ s.stock := hy.inputs.2.1.symm ▸ hζ
  have H := wholeLimitIdleSuffix hx.registered.wholeLimit η hη
  have I := wholeLimitIdleSuffix hy.registered.wholeLimit θ hθ
  apply (EventuallyBothGrids.ofEach H I).mono
  intro i j h A hA hB
  have hL := h.1 R ω hω' L Z m P A hA hB
  have hR := h.2 R ζ hζ' L Z n Q A hA hB
  let a := (afterTrial P ω (X.family k r i)).evaluate A
  let b := (afterTrial P ω r.proposed).evaluate A
  let d := (afterTrial Q ζ s.proposed).evaluate A
  let e := (afterTrial Q ζ (Y.family l s j)).evaluate A
  have hAB : ‖a - b‖ ≤ η := hL
  have hBD : ‖b - d‖ ≤ δ := bridge A hA hB
  have hDE : ‖d - e‖ ≤ θ := by rw [norm_sub_rev]; exact hR
  change ‖a - e‖ ≤ η + δ + θ
  exact (norm_sub_le_norm_sub_add_norm_sub a d e).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b d).trans (add_le_add hAB hBD)) hDE)

/-- Conditioning is allowed on a common output event after the two
suffixes, using the positive lower bounds of the two actual laws. -/
theorem independently_conditioned_suffix
    (hx : ReachedAccess X k r b ρ u) (hy : ReachedAccess Y l s d σ v)
    (ω : State (joint x.H R)) (ζ : State (joint y.H R))
    (hω : HasMarginal ω ρ) (hζ : HasMarginal ζ σ)
    (P : Adaptive r.port r.outcome L Z m) (Q : Adaptive s.port s.outcome L Z n)
    {δ η θ p : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hp : 0 < p)
    (bridge : ReadingBound (afterTrial P ω r.proposed) (afterTrial Q ζ s.proposed) δ)
    {D : Set Z} (hD : MeasurableSet D) :
    EventuallyBothGrids fun i j =>
      let V := afterTrial P ω (X.family k r i)
      let W := afterTrial Q ζ (Y.family l s j)
      ∀ (hV : p ≤ V.law.real D) (hW : p ≤ W.law.real D),
        ReadingBound (V.condition D (hp.trans_le hV)) (W.condition D (hp.trans_le hW))
          (2 * (η + δ + θ) / p) :=
  (independently_registered_suffix hx hy ω ζ hω hζ P Q hη hθ bridge).mono
    (fun _ _ h hV hW => h.condition hD hp hV hW)

end Registered

section Ceiling

variable {Z : Type} [MeasurableSpace Z] {K : Hilbert}

/-- A spectral charge on one retained event of the actual final state.
The event probability is part of the reading. -/
def terminalCharge (V : Ensemble K Z) (D : Set Z) (A : Spectrum K)
    (kind : Kind) (ceiling : ℝ) : ℝ :=
  (V.read D (A.bounded fun e => (kind.cap ceiling e : ℂ))).re

theorem terminalCharge_zero (V : Ensemble K Z) {D : Set Z} (h : V.law D = 0)
    (A : Spectrum K) (kind : Kind) (ceiling : ℝ) :
    terminalCharge V D A kind ceiling = 0 := by
  simp [terminalCharge, Ensemble.read, setIntegral_measure_zero _ h]

theorem terminalCharge_le {V W : Ensemble K Z} {δ : ℝ} (h : ReadingBound V W δ)
    {D : Set Z} (hD : MeasurableSet D) (A : Spectrum K) (kind : Kind)
    {ceiling : ℝ} (hc : 0 < ceiling) :
    |terminalCharge V D A kind ceiling - terminalCharge W D A kind ceiling| ≤ ceiling * δ := by
  let B := A.bounded fun e => (kind.cap ceiling e : ℂ)
  have hB : ‖B‖ ≤ ceiling := boundedNorm A (kind.cap_borel ceiling) hc.le fun e => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (kind.cap_bound ceiling e).trans_eq (max_eq_right hc.le)
  let T := (↑ceiling⁻¹ : ℂ) • B
  have hT : ‖T‖ ≤ 1 := by
    rw [show ‖T‖ = ceiling⁻¹ * ‖B‖ by
      simp only [T, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]]
    exact (inv_mul_le_iff₀ hc).mpr (hB.trans_eq (mul_one _).symm)
  have he : B = (ceiling : ℂ) • T := by
    rw [show (ceiling : ℂ) • T = ((ceiling : ℂ) * (↑ceiling⁻¹ : ℂ)) • B from
      smul_smul _ _ _]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  have hscale (F : Ensemble K Z) : F.read D B = (ceiling : ℂ) * F.read D T := by
    conv_lhs => rw [he]
    simp only [Ensemble.read, readScale, integral_const_mul]
  change |(V.read D B).re - (W.read D B).re| ≤ ceiling * δ
  rw [← Complex.sub_re, hscale V, hscale W, ← mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left (h.event hD hT) hc.le

variable [StandardBorelSpace Z]

/-- Compare two actual independently registered experiments through the
same physical charge test after their respective full suffixes. -/
theorem independently_registered_charge {r : Request x.H} {s : Request y.H}
    {X : Rule x} {Y : Rule y} {k l : Command} {b d : Label}
    {ρ : State x.H} {σ : State y.H} {u v : Record}
    {R : Type} [Countable R] {L : Hilbert} {m n : ℕ}
    (hx : ReachedAccess X k r b ρ u) (hy : ReachedAccess Y l s d σ v)
    (ω : State (joint x.H R)) (ζ : State (joint y.H R))
    (hω : HasMarginal ω ρ) (hζ : HasMarginal ζ σ)
    (P : Adaptive r.port r.outcome L Z m) (Q : Adaptive s.port s.outcome L Z n)
    {δ η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (bridge : ReadingBound (afterTrial P ω r.proposed) (afterTrial Q ζ s.proposed) δ)
    {D : Set Z} (hD : MeasurableSet D) (A : Spectrum (joint L R)) (kind : Kind)
    {ceiling : ℝ} (hc : 0 < ceiling) :
    EventuallyBothGrids fun i j =>
      |terminalCharge (afterTrial P ω (X.family k r i)) D A kind ceiling -
        terminalCharge (afterTrial Q ζ (Y.family l s j)) D A kind ceiling| ≤
        ceiling * (η + δ + θ) :=
  (independently_registered_suffix hx hy ω ζ hω hζ P Q hη hθ bridge).mono
    (fun _ _ h => terminalCharge_le h hD A kind hc)

end Ceiling

section Switched

open Canonical.Stations

/-- Payment evidence for the concrete switched trajectory. The actual
pointer law is read after the same run whose reached charges are tested.
The stock is the one in the granted request, including on missed trials. -/
structure SwitchedPayment (r : Request x.H) where
  kit : Apparatus x
  equipment : State kit.equipment
  drive : ℝ → Op kit.H
  start : ℝ
  stop : ℝ
  evolution : ℝ → Unitary kit.H kit.H
  ordered : Evolved kit drive start stop evolution
  switching : PowerTrace drive (fun t => (reachedChannel kit equipment evolution t).pull) start stop
  pointer : Instrument kit.H r.port Record r.outcome
  actual : ∀ D, MeasurableSet D → ∀ B,
    (r.proposed.event r.history D).pull B =
      (reachedChannel kit equipment evolution stop).pull ((pointer.event r.history D).pull B)
  peak : ∀ t ∈ Set.Icc start stop, ∃ q : State kit.H,
    Reduced (reachedChannel kit equipment evolution t).pull r.stock q ∧ TotalPrice kit q r.peak
  nonnegative : 0 ≤ r.work
  work : billedWork drive (fun t => (reachedChannel kit equipment evolution t).pull)
    r.stock start stop stop ≤ ENNReal.ofReal r.work

namespace SwitchedPayment

variable {r : Request x.H} (P : SwitchedPayment r)

theorem prefixWork {t : ℝ} (ht : t ≤ P.stop) :
    (billedWork P.drive (fun s => (reachedChannel P.kit P.equipment P.evolution s).pull)
      r.stock P.start P.stop t).toReal ≤ r.work :=
  prefix_work_le_request P.kit r P.equipment P.evolution P.drive ht P.nonnegative P.work

/-- The equipment and field moments are bounded at the same reached
prefix, with both reductions from the actual apparatus state. -/
theorem peak_at {t : ℝ} (ht : t ∈ Set.Icc P.start P.stop) :
    ∃ (q : State P.kit.H) (f : State x.H) (a : State P.kit.equipment),
      Reduced (reachedChannel P.kit P.equipment P.evolution t).pull r.stock q ∧
      Reduced P.kit.split.left.pull q f ∧ Reduced P.kit.split.right.pull q a ∧
      f.mean x.D.energy ≠ ⊤ ∧ a.mean P.kit.A ≠ ⊤ ∧
      stateMean f x.D.energy + stateMean a P.kit.A ≤ r.peak := by
  obtain ⟨q, hq, hp⟩ := P.peak t ht
  obtain ⟨f, a, hf, ha, hff, haf, hh⟩ := total_price_bounds P.kit hp
  exact ⟨q, f, a, hq, hf, ha, hff, haf, hh⟩

variable {R : Type} [Countable R]

theorem prefix_idle (ω : State (joint x.H R)) (hm : HasMarginal ω r.stock)
    {t : ℝ} (ht : t ≤ P.stop) :
    (billedWork P.drive
      (fun s B => amplify R ((reachedChannel P.kit P.equipment P.evolution s).pull B))
      ω P.start P.stop t).toReal ≤ r.work := by
  have hred : Reduced (amplify R) ω r.stock := fun T => (marginalIff.mp hm T).symm
  rw [show (fun s B => amplify R ((reachedChannel P.kit P.equipment P.evolution s).pull B)) =
    (fun s => amplify R ∘ (reachedChannel P.kit P.equipment P.evolution s).pull) from rfl,
    billedWork_reduced _ _ _ _ _ hred]
  exact P.prefixWork ht

/-- The physical pointer, including its failure event, reads the actual
paid trajectory. Adding an arbitrary spectator does not change a local
pointer reading at the same marginal. -/
theorem event_idle (ω : State (joint x.H R)) (hm : HasMarginal ω r.stock)
    {D : Set r.outcome} (hD : MeasurableSet D) (B : Op r.port) :
    ω.read ((extendOp R (r.proposed.event r.history D)).pull (amplify R B)) =
      r.stock.read ((reachedChannel P.kit P.equipment P.evolution P.stop).pull
        ((P.pointer.event r.history D).pull B)) :=
  (extendedTest _ hm B).trans (congrArg r.stock.read (P.actual D hD B))

end SwitchedPayment
end Switched

section Autonomous

open ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Canonical.BH.Driven

variable {w : Field x} {J : ℝ} {F : Barrier} {f : Factors x}
  {B : Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {i : Bool} {R : ℝ}
  {d : Mesh} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
  {z : Q.Settings}

/-- The armed blank and loaded stock are separately installed requests
on the same autonomous hardware and recorded draw. Their signed work
difference follows from the two actual energy balances. -/
theorem autonomous_paid_pair (V : Run Q z) (rule : Rule x)
    (k n : ℕ) (γ : ℝ) (granted : grantedRun V rule k n γ)
    (w : Letters.E) (hw : ‖w‖ = 1) :
    let u : Record := (settingNumber (Q := Q) z, 0)
    let loaded := poweredLoadedRequest V 0 u w hw
    let blank := poweredBlankRequest V 0 u
    Installed x loaded ∧ Installed x blank ∧
      ∀ t ∈ Set.Icc 0 V.engine.stop,
        Integrable id (V.engine.total.law (V.engine.atTime t (Q.incoming w))) ∧
        Integrable id (V.engine.total.law (V.engine.atTime t x.o)) ∧
        loaded.peak = rawMean V.engine.total (V.engine.atTime t (Q.incoming w)) ∧
        blank.peak = rawMean V.engine.total (V.engine.atTime t x.o) ∧
        poweredWork V.engine (Q.incoming w) t - poweredWork V.engine x.o t =
          (poweredBaseControl V.engine (Q.incoming w) t -
            poweredBaseControl V.engine (Q.incoming w) 0) -
          (poweredBaseControl V.engine x.o t - poweredBaseControl V.engine x.o 0) := by
  dsimp only
  obtain ⟨charges, _, blank, loaded, _, _⟩ := granted
  refine ⟨rule.installed (loaded w hw).1, rule.installed blank.1, fun t ht => ?_⟩
  let u : Record := (settingNumber (Q := Q) z, 0)
  have hp := poweredRequestPeak V 0 u (v := Q.incoming w)
    (hv := (Q.incoming.norm_map w).trans hw) (charges.means.1 w hw) t
  have hb := poweredRequestPeak V 0 u (v := x.o)
    (hv := QG.Cutoffs.vacuumNorm x.D) charges.means.2 t
  refine ⟨hp.1, hb.1, hp.2, hb.2, ?_⟩
  rw [EngineBill.work V.engine (charges.loaded w hw) (engineStop_nonneg V) ht,
    EngineBill.work V.engine charges.blank (engineStop_nonneg V) ht]

end Autonomous

section Masks

/-- Use both independently checked fits on their own finite masks.
The same ranges of masks and compact dates are tested before either
native count is chosen. The port comparison includes both contractions,
the coherent failure column, and arbitrary retained idle states. -/
theorem independently_registered_grids
    {n d m : ℕ} {Mask : Type} [Finite Mask] {G : ℕ → Hilbert}
    {S : Set (Fin n → ℝ)} (b : OrthonormalBasis (Fin d) ℂ (G 0).E)
    (hS : IsCompact S)
    (Ux : Mask → Canonical.Native.Index x → (Fin n → ℝ) → Stages G)
    (Uy : Mask → Canonical.Native.Index y → (Fin n → ℝ) → Stages G)
    (Vx Vy : Mask → (Fin n → ℝ) → Stages G)
    (hx : FullFit x.Q.cutoff x.C x.Q.embed) (hy : FullFit y.Q.cutoff y.C y.Q.embed)
    (gx : ∀ a s, GridTests x b m S (fun k i => Ux k ⟨a,s,i⟩) Vx)
    (gy : ∀ a s, GridTests y b m S (fun k i => Uy k ⟨a,s,i⟩) Vy)
    {ε : ℝ} (hε : 0 < ε) :
    EventuallyBothGrids fun i j =>
      ∀ k t, t ∈ S → PortComparison (Ux k i t) (Vx k t) m ε ∧
        PortComparison (Uy k j t) (Vy k t) m ε := by
  intro a s b d
  obtain ⟨X, hX⟩ := gridTransfer hx hS (gx a s) hε
  obtain ⟨Y, hY⟩ := gridTransfer hy hS (gy b d) hε
  refine ⟨X, X, Y, Y, fun i j hig his hjg hjs k t ht => ?_⟩
  exact ⟨(hX i hig his k t ht).1, (hY j hjg hjs k t ht).1⟩

end Masks

end QG.Scalar.Integration
