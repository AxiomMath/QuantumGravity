import QG.Canonical.MovingMasks
import QG.Canonical.ChargeCeilings
import QG.Canonical.CommonAdmission
import QG.Witness.JoinedInstrument

/-! Operational limits for Theorem 16. Independent count removal for the whole supplied
request at its stored history, including the record and the spectator on every branch. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace QG.Canonical.OperatedLimits

open QG.ScalarModel QG.Witness QG.Approximation

abbrev History := ℕ × (ℕ → ℝ)

variable {c : Constants} (x : Realized c) (r : Request x.H)

abbrev Run := Instrument x.H r.port History r.outcome

/-- At this site prepare the actual input in oscillator coordinates.
Register the whole unnormalized instrument on that carrier. -/
structure FiniteUse (whole : Native.Family x r) (i : Native.Index x) where
  stock : State (x.Q.cutoff.H i.site)
  prepared : Reduced (isometry (x.Q.embed i.site).symm.toLinearIsometry) r.stock stock
  trace : Instrument (x.Q.cutoff.H i.site) r.port History r.outcome
  registration : ∀ D, MeasurableSet D → ∀ B,
    ((whole i).event r.history D).pull B =
      isometry (x.Q.embed i.site).symm.toLinearIsometry ((trace.event r.history D).pull B)

variable {x r}
variable {R : Type} [Countable R]

/-- An unnormalized record reading against a disjoint simple joint test.
The tests may distinguish different outputs on different record events. -/
def read (P : Run x r) (ρ : State (joint x.H R)) {n : ℕ}
    (D : Fin n → Set r.outcome) (B : Fin n → Op (joint r.port R)) : ℂ :=
  ∑ j, ρ.read (((extendInstrument R P).event r.history (D j)).pull (B j))

/-- An error bound on all record masks before conditioning, including
an arbitrary idle on the specified stock. -/
def CompleteAt (P : Run x r) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Countable R] (ρ : State (joint x.H R)), HasMarginal ρ r.stock →
    ∀ (n : ℕ) (D : Fin n → Set r.outcome), (∀ j, MeasurableSet (D j)) →
      Pairwise (fun j k => Disjoint (D j) (D k)) →
    ∀ B : Fin n → Op (joint r.port R), (∀ j, ‖B j‖ ≤ 1) →
      ‖read P ρ D B - read r.proposed ρ D B‖ < ε

def WholeLimit (whole : Native.Family x r) : Prop :=
  ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i => CompleteAt (whole i) ε

theorem WholeLimit.event {whole : Native.Family x r} (h : WholeLimit whole)
    (ρ : State (joint x.H R)) (hρ : HasMarginal ρ r.stock)
    (D : Set r.outcome) (hD : MeasurableSet D) (B : Op (joint r.port R))
    (ε : ℝ) (hε : 0 < ε) :
    Native.EventuallyBoth fun i =>
      ‖ρ.read ((extendOp R ((whole i).event r.history D)).pull B) -
        ρ.read ((extendOp R (r.proposed.event r.history D)).pull B)‖ < ε := by
  let C := ‖B‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let T : Op (joint r.port R) := (↑C⁻¹ : ℂ) • B
  have hT : ‖T‖ ≤ 1 := by
    rw [show ‖T‖ = C⁻¹ * ‖B‖ by
      simp only [T, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]]
    exact (inv_mul_le_iff₀ hC).mpr (by dsimp [C]; linarith)
  intro bg bs
  obtain ⟨Ng, Ns, hN⟩ := h (ε / C) (div_pos hε hC) bg bs
  refine ⟨Ng, Ns, fun a hg hs => ?_⟩
  have hh := hN a hg hs R ρ hρ 1 (fun _ => D) (fun _ => hD)
    (fun _ _ hn => False.elim (hn (Subsingleton.elim _ _))) (fun _ => T) (fun _ => hT)
  simp only [read, Fin.sum_univ_one, extendInstrument, T, map_smul, Recognition.readScale,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)] at hh
  exact (div_lt_div_iff_of_pos_right hC).mp (by simpa only [div_eq_mul_inv, mul_comm] using hh)

open ChargeCeilings

/-- For each fixed spectral ceiling use the full count rectangle.
The outer limit is on the actual posterior's first moment domain. -/
theorem WholeLimit.charged {whole : Native.Family x r} (h : WholeLimit whole)
    (ρ : State (joint x.H R)) (hρ : HasMarginal ρ r.stock)
    (D : Set r.outcome) (hD : MeasurableSet D) (A : Spectrum (joint r.port R))
    (k : Kind) (L ε : ℝ) (hε : 0 < ε) :
    Native.EventuallyBoth fun i =>
      |reachedReading (extendOp R ((whole i).event r.history D)) ρ A k L -
        reachedReading (extendOp R (r.proposed.event r.history D)) ρ A k L| < ε := by
  intro bg bs
  obtain ⟨g,s,hN⟩ := h.event ρ hρ D hD (A.bounded fun e => (k.cap L e : ℂ)) ε hε bg bs
  refine ⟨g,s,fun i hg hs => ?_⟩
  dsimp only [reachedReading]
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt (hN i hg hs)

/-- This is a cut of the supplied whole experiment. Its word comparison
supplements the unconditional whole limit on every record. -/
structure ReachedWords (whole : Counts → Run x r) (ρ : State (joint x.H R)) where
  I : Type
  [finite : Fintype I]
  Y : Type
  Z : Type
  [records : MeasurableSpace Y]
  [results : MeasurableSpace Z]
  [recordBorel : StandardBorelSpace Y]
  [resultBorel : StandardBorelSpace Z]
  n : ℕ
  dates : Set (Fin n → ℝ)
  compact : IsCompact dates
  layout : (Y × Z) ≃ᵐ r.outcome
  design : RecordMasks.FixedDesign (F := x.H) (L := r.port) (S := History)
    (Y := Y) (Z := Z) (R := R) x I n dates
  setting : design.setting = r.history
  stock : design.input = ρ
  finiteRun : ∀ a D, MeasurableSet D →
    (design.whole a).event design.setting D = (whole a).event r.history (layout.symm ⁻¹' D)
  finiteSuffix : Counts → I → Instrument x.H r.port (History × Y) Z
  continuumSuffix : I → Instrument x.H r.port (History × Y) Z
  finitePrefixRun : ∀ a j D, MeasurableSet D →
    ((joined (design.finitePrefix a j) (finiteSuffix a j)).event design.setting D).pull =
      ((whole a).event r.history (layout.symm ⁻¹' ((design.recordOrder j).symm ⁻¹' D))).pull
  continuumPrefixRun : ∀ j D, MeasurableSet D →
    ((joined (design.continuumPrefix j) (continuumSuffix j)).event design.setting D).pull =
      (r.proposed.event r.history (layout.symm ⁻¹' ((design.recordOrder j).symm ⁻¹' D))).pull

attribute [instance] ReachedWords.finite ReachedWords.records ReachedWords.results
  ReachedWords.recordBorel ReachedWords.resultBorel

theorem ReachedWords.continuumRecords {whole : Counts → Run x r} {ρ : State (joint x.H R)}
    (W : ReachedWords whole ρ) (j : W.I) (E : Set W.Y) (hE : MeasurableSet E) :
    ((W.design.continuumPrefix j).event W.design.setting E).pull 1 =
      (r.proposed.event r.history (W.layout.symm ⁻¹'
        ((W.design.recordOrder j).symm ⁻¹' (Prod.fst ⁻¹' E)))).pull 1 := by
  rw [← W.continuumPrefixRun j _ (measurable_fst hE)]
  exact (joinedFirst (W.design.continuumPrefix j) (W.continuumSuffix j)
    W.design.setting E hE).symm

/-- The finite manufacturer is fixed by the decision rule before the
terminal event or any spectral ceiling is chosen. -/
structure Realizes (whole : Native.Family x r) : Prop where
  uses : ∀ i, Nonempty (FiniteUse x r whole i)
  wholeLimit : WholeLimit whole
  reached : ∃ σ, Reduced (r.proposed.event r.history Set.univ).pull r.stock σ

def Installed (rule : Admission.Rule x) : Prop :=
  ∀ k r, rule.grant k r → Realizes (rule.family k r)

/-- At one fixed size the apparatus may vary with the prescribed mask.
The same rectangle covers the entire finite menu, including missed
settings and distinct earlier histories. -/
theorem Installed.masks {rule : Admission.Rule x} (h : Installed rule)
    {I : Type} [Fintype I] (k : I → Admission.Command) (req : I → Request x.H)
    (grants : ∀ j, rule.grant (k j) (req j)) (ε : ℝ) (hε : 0 < ε) :
    Native.EventuallyBoth fun i =>
      ∀ j, CompleteAt (rule.family (k j) (req j) i) ε := by
  intro bg bs
  choose g s ok using fun j => (h _ _ (grants j)).wholeLimit ε hε bg bs
  exact ⟨Finset.univ.sup g, Finset.univ.sup s, fun i hg hs j =>
    ok j i ((Finset.le_sup (f := g) (Finset.mem_univ j)).trans hg)
      ((Finset.le_sup (f := s) (Finset.mem_univ j)).trans hs)⟩

end QG.Canonical.OperatedLimits
