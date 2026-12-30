import QG.Scalar.Dynamics.Einstein.MarkedWords.EnteringKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.PlannedPairs
import QG.Scalar.Dynamics.Einstein.MarkedWords.TailPairs

/-! The ordered pair estimate on the actual experiment. Both cuts
of every word use the same placement. The first insertion reduces
the order and passes its full length price to the second. -/

noncomputable section

open MeasureTheory Set
open QG.Witness QG.Approximation
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {R : ShiftRows c}
  {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m : ℕ → ℕ}
  {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}
  {U W : ℝ → Unitary completedHilbert completedHilbert}

open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

/-- The two ordinary letters of the experiment, plus the shorter
probe chords used for the support of the first insertion. -/
structure ResponseLetters (R : ShiftRows c) (w : Field (finalCut F p o)) : Prop where
  wait : ∀ T, let Γ := priceFrame (registeredFactors F p o)
    R.PriceWord (fun L => (Γ.trans ((finalCut F p o).wait (L*T))).trans Γ.symm)
  probe : ∀ z : Label, let Γ := priceFrame (registeredFactors F p o)
    ∃ U, R.PriceWord U ∧ ∀ L ≥ (1:ℝ), U L =
      (Γ.trans (w.W (responseProbe L (amplitude c.hbar z)))).trans Γ.symm
  secant : ∀ z : Label, let Γ := priceFrame (registeredFactors F p o)
    R.PricedFamily (fun a => (Γ.trans (w.W (probeLeg c z a))).trans Γ.symm)

variable {ι : Type} {s : WordScale ι} {η : ℝ} {w : Field (finalCut F p o)}

private theorem in_frame (s : WordScale ι) (Γ : Unitary completedHilbert completedHilbert)
    (A : (ι → completedHilbert.E) → Prop)
    (u : ι → completedHilbert.E)
    (Y : ℝ → Unitary completedHilbert completedHilbert)
    (U : ℝ → Unitary completedHilbert completedHilbert)
    (hU : A (fun i => U (s.L i) (Γ.symm (u i))))
    (e : ∀ L ≥ (1:ℝ), U L = (Γ.trans (Y L)).trans Γ.symm) :
    A (fun i => Γ.symm (Y (s.L i) (u i))) := by
  have hi (i : ι) : U (s.L i) (Γ.symm (u i)) = Γ.symm (Y (s.L i) (u i)) := by
    rw [e _ (s.hL i)]
    exact congrArg (fun b => Γ.symm (Y (s.L i) b)) (Γ.apply_symm_apply _)
  exact (congrArg A (funext hi)).mp hU

private theorem ResponseLetters.follow (letters : R.ResponseLetters w) (s : WordScale ι)
    (A : (ι → completedHilbert.E) → Prop)
    (hA : ∀ v, A v → ∀ U, R.PriceWord U → A (fun i => U (s.L i) (v i))) :
    let Γ := priceFrame (registeredFactors F p o)
    let X (v : ι → (finalCut F p o).H.E) := A (fun i => Γ.symm (v i))
    ∀ u, X u →
      (∀ T, X (fun i => (finalCut F p o).wait (s.L i*T) (u i))) ∧
        ∀ z : Label, X (fun i => w.W (responseProbe (s.L i) (amplitude c.hbar z)) (u i)) := by
  intro Γ X u hu
  have run := hA (fun i => Γ.symm (u i)) hu
  refine ⟨fun T => in_frame s Γ A u (fun L => (finalCut F p o).wait (L*T))
    (fun L => (Γ.trans ((finalCut F p o).wait (L*T))).trans Γ.symm)
    (run _ (letters.wait T)) (fun _ _ => rfl),fun z => ?_⟩
  obtain ⟨U,hU,he⟩ := letters.probe z
  exact in_frame s Γ A u (fun L => w.W (responseProbe L (amplitude c.hbar z))) U (run U hU) he

theorem ResponseLetters.pairs (letters : R.ResponseLetters w) (hr : R.Enclosed)
    (hV : R.KickPlacement F) (hη : 0 < η) (marks : TestsAtMarks)
    (v : ι → (finalCut F p o).H.E)
    (hv : R.Entering s (46/15) η (fun i => (priceFrame (registeredFactors F p o)).symm (v i))) :
    ∃ C ≥ (1:ℝ), ∀ i, ResponsePairPrice w (v i) (C*s.L i^(46/15:ℝ)*s.P i)
      (marks.flatMap (responseActualMarkLetters w (s.L i))) := by
  let Γ := priceFrame (registeredFactors F p o)
  let A (u : ι → (finalCut F p o).H.E) := R.Entering s (46/15) η (fun i => Γ.symm (u i))
  let D (u : ι → (finalCut F p o).H.E) :=
    R.Ready s.afterKick (23/15) (1/30) (fun i => Γ.symm (u i))
  have h := response_planned_pairs w (lateShear c) completedSectors whiteBasis rfl rfl marks
    s.L s.afterKick.P s.hL s.afterKick.hP A D
  have preserve (P) (hP : P ∈ [A,D]) : ∀ u, P u →
      (∀ T, P (fun i => (finalCut F p o).wait (s.L i*T) (u i))) ∧
        ∀ z : Label, P (fun i => w.W (responseProbe (s.L i) (amplitude c.hbar z)) (u i)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hP
    rcases hP with rfl | rfl
    · exact letters.follow s (R.Entering s (46/15) η)
        (fun _ hu _ hU => hu.follow hr (by norm_num) hη hU)
    · exact letters.follow s (R.Ready s.afterKick (23/15) (1/30))
        (fun _ hu _ hU => hu.follow hr (by norm_num) (by norm_num) hU)
  have gen (u) (hu : A u) (z : Label) (t : ℝ → ℝ) (ht : ∀ L ≥ (1:ℝ), |t L| = L) :
      ∃ d, D d ∧ ∀ i, Graph (w.Φ (t (s.L i) • dilate (s.L i) (amplitude c.hbar z))).operator
        (u i) (d i) := by
    obtain ⟨d,hd,graph⟩ := Entering.kick hu hη hr hV w z (letters.secant z) t ht
    refine ⟨d,hd,fun i => ?_⟩
    have hi := graph i
    erw [Γ.apply_symm_apply (u i)] at hi
    exact hi
  have mix (u) (hu : D u) : ∃ C ≥ (1:ℝ), ∀ i,
      ResponseCutMixedBound (finalCut F p o) completedSectors (u i) (C*s.afterKick.P i) := by
    obtain ⟨C,hC,price⟩ := Ready.physical_mixed hu hr F p o hV.fixes hV.mixed
    refine ⟨C,hC,fun i => ?_⟩
    have hi := price i
    erw [Γ.apply_symm_apply (u i)] at hi
    exact hi
  obtain ⟨C,hC,price⟩ := h preserve gen mix v hv
  refine ⟨C,hC,fun i => ?_⟩
  have he : C*s.L i^(46/15:ℝ)*s.P i = C*s.L i^(23/15:ℝ)*s.afterKick.P i := by
    dsimp only [WordScale.afterKick]
    rw [show (46/15:ℝ) = 23/15+23/15 by norm_num, Real.rpow_add (zero_lt_one.trans_le (s.hL i))]
    ring
  rw [he]
  exact price i

end QG.Scalar.Dynamics.Radiation.ShiftRows
