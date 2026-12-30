import QG.Scalar.Integration.Operations.PreparedFiniteUse
import QG.Scalar.Integration.Operations.InstalledMenu
import QG.Scalar.Laboratory.Paths.PathExperiment
import QG.Scalar.Laboratory.Paths.PathTrials
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.BlackHoles.Records.Memory.Processing

/-! Native reset and path trials using the field requests on the common rule. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Recognition Canonical Canonical.Admission
open Canonical.OperatedLimits (CompleteAt WholeLimit Realizes)

variable {c : Constants} {x : Realized c} {H K : Hilbert}

private theorem norm_unitAxis (v : H.E) : ‖idleAxis H () v‖ = ‖v‖ := by
  let : DecidableEq Unit := Classical.decEq Unit
  rw [idleAxis, lp.singleContinuousLinearMap_apply]
  exact lp.norm_single (E := fun _ : Unit => H.E) (by norm_num : 0 < (2 : ENNReal)) () v

private def unitIdle (ρ : State H) : Density (Idle H Unit) where
  vec n := idleAxis H () (ρ.vec n)
  trace_one := by simpa only [norm_unitAxis] using ρ.trace_one

private theorem unitIdle_block (ρ : State H) (i j : Unit) (T : Op H) :
    block (unitIdle ρ) i j T = ρ.read T := by
  cases i
  cases j
  simp only [block, Density.read, unitIdle, idleAxis, lp.singleContinuousLinearMap_apply,
    lp.single_apply, Pi.single_eq_same]

private theorem unitTest_norm (T : Op H) : ‖unitBlock () () T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  rw [unitBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    norm_unitAxis, idleAxisAdjoint]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) v ()) (norm_nonneg T))

/-- Whole-record convergence includes the ordinary total-event readings uniformly
over output contractions on the request's stored stock. -/
theorem wholeLimit_total_readings {r : Request x.H} {whole : Native.Family x r}
    (h : WholeLimit whole) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ∀ B : Op r.port, ‖B‖ ≤ 1 →
      ‖r.stock.read (((whole i).event r.history Set.univ).pull B) -
        r.stock.read ((r.proposed.event r.history Set.univ).pull B)‖ < ε := by
  intro bg bs
  obtain ⟨g, s, hs⟩ := h ε hε bg bs
  refine ⟨g, s, fun i hg ht B hB => ?_⟩
  have hm : HasMarginal (unitIdle r.stock) r.stock := fun T => by
    simp only [unitIdle_block, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hh := hs i hg ht Unit (unitIdle r.stock) hm 1 (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ)
    (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim) (fun _ => unitBlock () () B)
    (fun _ => (unitTest_norm B).trans hB)
  simp only [OperatedLimits.read, Fin.sum_univ_one, extendInstrument, extendedBlock] at hh
  simpa only [unitBlock, readBlock, unitIdle_block] using hh

private theorem eventuallyBoth_finite {ι : Type} [Fintype ι]
    {P : ι → Native.Index x → Prop} (h : ∀ j, Native.EventuallyBoth (P j)) :
    Native.EventuallyBoth fun i => ∀ j, P j i := by
  intro bg bs
  choose g s ok using fun j => h j bg bs
  exact ⟨Finset.univ.sup g, Finset.univ.sup s, fun i hg hs j =>
    ok j i ((Finset.le_sup (f := g) (Finset.mem_univ j)).trans hg)
      ((Finset.le_sup (f := s) (Finset.mem_univ j)).trans hs)⟩

private def polarizationVector {ι : Type} [Fintype ι] (j k : ι) (p : Fin 4) :
    (Register ι).E :=
  ![ket j + ket k, ket j - ket k, ket j + Complex.I • ket k, ket j - Complex.I • ket k] p

private theorem entry_bound {ι : Type} [Fintype ι] (T : Op (Register ι)) (j k : ι)
    {ε : ℝ} (h : ∀ p, ‖⟪polarizationVector j k p, T (polarizationVector j k p)⟫_ℂ‖ ≤ ε) :
    ‖⟪ket j, T (ket k)⟫_ℂ‖ ≤ ε := by
  let a := ket j + ket k
  let b := ket j - ket k
  let d := ket j + Complex.I • ket k
  let e := ket j - Complex.I • ket k
  have ha : ‖⟪T a, a⟫_ℂ‖ ≤ ε := by rw [norm_inner_symm]; exact h 0
  have hb : ‖⟪T b, b⟫_ℂ‖ ≤ ε := by rw [norm_inner_symm]; exact h 1
  have hd : ‖Complex.I * ⟪T d, d⟫_ℂ‖ ≤ ε := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_inner_symm]
    exact h 2
  have he : ‖Complex.I * ⟪T e, e⟫_ℂ‖ ≤ ε := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_inner_symm]
    exact h 3
  have hpolar := inner_map_polarization T.toLinearMap (ket j) (ket k)
  change ⟪T (ket k), ket j⟫_ℂ = _ at hpolar
  rw [norm_inner_symm, hpolar, norm_div]
  change ‖⟪T a, a⟫_ℂ - ⟪T b, b⟫_ℂ + Complex.I * ⟪T d, d⟫_ℂ -
    Complex.I * ⟪T e, e⟫_ℂ‖ / ‖(4 : ℂ)‖ ≤ ε
  have hsum := (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ha hb)) hd)) he)
  have hfour : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hfour, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

private theorem diagonal_eventually {ι : Type} [Fintype ι] {A : Native.Index x → Channel (Register ι) K}
    {V : Channel (Register ι) K}
    (h : ∀ ρ : State (Register ι), ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i =>
      ∀ B : Op K, ‖B‖ ≤ 1 → ‖ρ.read ((A i).pull B) - ρ.read (V.pull B)‖ < ε)
    (v : (Register ι).E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ∀ B : Op K, ‖B‖ ≤ 1 →
      ‖⟪v, ((A i).pull B - V.pull B) v⟫_ℂ‖ ≤ ε := by
  by_cases hv : v = 0
  · intro bg bs
    exact ⟨0, 0, fun _ _ _ B _ => by simp [hv, hε.le]⟩
  let ρ : State (Register ι) := Density.pure (NormedSpace.normalize v) (norm_normalize hv)
  have hv' : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  intro bg bs
  obtain ⟨g, s, hs⟩ := h ρ (ε / ‖v‖ ^ 2) (div_pos hε hv') bg bs
  refine ⟨g, s, fun i hg ht B hB => ?_⟩
  rw [sub_apply, inner_sub_right, normalizedEntry v hv, normalizedEntry v hv, ← mul_sub,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
  rw [mul_comm]
  exact ((lt_div_iff₀ hv').mp (hs i hg ht B hB)).le

/-- At a finite logical input, the reached readings for every input density
control the complete error of the one fixed supplied circuit. -/
theorem finiteCircuitLimit_of_readings {ι : Type} [Fintype ι] [Nonempty ι]
    {A : Native.Index x → Channel (Register ι) K} {V : Channel (Register ι) K}
    (h : ∀ ρ : State (Register ι), ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i =>
      ∀ B : Op K, ‖B‖ ≤ 1 → ‖ρ.read ((A i).pull B) - ρ.read (V.pull B)‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => completeError (A i) V Set.univ ≤ ε := by
  let d := (Fintype.card ι : ℝ) ^ 2
  have hd : 0 < d := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hc := eventuallyBoth_finite (ι := ι × ι × Fin 4) fun j =>
    diagonal_eventually h (polarizationVector j.1 j.2.1 j.2.2) (div_pos hε hd)
  intro bg bs
  obtain ⟨g, s, hs⟩ := hc bg bs
  refine ⟨g, s, fun i hg ht => ?_⟩
  have he := QG.Scalar.Records.completeError_le_entries (A ⟨bg, bs, i⟩) V
    (fun j k B hB => entry_bound _ j k fun p => hs i hg ht ⟨j, k, p⟩ B hB)
  exact he.trans_eq (by change d * (ε / d) = ε; field_simp)

/-- A supplied logical input has its exact field request at the reached stock.
The two reading equations link the installed native family and the common
supplied circuit at that input. -/
structure PathFieldRow (rule : Rule x) (k : Command) (stock : State x.H)
    (V : Channel Paths.Input K) (hc : rule.circuit k 0 0 Paths.Input K = some V)
    (ρ : State Paths.Input) (peak work : ℝ) where
  field : Channel x.H K
  clock : Spectrum K
  grant : rule.grant (.supplied k Paths.Input ρ.read) (fieldRequest stock field clock [] peak work)
  continuum : ∀ B, stock.read (field.pull B) = ρ.read (V.pull B)
  native : ∀ i B, stock.read (((rule.family (.supplied k Paths.Input ρ.read)
    (fieldRequest stock field clock [] peak work) i).event 0 Set.univ).pull B) =
      ρ.read ((rule.circuitTable k 0 0 Paths.Input K V hc i).pull B)

namespace PathFieldRow

variable {rule : Rule x} {k : Command} {stock : State x.H} {V : Channel Paths.Input K}
  {hc : rule.circuit k 0 0 Paths.Input K = some V}
  {ρ : State Paths.Input} {peak work : ℝ} (A : PathFieldRow rule k stock V hc ρ peak work)

def request : Request x.H := fieldRequest stock A.field A.clock [] peak work

theorem readings (h : WholeLimit (rule.family (.supplied k Paths.Input ρ.read) A.request))
    {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ∀ B : Op K, ‖B‖ ≤ 1 →
      ‖ρ.read ((rule.circuitTable k 0 0 Paths.Input K V hc i).pull B) - ρ.read (V.pull B)‖ < ε := by
  intro bg bs
  obtain ⟨g, s, hg⟩ := wholeLimit_total_readings h hε bg bs
  refine ⟨g, s, fun i hig his B hB => ?_⟩
  rw [← A.native ⟨bg, bs, i⟩ B, ← A.continuum B]
  have hread := hg i hig his B hB
  change ‖stock.read (((rule.family (.supplied k Paths.Input ρ.read)
    A.request ⟨bg, bs, i⟩).event 0 Set.univ).pull B) -
    stock.read ((A.request.proposed.event 0 Set.univ).pull B)‖ < ε at hread
  have he : (A.request.proposed.event 0 Set.univ).pull B = A.field.pull B :=
    channelPull (fun _ : Record => A.field) (fun _ _ => measurable_const) 0 B
  rw [he] at hread
  exact hread

include A in
theorem external_of_circuitLimit (limits : ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i =>
    completeError (rule.circuitTable k 0 0 Paths.Input K V hc i) V Set.univ ≤ ε) :
    rule.external k stock ρ V.pull peak work := by
  refine ⟨V, hc, fun _ => rfl, A.field, A.clock, A.grant, A.continuum, A.native,
    fun ε hε bg bs => ?_⟩
  obtain ⟨g, s, hs⟩ := limits ε hε bg bs
  refine ⟨g, s, fun i hg ht => ⟨_, V, fun _ => ⟨rfl, rfl⟩, ?_⟩⟩
  apply Real.sSup_le _ hε.le
  rintro _ ⟨R, hR, ω, σ, _, hσ, a, b, ha, hb, rfl⟩
  let : Countable R := hR
  exact (QG.Scalar.Records.le_completeError (Set.mem_univ σ) hσ ha hb).trans (hs i hg ht)

end PathFieldRow

/-- A common menu whose winning rows have the supplied prepared factorization
and strong entrance convergence realizes the rule's existing table. -/
theorem installed_of_preparedMenu {M : ObservableMenu x} {rule : Rule x}
    (hanswer : rule.answer = M.answer)
    (prepared : ∀ n k (r : Request x.H), M.row n k r.background r.stock r.history = some r →
      (∀ j < n, M.row j k r.background r.stock r.history = none) →
      ∃ (K : Hilbert) (I : Instrument K r.port Record r.outcome)
        (entrance : Native.Index x → Iso x.H K) (limit : Iso x.H K),
        (∀ i, PreparedAt (rule.family k r i) I (entrance i)) ∧
        PreparedAt r.proposed I limit ∧
        (∀ (v : x.H.E) (ε : ℝ), 0 < ε → Native.EventuallyBoth fun i =>
          dist (entrance i v) (limit v) < ε)) :
    OperatedLimits.Installed rule := by
  apply ObservableMenu.installed_of_rows hanswer
  intro n k r hr hp
  obtain ⟨K, I, J, J₀, hJ, h₀, hlimit⟩ := prepared n k r hr hp
  exact realizesPrepared hJ h₀ hlimit

section Paths

variable {l : Paths.Layout} {r L : ℝ} {w : Field x} {R : Paths.Reset l r c}
  {s : Canonical.Paths.Stored w R L} {rule : Rule x} {B : ℝ}

/-- The reset's admitted endpoint request keeps its actual vacuum input,
peak and work. Its whole output is the blank of the supplied stored system. -/
theorem pathReset_reachedAccess (A : PathAccess.ResetAt rule s B)
    (installed : OperatedLimits.Installed rule) :
    ∃ (V : Channel x.H s.H) (clock : Spectrum s.H),
      let req := fieldRequest (ground x) V clock []
        (PathAccess.resetPeak s A.start A.rotations).toReal
        (stateMean A.stock x.D.energy - stateMean (ground x) x.D.energy)
      ReachedAccess rule (PathAccess.resetCommand R L) req 0 (ground x) 0 ∧
        Reduced V.pull (ground x) s.blank := by
  obtain ⟨V, hV, clock, hg⟩ := A.grant
  exact ⟨V, clock, ReachedAccess.ofAnswer hg installed, fun T =>
    (A.grantedBlank T).trans (congrArg (ground x).read (hV T).symm)⟩

/-- The comparison and the logical-input field rows use one fixed
channel on the stock from the selected physical reset. -/
structure PathTrialData (rule : Rule x) (s : Canonical.Paths.Stored w R L) (stock : State x.H)
    (h : Paths.Path → Test) (b τ B δ : ℝ) where
  output : Hilbert
  ports : Split Paths.Out s.H output
  channel : Channel Paths.Input output
  circuit : rule.circuit (PathAccess.pathCommand R L h (τ/L+b)) 0 0 Paths.Input output =
    some channel
  ideal : Pull Paths.Input output
  physical : QG.Scalar.Laboratory.PathTrials.FlightLaw ports channel.pull h (τ/L+b)
  comparison : QG.Scalar.Laboratory.PathTrials.TargetLaw ports ideal τ
  complete : ErrorLE channel.pull ideal δ
  reading : Canonical.Paths.readingCost s h (τ/L+b) B
  row : ∀ (ρ : State Paths.Input) σ field, Reduced channel.pull ρ σ →
    Reduced (ports.right.pull ∘ s.J.left.pull) σ field →
    PathFieldRow rule (PathAccess.pathCommand R L h (τ/L+b)) stock channel circuit ρ
      (PathAccess.pathPeak s h (τ/L+b) stock field ρ).toReal
      (stateMean field x.D.energy - stateMean stock x.D.energy)

namespace PathTrialData

variable {stock : State x.H} {h : Paths.Path → Test} {b τ δ : ℝ}
  (A : PathTrialData rule s stock h b τ B δ)

/-- The installed whole limits for the logical-input rows give one complete
circuit limit, including retained idle systems, on the very same circuit. -/
theorem grants_of_installed (installed : OperatedLimits.Installed rule) (hB : 0 ≤ B * L) :
    QG.Scalar.Laboratory.PathTrials.Grants rule stock A.ports A.channel.pull h (τ/L+b) := by
  have hlimit (ε : ℝ) (hε : 0 < ε) : Native.EventuallyBoth fun i =>
      completeError
        (rule.circuitTable (PathAccess.pathCommand R L h (τ/L+b)) 0 0 Paths.Input A.output
          A.channel A.circuit i)
        A.channel Set.univ ≤ ε := by
    apply finiteCircuitLimit_of_readings _ hε
    intro ρ _ he
    obtain ⟨σ, field, hσ, hf, _⟩ := QG.Scalar.Laboratory.PathTrials.reached_field
      ⟨A.channel, fun _ => rfl⟩ A.physical A.reading hB ρ
    let row := A.row ρ σ field hσ hf
    exact row.readings (installed _ _ row.grant).wholeLimit he
  intro ρ σ field hσ hf
  exact (A.row ρ σ field hσ hf).external_of_circuitLimit hlimit

end PathTrialData

/-- One stored family and reset selection precede the error sequences and
signed waits. Each trial uses the actual stock from that very reset. -/
structure PathResetTrials (rule : Rule x) (w : Field x) (R : Paths.Reset l r c) where
  stored : ∀ L > (8 : ℝ), Canonical.Paths.Stored w R L
  threshold : ℝ
  threshold_large : 8 < threshold
  resetBudget : ℝ
  resetBudget_pos : 0 < resetBudget
  reset : ∀ L p, threshold ≤ L → PathAccess.ResetAt rule (stored L p) resetBudget
  trials : ∀ L h b, Paths.ErrorClass L h b → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p,
      let s := stored (L n) p
      ∃ large : threshold ≤ L n, Gate.PrefixCost s (h n) B ∧
        ∀ τ : ℝ, |τ| ≤ T →
          Nonempty (PathTrialData rule s (reset (L n) p large).stock (h n) (b n) τ B ε)

theorem PathResetTrials.limit (A : PathResetTrials rule w R)
    (installed : OperatedLimits.Installed rule) (hphase : Paths.delta x l r ≠ 0) :
    PathAccess.Limit rule w R := by
  apply QG.Scalar.Laboratory.PathTrials.limit_of_comparisons_and_grants A.stored
    A.threshold_large A.resetBudget_pos A.reset hphase
  intro sizes h b he T hT
  obtain ⟨B, hB, htrials⟩ := A.trials sizes h b he T hT
  refine ⟨B, hB, fun δ hδ => ?_⟩
  filter_upwards [htrials δ hδ] with n hn
  intro p
  obtain ⟨large, hprefix, htrial⟩ := hn p
  refine ⟨large, hprefix, fun τ hτ => ?_⟩
  obtain ⟨trial⟩ := htrial τ hτ
  exact ⟨trial.output, trial.ports, trial.channel.pull, trial.ideal, trial.physical,
    trial.comparison, trial.complete, trial.reading,
    trial.grants_of_installed installed (mul_nonneg hB.le (by linarith))⟩

end Paths

/-- Apply the signed experiment at the measured Newton value to the installed native trial
limits for every reset at each sufficiently small load. -/
theorem pathExperiment_of_installedResets {w : Field x} {rule : Rule x}
    (installed : OperatedLimits.Installed rule) (measured : MeasuredG w (QG.Scalar.Laboratory.measuredNewton c))
    (signed : signedTensor w)
    (trials : ∀ l : Paths.Layout, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ R : Paths.Reset l r c, Nonempty (PathResetTrials rule w R)) :
    PathAccess.Experiment rule w (QG.Scalar.Laboratory.measuredNewton c) := by
  apply QG.Scalar.Laboratory.pathExperiment_of_calibration_and_limits measured signed
  intro l
  filter_upwards [trials l, QG.Scalar.Laboratory.path_delta_eventually_neg x l c.gravity
    (QG.Scalar.Laboratory.path_cross_pos l) (QG.Scalar.Laboratory.path_delta_quartic_expansion x l)] with r hr hneg
  exact fun R => (hr R).some.limit installed hneg.ne

end QG.Scalar.Integration
