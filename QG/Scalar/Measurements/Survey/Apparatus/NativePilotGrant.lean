import QG.Scalar.Measurements.Survey.Apparatus.NativePilotWholeLimit
import QG.Scalar.Integration.Operations.Paid
import QG.Witness.Frames

/-! Conditional stocks and exact switched work on the installed pilot histories. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotGrant
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical QG.Canonical.Stations QG.Cutoffs
open QG.ScalarModel.Stations (Record prefixRecord)

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {ρ stock : State x.H}

/-- Condition exactly on the chronological prefix, with no lower bound
on its positive mass. -/
theorem reached_stock (hp : 0 < PilotAdmission.prefixWeight T ρ i r) :
    ∃ stock : State x.H, PilotAdmission.Reached T ρ i r stock := by
  let A := T.prior r i
  let p := PilotAdmission.prefixWeight T ρ i r
  let a := (Real.sqrt p)⁻¹
  have hs : HasSum (fun n => ‖A (ρ.vec n)‖ ^ 2) p := by
    simpa only [p, PilotAdmission.prefixWeight, one_apply_eq_self, inner_self_eq_norm_sq,
      ← RCLike.re_to_complex, show sandwich A (1 : Op x.H) = oneKraus A 1 from rfl] using
      Complex.hasSum_re (sandwichSum ρ A (1 : Op x.H))
  have ha : a ^ 2 * p = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have ha_nonneg : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let stock : State x.H := {
    vec n := (a : ℂ) • A (ρ.vec n)
    trace_one := by
      have hh := hs.mul_left (a ^ 2)
      rw [ha] at hh
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_nonneg,
        mul_pow] using hh }
  refine ⟨stock, hp, fun B => ?_⟩
  change ρ.read (sandwich A B) = p • stock.read B
  rw [← (sandwichSum ρ A B).tsum_eq, Complex.real_smul]
  simp only [stock, Density.read, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    tsum_mul_left, ← mul_assoc]
  have hpaa : (p : ℂ) * (a : ℂ) * (a : ℂ) = 1 := by
    exact_mod_cast (show p * a * a = 1 by rw [mul_assoc, ← pow_two, mul_comm, ha])
  rw [hpaa, one_mul]

private def sectorUnitary (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    (j : Fin (T.arms i r).P) (t : ℝ) : Unitary x.H x.H :=
  if T.authorized i r then (T.arms i r).U j t else x.wait (t - L * (T.arms i r).start)

def sectorStock (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    (stock : State x.H) (j : Fin (T.arms i r).P) (t : ℝ) : State x.H :=
  inFrame (sectorUnitary T i r j t) stock

theorem sector_reduced (stock : State x.H) (j : Fin (T.arms i r).P) (t : ℝ) :
    Reduced (PilotAdmission.sectorPrefix T i r j t) stock (sectorStock T i r stock j t) :=
  pushed (sectorUnitary T i r j t) stock

private theorem sector_read_bound (stock : State x.H) (j : Fin (T.arms i r).P)
    (t : ℝ) (B : Op x.H) : |(stock.read (PilotAdmission.sectorPrefix T i r j t B)).re| ≤ ‖B‖ := by
  rw [← sector_reduced (T := T) (i := i) (r := r) stock j t B]
  exact (Complex.abs_re_le_norm _).trans (readBound _ _)

/-- The unnormalized incoming bill is the conditional bill multiplied
by the probability of reaching the prefix, for either power convention. -/
theorem reached_bill (h : PilotAdmission.Reached T ρ i r stock)
    (j : Fin (T.arms i r).P) (t : ℝ) :
    let a := T.arms i r
    billedWork (pilotDrive T i r j) (pilotPowerPrefix T i r j) ρ (L*a.start) (L*a.stop) t =
      ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r) *
        billedWork (pilotDrive T i r j) (PilotAdmission.sectorPrefix T i r j) stock
          (L*a.start) (L*a.stop) t := by
  let p := PilotAdmission.prefixWeight T ρ i r
  have hread (s : ℝ) (B : Op x.H) :
      (ρ.read (pilotPowerPrefix T i r j s B)).re =
        p * (stock.read (PilotAdmission.sectorPrefix T i r j s B)).re := by
    change (ρ.read (oneKraus (T.prior r i) (PilotAdmission.sectorPrefix T i r j s B))).re = _
    rw [h.2, Complex.real_smul]
    simp only [p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp : 0 ≤ p := h.1.le
  have hpower (s : ℝ) : inputPower (pilotDrive T i r j) (pilotPowerPrefix T i r j) ρ s =
      p * inputPower (pilotDrive T i r j) (PilotAdmission.sectorPrefix T i r j) stock s := by
    simp only [inputPower, hread, mul_max_of_nonneg _ _ hp, mul_zero]
  have hoperator (s : ℝ) :
      operatorInputPower (pilotDrive T i r j) (pilotPowerPrefix T i r j) ρ s =
        p * operatorInputPower (pilotDrive T i r j) (PilotAdmission.sectorPrefix T i r j) stock s :=
    hread _ _
  have hp' : 0 ≤ ENNReal.ofReal p := zero_le
  simp only [billedWork, inputWork, operatorInputWork, hpower, hoperator, ENNReal.ofReal_mul hp,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_max_of_nonneg _ _ hp').symm

/-- Every point of a charged trace has finite total variation. At a
veto both the switch bill and the variation are zero at every stop. -/
private theorem variation_finite (V : ℝ → Op x.H) {start stop : ℝ}
    (tr : SwitchTrace V start stop) : switchVariation V start stop stop ≠ ⊤ := by
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le tr.ordered).mp tr.finite
  unfold switchVariation
  rw [min_self, ← ofReal_integral_eq_lintegral_ofReal hint.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_ne_top

theorem veto_bill_zero (h : ¬ T.authorized i r) (stock : State x.H) (t : ℝ) :
    PilotAdmission.stageWork T i r stock t = 0 ∧ PilotAdmission.stageVariation T i r t = 0 := by
  simp [PilotAdmission.stageWork, PilotAdmission.stageVariation, pilotDrive, h, switchVariation,
    billedWork, inputWork, operatorInputWork, inputPower, operatorInputPower, deriv_zero,
    PilotAdmission.sectorPrefix, pullOp, Density.read]

/-- The quantitative input for a single physical request. The incoming
first moment and all reached sector moments use the actual energy. -/
structure SectorMoments (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    (stock : State x.H) (peak : ℝ) : Prop where
  incoming : stock.mean x.D.energy ≠ ⊤
  evolved : ∀ t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop),
    (∀ j, (sectorStock T i r stock j t).mean x.D.energy ≠ ⊤) ∧
    (∑ j, (T.arms i r).weights j ^ 2 *
      (stateMean (sectorStock T i r stock j t) x.D.energy +
        ((sectorStock T i r stock j t).read (pilotDrive T i r j t)).re)) ≤ peak

/-- Uniform first-moment and bounded-switch estimates give an explicit
peak on the full interval. The sum uses the actual phase weights. -/
theorem sector_moments_of_uniform_bounds (stock : State x.H) {energy control : ℝ}
    (incoming : stock.mean x.D.energy ≠ ⊤)
    (bounds : ∀ t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop),
      ∀ j, MeanBound (sectorStock T i r stock j t) x.D.energy energy ∧
        ‖pilotDrive T i r j t‖ ≤ control) :
    SectorMoments T i r stock (energy + control) := by
  refine ⟨incoming, fun t ht => ?_⟩
  have hf (j) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bounds t ht j).1.1
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑ j, (T.arms i r).weights j ^ 2 * (energy + control) := by
      apply Finset.sum_le_sum
      intro j _
      have hE : stateMean (sectorStock T i r stock j t) x.D.energy ≤ energy :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (bounds t ht j).1.1).trans_eq
          (ENNReal.toReal_ofReal (bounds t ht j).1.2)
      have hV : ((sectorStock T i r stock j t).read (pilotDrive T i r j t)).re ≤ control :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
          ((readBound _ _).trans (bounds t ht j).2))
      exact mul_le_mul_of_nonneg_left (add_le_add hE hV) (sq_nonneg _)
    _ = energy + control := by rw [← Finset.sum_mul, (T.arms i r).normalized.1, one_mul]

/-- After a veto the free wait preserves the full physical energy law.
Thus finite incoming energy also supplies the request peak at every date. -/
theorem veto_sector_moments (h : ¬ T.authorized i r) (stock : State x.H)
    (incoming : stock.mean x.D.energy ≠ ⊤) :
    SectorMoments T i r stock (stateMean stock x.D.energy) := by
  have hLaw (j : Fin (T.arms i r).P) (t : ℝ) :
      stateLaw (sectorStock T i r stock j t) x.D.energy = stateLaw stock x.D.energy := by
    unfold stateLaw
    congr 1
    funext n
    let dt := t - L * (T.arms i r).start
    change x.D.energy.law (sectorUnitary T i r j t (stock.vec n)) = _
    rw [sectorUnitary, ite_eq_right h]
    have hw : x.wait dt (stock.vec n) =
        QG.Oscillator.waitUnitary c.hbar x.D.energy dt (stock.vec n) := by
      rw [QG.Oscillator.waitUnitary_apply]
      exact x.D.wait dt _
    rw [show t - L * (T.arms i r).start = dt from rfl, hw, QG.Scalar.Integration.spectral_wait_law]
  have hmean (j : Fin (T.arms i r).P) (t : ℝ) :
      (sectorStock T i r stock j t).mean x.D.energy = stock.mean x.D.energy := by
    rw [trueMean, trueMean, hLaw]
  refine ⟨incoming, fun t _ => ⟨fun j => (hmean j t).trans_ne incoming, ?_⟩⟩
  simp only [pilotDrive, ite_eq_right h, Pi.zero_apply, Density.read, zero_apply, inner_zero_right,
    tsum_zero, Complex.zero_re, add_zero, stateMean, hmean]
  rw [← Finset.sum_mul, (T.arms i r).normalized.1, one_mul]

/-- Recover the canonical prefix quote from the actual trace and two
first-moment estimates on the physical incoming and evolved stocks. -/
theorem quote_of_sector_moments (levels : PilotAdmission.PhaseLevels T i r)
    (h : PilotAdmission.Reached T ρ i r stock) {base peak : ℝ}
    (price : PilotPrice T ρ base) (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (moments : SectorMoments T i r stock peak) :
    PilotAdmission.Quote T i r levels ρ stock peak := by
  refine ⟨h, moments.incoming, ?_, ?_, ?_, reached_bill h⟩
  · intro t ht
    exact ⟨fun j => sectorStock T i r stock j t,
      fun j => ⟨sector_reduced stock j t, (moments.evolved t ht).1 j⟩,
      by simpa only [levels.degenerate, add_zero] using (moments.evolved t ht).2⟩
  · apply ENNReal.sum_ne_top.mpr
    intro j _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (variation_finite _ (price.1 i r hr j).switch)
  · intro t
    exact Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl
      (billedWork_le_variation _ _ stock (sector_read_bound stock j) _ _ _)

/-- Each partial stop is charged on its own prefix. The sum is bounded
by the bill which lets every attempted switch run to its scheduled end. -/
theorem pilot_bill_le_full (stop : Fin 6 → Record → ℝ) :
    pilotPowerBill T ρ stop ≤ pilotPowerBill T ρ (fun i r => L * (T.arms i r).stop) := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul' le_rfl
  apply max_le_max
  · exact lintegral_mono_set (Set.Icc_subset_Icc_right (by rw [min_self]; exact min_le_left _ _))
  · exact lintegral_mono_set (Set.Icc_subset_Icc_right (by rw [min_self]; exact min_le_left _ _))

open QG.Canonical.Admission (Command Rule)

/-- The one native table row attached to the same selected request and
history. Its event law ranges over the entire outcome space. -/
structure RegisteredInput (rule : Rule x) (command : Fin 6 → Command)
    (I : Fin 6 → PilotAdmission.StageInstrument x) (J : NativePilot.Instruments x)
    (T : PilotPlan w P N L C) (β : P.box) (ρ : State x.H) (base : ℝ) : Prop where
  price : PilotPrice T ρ base
  rows : ∀ i r, r ∈ T.records.image (fun s => prefixRecord s i) →
    0 < PilotAdmission.prefixWeight T ρ i r → ∃ stock peak,
      PilotAdmission.Reached T ρ i r stock ∧ SectorMoments T i r stock peak ∧
      let req := PilotAdmission.request T i r β stock (I i) peak
      QG.Scalar.Integration.ReachedAccess rule (command i) req req.background stock req.history ∧
        ∀ κ D, MeasurableSet D → ∀ B,
          (((rule.family (command i) req) κ).event req.history D).pull B =
            ((J κ i).event req.history D).pull B

/-- A fixed capped energy or charge test can retain an arbitrary idle
on the registered history. Event equality identifies the tested native
stage without changing the promised stock or the comparison instrument. -/
theorem registered_charge_at_history (rule : Rule x) (command : Fin 6 → Command)
    (β : P.box) (stock : State x.H) (peak : ℝ)
    (I : Fin 6 → PilotAdmission.StageInstrument x) (J : NativePilot.Instruments x)
    (reach : let req := PilotAdmission.request T i r β stock (I i) peak
      QG.Scalar.Integration.ReachedAccess rule (command i) req req.background stock req.history)
    {D : Set ℕ} (hD : MeasurableSet D)
    (registered : ∀ κ B,
      ((rule.family (command i) (PilotAdmission.request T i r β stock (I i) peak) κ).event
        (PilotAdmission.history i r) D).pull B =
      ((J κ i).event (PilotAdmission.history i r) D).pull B)
    {IdleIndex : Type} [Countable IdleIndex] (ω : State (joint x.H IdleIndex))
    (hω : HasMarginal ω stock) (A : Spectrum (joint x.H IdleIndex))
    (kind : ChargeCeilings.Kind) (ceiling : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun κ =>
      |ChargeCeilings.reachedReading (extendOp IdleIndex ((J κ i).event (PilotAdmission.history i r) D))
          ω A kind ceiling -
        ChargeCeilings.reachedReading (extendOp IdleIndex ((I i).event (PilotAdmission.history i r) D))
          ω A kind ceiling| < ε := by
  have same_operation {M N : Operation x.H x.H} (h : ∀ B, M.pull B = N.pull B) : M = N := by
    cases M with
    | mk pull cp normal =>
      cases N with
      | mk pull' cp' normal' =>
        have he : pull = pull' := ContinuousLinearMap.ext h
        subst pull'
        rfl
  intro bg bs
  obtain ⟨g, s, hs⟩ := reach.registered.wholeLimit.charged ω hω D hD A kind ceiling ε hε bg bs
  refine ⟨g, s, fun κ hg hκ => ?_⟩
  have he := same_operation (registered ⟨bg, bs, κ⟩)
  dsimp only
  rw [← he]
  exact hs κ hg hκ

/-- The shared rule grants every positive history, including a stage
that waits after a veto. No choice of mask enters the granted request. -/
theorem onInput_of_registered_rows (rule : Rule x) (command : Fin 6 → Command)
    {I : Fin 6 → PilotAdmission.StageInstrument x} {J : NativePilot.Instruments x}
    (levels : ∀ i r, PilotAdmission.PhaseLevels T i r) {β : P.box} {base : ℝ}
    (h : RegisteredInput rule command I J T β ρ base) :
    NativePilot.OnInput T (fun i => rule.operate (command i)) I J levels β ρ base := by
  refine ⟨h.price, fun i r hr hp => ?_⟩
  obtain ⟨stock, peak, hstock, hmoments, hInstalled, hEvent⟩ := h.rows i r hr hp
  exact ⟨stock, peak, quote_of_sector_moments (levels i r) hstock h.price hr hmoments,
    hInstalled.grant, hEvent⟩

open QG.ScalarModel.Shares

/-- Attach the same registered pilot stage families to both the live
writer marginal and the separately specified blank of the installation. -/
theorem pilotAdmits_of_registered_rows {S : History → Tangent} {k : Scale N}
    {C₅ : Encoder} {E : Code k C₅} {A : Installation w S P k E L C}
    (F : NativeNetwork.Stages A) (R : NativeNetwork.Readers A) (rule : Rule x)
    (profile : Test) (amplitude radius scale : ℝ) (n : ℕ)
    (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (actual : ∀ d, PilotAdmission.InstrumentLaw (A.pilot d) (F.actualPilot d))
    (native : ∀ d, NativePilot.InstrumentLaw (A.pilot d) (F.flights d) (F.nativePilot d))
    (live : ∀ d β (input : State k.Message) ρ, Reduced (atPilot (A.pilot d) (A.write β)) input ρ →
      RegisteredInput rule (fun i => .pilot profile amplitude radius scale n L d i)
        (F.actualPilot d) (F.nativePilot d) (A.pilot d) β ρ (stateMean (A.write β).field x.D.energy))
    (blank : ∀ d β, RegisteredInput rule (fun i => .pilot profile amplitude radius scale n L d i)
      (F.actualPilot d) (F.nativePilot d) (A.pilot d) β (R.blank d β) (stateMean (A.write β).field x.D.energy)) :
    F.pilotAdmits R (fun n L d i => rule.operate (.pilot profile amplitude radius scale n L d i)) n := by
  intro d
  let center : P.box := ⟨P.center, Metric.mem_closedBall_self P.positive.1.le⟩
  have hTotal := QG.Scalar.Laboratory.NativeNetworkAssembly.reader_pilot_total (A.get d)
  have hLimit := QG.Scalar.Laboratory.NativePilotWholeLimit.wholeLimit_of_outcomes fit hTotal
    (actual d) (native d) (blank d center).price
  exact ⟨actual d, native d, hLimit, fun β =>
    ⟨fun input ρ hρ => onInput_of_registered_rows rule _ (F.levels d) (live d β input ρ hρ),
      onInput_of_registered_rows rule _ (F.levels d) (blank d β)⟩⟩

end QG.Scalar.Laboratory.NativePilotGrant
