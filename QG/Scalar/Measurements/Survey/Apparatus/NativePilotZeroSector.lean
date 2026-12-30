import QG.Scalar.Integration.Calibration.RegisteredNativePilotPrice
import QG.Scalar.Fields.Operators.SpectralRows

/-! The first moments omitted by the installed pilot's weighted price. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition QG.Witness QG.Spectral
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotGrant (sectorStock SectorMoments veto_sector_moments quote_of_sector_moments)
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant

/-- A Bochner integral belongs to the spectral form graph when the
actual integrand has an almost-everywhere graph bound with an integrable
majorant. Bounded spectral cutoffs supply measurability of the graph image. -/
theorem rootIntegral_of_ae_graph_bound {H : Hilbert} (A : Spectrum H)
    {μ : Measure ℝ} {f : ℝ → H.E} {bound : ℝ → ℝ}
    (hf : Integrable f μ) (hb : Integrable bound μ)
    (hgraph : ∀ᵐ s ∂μ, ∃ z, Graph A.root (f s) z ∧ ‖z‖ ≤ bound s) :
    ∃ z, Graph A.root (∫ s, f s ∂μ) z ∧ ‖z‖ ≤ ∫ s, bound s ∂μ := by
  let g (s : ℝ) := if h : ∃ z, Graph A.root (f s) z ∧ ‖z‖ ≤ bound s then h.choose else 0
  have hg : ∀ᵐ s ∂μ, Graph A.root (f s) (g s) ∧ ‖g s‖ ≤ bound s :=
    hgraph.mono fun s hs => by simpa only [g, dite_eq_left hs] using hs.choose_spec
  have hm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n s => A.bounded (cut rad n) (f s))
    (fun n => (A.bounded (cut rad n)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (hg.mono fun s hs => (graphCuts A radMeas _ _).mp hs.1)
  have hgI := hb.mono' hm (hg.mono fun _ hs => hs.2)
  refine ⟨∫ s, g s ∂μ, (graphBandIff A radMeas).mpr ?_,
    MeasureTheory.norm_integral_le_of_norm_le hb (hg.mono fun _ hs => hs.2)⟩
  intro n
  rw [← (A.bounded (cut rad n)).integral_comp_comm hf,
    ← (A.P (band rad n)).integral_comp_comm hgI]
  exact integral_congr_ae (hg.mono fun s hs => (graphBandIff A radMeas).mp hs.1 n)

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- The interaction-picture integrand of the installed `Arm.flight`. -/
def pilotFlightSource (a : Arm w L) (j : Fin a.P) (v : x.H.E) (s : ℝ) : x.H.E :=
  x.wait (L * a.start - s) (a.H j s (a.U j s v))

/-- The form-domain estimate for the actual installed flight at a physical
stop. The incoming column and every occurrence of the arm are fixed by
the canonical flight equation. -/
theorem pilotFlight_root_bound (a : Arm w L) (j : Fin a.P)
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) {t : ℝ}
    (ht : t ∈ Set.Icc (L * a.start) (L * a.stop)) {bound : ℝ → ℝ}
    (hb : IntegrableOn bound (Set.Ioc (L * a.start) t))
    (hsource : ∀ᵐ s ∂volume.restrict (Set.Ioc (L * a.start) t),
      ∃ z, Graph x.D.energy.root (pilotFlightSource a j v s) z ∧ ‖z‖ ≤ bound s) :
    ∃ z, Graph x.D.energy.root (x.wait (L * a.start - t) (a.U j t v)) z ∧
      ‖z‖ ≤ ‖p‖ + ‖-Complex.I / c.hbar‖ * (∫ s in L * a.start..t, bound s) := by
  obtain ⟨hf, he⟩ := a.flight j t ht v
  obtain ⟨z, hz, hnorm⟩ := rootIntegral_of_ae_graph_bound x.D.energy
    (f := pilotFlightSource a j v) hf.1 hb hsource
  let q : ℂ := -Complex.I / c.hbar
  refine ⟨p + q • z, ?_, ?_⟩
  · rw [he, intervalIntegral.integral_of_le ht.1]
    exact graphMem.mpr (x.D.energy.root.graph.add_mem (graphMem.mp hp)
      (x.D.energy.root.graph.smul_mem q (graphMem.mp hz)))
  · rw [intervalIntegral.integral_of_le ht.1]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_smul q z).le.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))))

private theorem rootMoment_eq_lintegral {H : Hilbert} {A : Spectrum H} (hA : A.nonnegative)
    {v z : H.E} (hz : Graph A.root v z) :
    (∫⁻ e, ENNReal.ofReal e ∂A.law v) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [rootMoment hA hz, ofReal_integral_eq_lintegral_ofReal ((rootDom hA _).mp hz.choose)
    (positiveAE hA _)]

private theorem stateMean_eq_column_lintegrals {H : Hilbert} (A : Spectrum H) (σ : State H) :
    σ.mean A = ∑' n, ∫⁻ e, ENNReal.ofReal e ∂A.law (σ.vec n) := by
  rw [trueMean, stateLaw, lintegral_sum_measure]

private theorem root_columns_of_finite_mean {H : Hilbert} {A : Spectrum H}
    (hA : A.nonnegative) {σ : State H} (hσ : σ.mean A ≠ ⊤) :
    ∃ p : ℕ → H.E, (∀ n, Graph A.root (σ.vec n) (p n)) ∧
      HasSum (fun n => ‖p n‖ ^ 2) (stateMean σ A) := by
  have hf (n : ℕ) : (∫⁻ e, ENNReal.ofReal e ∂A.law (σ.vec n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hσ
    rw [stateMean_eq_column_lintegrals]
    exact ENNReal.le_tsum (f := fun k => ∫⁻ e, ENNReal.ofReal e ∂A.law (σ.vec k)) n
  have hv (n : ℕ) : σ.vec n ∈ A.root.domain :=
    (rootDom hA _).mpr ((lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable
      (positiveAE hA _)).mp (hf n))
  let p (n : ℕ) := A.root ⟨σ.vec n, hv n⟩
  have hp (n : ℕ) : Graph A.root (σ.vec n) (p n) := ⟨hv n, rfl⟩
  have he : σ.mean A = ∑' n, ENNReal.ofReal (‖p n‖ ^ 2) := by
    rw [stateMean_eq_column_lintegrals]
    exact tsum_congr fun n => rootMoment_eq_lintegral hA (hp n)
  have hs := (QG.Scalar.Fields.nonnegative_series_iff _ (fun n => sq_nonneg ‖p n‖)).mp
    (he ▸ hσ.lt_top)
  refine ⟨p, hp, ?_⟩
  have hmean := congrArg ENNReal.toReal he
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)] at hmean
  change HasSum _ ((σ.mean A).toReal)
  rw [hmean]
  exact hs.hasSum

variable {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {ρ stock : State x.H}

private theorem physicalWait_energy_law (s : ℝ) (v : x.H.E) :
    x.D.energy.law (x.wait s v) = x.D.energy.law v := by
  have h : x.wait s v = QG.Oscillator.waitUnitary c.hbar x.D.energy s v := by
    rw [QG.Oscillator.waitUnitary_apply]
    exact x.D.wait _ _
  rw [h, QG.Scalar.Integration.spectral_wait_law]

private theorem physicalWait_root_norm (s : ℝ) {v z : x.H.E}
    (hz : Graph x.D.energy.root v z) :
    ∃ u, Graph x.D.energy.root (x.wait s v) u ∧ ‖u‖ = ‖z‖ := by
  have hd : x.wait s v ∈ x.D.energy.root.domain := (rootDom x.D.positive _).mpr (by
    rw [physicalWait_energy_law]
    exact (rootDom x.D.positive _).mp hz.choose)
  let u := x.D.energy.root ⟨x.wait s v, hd⟩
  have hu : Graph x.D.energy.root (x.wait s v) u := ⟨hd, rfl⟩
  refine ⟨u, hu, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [rootMoment x.D.positive hu, rootMoment x.D.positive hz, physicalWait_energy_law]

/-- The only source input for a chosen zero-weight sector and physical
stop is the form-graph majorant on the actual reached columns.
Square summability is imposed on the integrated majorants. -/
def PilotSectorSourceFormBound (a : Arm w L) (j : Fin a.P) (stock : State x.H) (t : ℝ) : Prop :=
  ∃ bound : ℕ → ℝ → ℝ,
    (∀ n, IntegrableOn (bound n) (Set.Ioc (L * a.start) t)) ∧
    (∀ n, ∀ᵐ s ∂volume.restrict (Set.Ioc (L * a.start) t),
      ∃ z, Graph x.D.energy.root (pilotFlightSource a j (stock.vec n) s) z ∧ ‖z‖ ≤ bound n s) ∧
    Summable (fun n => (∫ s in L * a.start..t, bound n s) ^ 2)

/-- An integrable relative form bound on the installed physical source
columns supplies the flight majorant. The spectral wait does not change
the form norm, and finite incoming energy supplies the square summability. -/
theorem pilotSectorSourceFormBound_of_relative (a : Arm w L) (j : Fin a.P)
    (stock : State x.H) (incoming : stock.mean x.D.energy ≠ ⊤)
    {t : ℝ} {envelope : ℝ → ℝ} (he : IntegrableOn envelope (Set.Ioc (L * a.start) t))
    (hsource : ∀ n p, Graph x.D.energy.root (stock.vec n) p →
      ∀ᵐ s ∂volume.restrict (Set.Ioc (L * a.start) t),
        ∃ z, Graph x.D.energy.root (a.H j s (a.U j s (stock.vec n))) z ∧
          ‖z‖ ≤ envelope s * (‖stock.vec n‖ + ‖p‖)) :
    PilotSectorSourceFormBound a j stock t := by
  obtain ⟨p, hp, hpsum⟩ := root_columns_of_finite_mean x.D.positive incoming
  let magnitude (n : ℕ) := ‖stock.vec n‖ + ‖p n‖
  have hSq : Summable (fun n => magnitude n ^ 2) := Summable.of_nonneg_of_le
    (fun n => sq_nonneg (magnitude n)) (fun n => by
      dsimp [magnitude]
      nlinarith [sq_nonneg (‖stock.vec n‖ - ‖p n‖)])
    ((stock.trace_one.summable.add hpsum.summable).mul_left 2)
  refine ⟨fun n s => envelope s * magnitude n, fun n => he.mul_const _, ?_, ?_⟩
  · intro n
    filter_upwards [hsource n _ (hp n)] with s hs
    obtain ⟨z,hz,hb⟩ := hs
    obtain ⟨u,hu,hn⟩ := physicalWait_root_norm (L * a.start - s) hz
    exact ⟨u, hu, hn.trans_le hb⟩
  · simpa only [intervalIntegral.integral_mul_const, mul_pow] using
      hSq.mul_left ((∫ s in L * a.start..t, envelope s) ^ 2)

/-- The installed sector on the same reached stock has finite first
moment, with a bound from the incoming mean and the integrated source. -/
theorem sector_mean_bound_of_flight {j : Fin (T.arms i r).P}
    (active : T.authorized i r) (incoming : stock.mean x.D.energy ≠ ⊤) {t : ℝ}
    (ht : t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop))
    (bound : ℕ → ℝ → ℝ)
    (hb : ∀ n, IntegrableOn (bound n) (Set.Ioc (L * (T.arms i r).start) t))
    (hs : ∀ n, ∀ᵐ s ∂volume.restrict (Set.Ioc (L * (T.arms i r).start) t),
      ∃ z, Graph x.D.energy.root (pilotFlightSource (T.arms i r) j (stock.vec n) s) z ∧
        ‖z‖ ≤ bound n s)
    (hSq : Summable (fun n => (∫ s in L * (T.arms i r).start..t, bound n s) ^ 2)) :
    MeanBound (sectorStock T i r stock j t) x.D.energy
      (2 * (stateMean stock x.D.energy + ‖-Complex.I / c.hbar‖ ^ 2 *
        ∑' n, (∫ s in L * (T.arms i r).start..t, bound n s) ^ 2)) := by
  let a := T.arms i r
  let d (n : ℕ) := ∫ s in L * a.start..t, bound n s
  let M := ‖-Complex.I / c.hbar‖
  obtain ⟨p, hp, hpSum⟩ := root_columns_of_finite_mean x.D.positive incoming
  have hmajor := (hpSum.add (hSq.hasSum.mul_left (M ^ 2))).mul_left 2
  refine ⟨?_, by unfold stateMean; positivity⟩
  rw [stateMean_eq_column_lintegrals, ← hmajor.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hmajor.summable]
  apply ENNReal.tsum_le_tsum
  intro n
  obtain ⟨z,hz,hn⟩ := pilotFlight_root_bound a j (hp n) ht (hb n) (hs n)
  change (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (sectorUnitary T i r j t (stock.vec n))) ≤ _
  rw [sectorUnitary, ite_eq_left active, ← physicalWait_energy_law (L * a.start - t),
    rootMoment_eq_lintegral x.D.positive hz]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖z‖ ^ 2 ≤ (‖p n‖ + M * d n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 * (‖p n‖ ^ 2 + M ^ 2 * d n ^ 2) :=
      by nlinarith [sq_nonneg (‖p n‖ - M * d n)]

/-- The original aggregate peak, with all sector first moments finite.
The graph supplier is used only on powered zero-weight sectors. -/
theorem sectorMoments_of_zero_weight_source {base : ℝ} (price : PilotPrice T ρ base)
    (hL : 0 < L) (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock)
    (hSource : T.authorized i r → ∀ t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop),
      ∀ j : Fin (T.arms i r).P, (T.arms i r).weights j = 0 →
        PilotSectorSourceFormBound (T.arms i r) j stock t) :
    SectorMoments T i r stock
      ((base + C * c.hbar * (N : ℝ) ^ 4 / (L * b) + C * c.hbar * (N : ℝ) ^ 4 / (L * b)) /
        PilotAdmission.prefixWeight T ρ i r) := by
  have hIncoming := incoming_finite_of_price price hL hr reached
  refine ⟨hIncoming, fun t ht => ⟨?_, QG.Scalar.Integration.pilot_weighted_charge_at_stop price hL hr reached ht⟩⟩
  intro j
  by_cases hj : (T.arms i r).weights j = 0
  · by_cases ha : T.authorized i r
    · obtain ⟨bound, hb, hs, hSq⟩ := hSource ha t ht j hj
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (sector_mean_bound_of_flight ha hIncoming ht bound hb hs hSq).1
    · exact ((veto_sector_moments ha stock hIncoming).evolved t ht).1 j
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (sector_mean_bound_at_stop price hL hr reached hj ht).1

/-- The same reached stock, prices and phase levels provide the
original prefix quote with the aggregate weighted peak. -/
theorem quote_of_zero_weight_source {base : ℝ} (price : PilotPrice T ρ base)
    (hL : 0 < L) (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) (levels : PilotAdmission.PhaseLevels T i r)
    (hSource : T.authorized i r → ∀ t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop),
      ∀ j : Fin (T.arms i r).P, (T.arms i r).weights j = 0 →
        PilotSectorSourceFormBound (T.arms i r) j stock t) :
    PilotAdmission.Quote T i r levels ρ stock
      ((base + C * c.hbar * (N : ℝ) ^ 4 / (L * b) + C * c.hbar * (N : ℝ) ^ 4 / (L * b)) /
        PilotAdmission.prefixWeight T ρ i r) :=
  quote_of_sector_moments levels reached price hr (sectorMoments_of_zero_weight_source price hL hr reached hSource)

end QG.Scalar.Laboratory.NativePilotAdmission
