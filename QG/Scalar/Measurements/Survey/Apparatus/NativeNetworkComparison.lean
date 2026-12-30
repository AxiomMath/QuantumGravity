import QG.Witness.Processing
import QG.Witness.Split
import QG.Canonical.NativeNetwork
import QG.Scalar.Integration.Operations.PromisedStock
import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Cutoffs.LevelGrid

/-! Transfer the same chronological dilation to both complete comparisons. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory.NativeNetworkComparison

open QG.ScalarModel QG.Canonical QG.Cutoffs QG.Recognition QG.Witness
open QG.Scalar.Integration QG.Scalar.Records

variable {c : Constants} {x : Realized c} {H K : Hilbert}

/-- A countable family retaining the complete Kraus index before discarding it. -/
def columnIso {α : Type} [Countable α] (a : α → Between H K)
    (hn : ∀ v, HasSum (fun j => ‖a j v‖ ^ 2) (‖v‖ ^ 2)) : Iso H (joint K α) := by
  let V := stack a (fun v => (hn v).summable) (fun v => (hn v).tsum_eq.le)
  refine { toLinearMap := V.toLinearMap, norm_map' := fun v => ?_ }
  change ‖V v‖ = ‖v‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (idleSquare (V v)).tsum_eq.symm.trans (hn v).tsum_eq

@[simp] theorem columnIso_apply {α : Type} [Countable α] (a : α → Between H K)
    (hn : ∀ v, HasSum (fun j => ‖a j v‖ ^ 2) (‖v‖ ^ 2)) (v : H.E) (j : α) :
    columnIso a hn v j = a j v := rfl

/-- Compare the supplied isometric realizations before a common output channel. -/
structure Comparison (native : Native.Index x → Pull H K) (actual : Pull H K) where
  carrier : Hilbert
  read : Channel carrier K
  column : Native.Index x → Iso H carrier
  limit : Iso H carrier
  nativePull : ∀ i B, native i B = (process read (column i)).pull B
  actualPull : ∀ B, actual B = (process read limit).pull B
  strong : ∀ v ε, 0 < ε → Native.EventuallyBoth fun i => ‖column i v - limit v‖ < ε

/-- A single common discard channel suffices when the finite and continuum
pulls have been identified with their exact Kraus readings. -/
private def comparisonOfStrongKraus {α : Type} [Countable α]
    {native : Native.Index x → Pull H K} {actual : Pull H K}
    (a : Native.Index x → α → Between H K) (a₀ : α → Between H K)
    (ha : ∀ i v, HasSum (fun j => ‖a i j v‖ ^ 2) (‖v‖ ^ 2))
    (ha₀ : ∀ v, HasSum (fun j => ‖a₀ j v‖ ^ 2) (‖v‖ ^ 2))
    (hReading : ∀ i B v, HasSum (fun j => ⟪a i j v, B (a i j v)⟫_ℂ)
      ⟪v, native i B v⟫_ℂ)
    (hReading₀ : ∀ B v, HasSum (fun j => ⟪a₀ j v, B (a₀ j v)⟫_ℂ)
      ⟪v, actual B v⟫_ℂ)
    (hStrong : ∀ v ε, 0 < ε → Native.EventuallyBoth fun i =>
      ‖columnIso (a i) (ha i) v - columnIso a₀ ha₀ v‖ < ε) :
    Comparison native actual := by
  let Q := firstChannel (LinearIsometryEquiv.refl ℂ (joint K α).E)
  have hpull (V : Iso H (joint K α)) (B : Op K) (v : H.E) :
      HasSum (fun j => ⟪V v j, B (V v j)⟫_ℂ) ⟪v, (process Q V).pull B v⟫_ℂ := by
    change HasSum _ ⟪v, sandwich V.toContinuousLinearMap (Q.pull B) v⟫_ℂ
    rw [sandwichEntry]
    change HasSum _ ⟪V v, Q.pull B (V v)⟫_ℂ
    rw [firstChannelApply]
    exact lp.hasSum_inner _ _
  refine ⟨joint K α, Q, fun i => columnIso (a i) (ha i), columnIso a₀ ha₀, ?_, ?_, hStrong⟩
  · intro i B
    exact operatorDiag fun v => (hReading i B v).unique (hpull _ B v)
  · intro B
    exact operatorDiag fun v => (hReading₀ B v).unique (hpull _ B v)

private theorem levelEventually {h : Native.Index x → Prop} {bg bs : ℕ}
    (hBoth : Native.EventuallyBoth h) :
    ∀ᶠ i in (levelGrid bg bs x.Q.cutoff.series.threshold).tail, h ⟨bg, bs, i⟩ := by
  obtain ⟨Ng, Ns, hi⟩ := hBoth bg bs
  exact (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mpr
    ⟨max Ng Ns, fun i hg hs => hi i ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hs)⟩

private theorem eventuallyBoth_of_level {h : Native.Index x → Prop}
    (hLevel : ∀ bg bs,
      ∀ᶠ i in (levelGrid bg bs x.Q.cutoff.series.threshold).tail, h ⟨bg, bs, i⟩) :
    Native.EventuallyBoth h := by
  intro bg bs
  obtain ⟨n, hn⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp (hLevel bg bs)
  exact ⟨n, n, hn⟩

private theorem tendsto_idle_of_coordinates {ι α : Type} {l : Filter ι}
    {z : ι → Idle K α} {w : Idle K α} (hn : ∀ i, ‖z i‖ = ‖w‖)
    (hc : ∀ j, Tendsto (fun i => z i j) l (𝓝 (w j))) :
    Tendsto z l (𝓝 w) := by
  classical
  have hinner : Tendsto (fun i => ⟪w, z i⟫_ℂ) l (𝓝 ⟪w, w⟫_ℂ) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (4 * (‖w‖ + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp
      (lp.hasSum_single ENNReal.ofNat_ne_top w)) δ hδ).exists
    let p : Idle K α := ∑ j ∈ s, lp.single 2 j (w j)
    have hp : ‖p - w‖ < δ := by simpa only [p, dist_eq_norm] using hs
    have hfinite : Tendsto (fun i => ⟪p, z i⟫_ℂ) l (𝓝 ⟪p, w⟫_ℂ) := by
      simpa only [p, sum_inner, lp.inner_single_left, Function.comp_apply, id_eq] using
        tendsto_finsetSum s (fun j _ => (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hc j))
    filter_upwards [Metric.tendsto_nhds.mp hfinite (ε / 2) (half_pos hε)] with i hi
    rw [dist_eq_norm] at hi ⊢
    calc
      _ = ‖⟪w - p, z i⟫_ℂ + (⟪p, z i⟫_ℂ - ⟪p, w⟫_ℂ) +
          ⟪p - w, w⟫_ℂ‖ := by simp only [inner_sub_left]; ring_nf
      _ ≤ ‖w - p‖ * ‖z i‖ + ‖⟪p, z i⟫_ℂ - ⟪p, w⟫_ℂ‖ + ‖p - w‖ * ‖w‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) le_rfl))
          (norm_inner_le_norm _ _))
      _ < ε := by
        rw [hn i, norm_sub_rev w p]
        have htail : ‖p - w‖ * ‖w‖ ≤ ε / 4 := by
          apply (mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)).trans
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * (‖w‖ + 1))]
          nlinarith
        linarith
  have hsquare : Tendsto (fun i => ‖w - z i‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hinner
    have h := ((tendsto_const_nhds (x := ‖w‖ ^ 2)).sub (hre.const_mul 2)).add
      (tendsto_const_nhds (x := ‖w‖ ^ 2))
    have hw : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) w
    simpa only [Function.comp_apply, norm_sub_sq (𝕜 := ℂ), hn, RCLike.re_to_complex, hw,
      show ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2 = 0 by ring] using h
  have hs := hsquare.sqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa only [dist_eq_norm, norm_sub_rev, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
    sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using Metric.tendsto_nhds.mp hs ε hε

/-- Pointwise convergence of the Kraus operators is enough once both
families preserve the norm and retain the same countable label space. -/
theorem krausColumn_strong {α : Type} [Countable α] (a : Native.Index x → α → Between H K)
    (a₀ : α → Between H K)
    (ha : ∀ i v, HasSum (fun j => ‖a i j v‖ ^ 2) (‖v‖ ^ 2))
    (ha₀ : ∀ v, HasSum (fun j => ‖a₀ j v‖ ^ 2) (‖v‖ ^ 2))
    (hPoint : ∀ j v ε, 0 < ε → Native.EventuallyBoth fun i => ‖a i j v - a₀ j v‖ < ε)
    (v : H.E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ‖columnIso (a i) (ha i) v - columnIso a₀ ha₀ v‖ < ε := by
  apply eventuallyBoth_of_level
  intro bg bs
  let z (i : LevelSetting bg bs x.Q.cutoff.series.threshold) : Idle K α :=
    columnIso (a ⟨bg, bs, i⟩) (ha ⟨bg, bs, i⟩) v
  let w : Idle K α := columnIso a₀ ha₀ v
  let l : Filter (LevelSetting bg bs x.Q.cutoff.series.threshold) :=
    (levelGrid bg bs x.Q.cutoff.series.threshold).tail
  have hn (i) : ‖z i‖ = ‖w‖ := by
    dsimp only [z, w]
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hc (j : α) : Tendsto (fun i => z i j) l (𝓝 (w j)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    simpa only [z, w, columnIso_apply, dist_eq_norm] using
      levelEventually (bg := bg) (bs := bs) (hPoint j v δ hδ)
  have h := tendsto_idle_of_coordinates (K := K) hn hc
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp h ε hε

/-- Exact Kraus readings, normalization and strong comparison of the
individual operators give the common dilation for a channel pair. -/
def Comparison.ofKraus {α : Type} [Countable α]
    {native : Native.Index x → Pull H K} {actual : Pull H K}
    (a : Native.Index x → α → Between H K) (a₀ : α → Between H K)
    (ha : ∀ i v, HasSum (fun j => ‖a i j v‖ ^ 2) (‖v‖ ^ 2))
    (ha₀ : ∀ v, HasSum (fun j => ‖a₀ j v‖ ^ 2) (‖v‖ ^ 2))
    (hReading : ∀ i B v, HasSum (fun j => ⟪a i j v, B (a i j v)⟫_ℂ)
      ⟪v, native i B v⟫_ℂ)
    (hReading₀ : ∀ B v, HasSum (fun j => ⟪a₀ j v, B (a₀ j v)⟫_ℂ)
      ⟪v, actual B v⟫_ℂ)
    (hPoint : ∀ j v ε, 0 < ε → Native.EventuallyBoth fun i => ‖a i j v - a₀ j v‖ < ε) :
    Comparison native actual :=
  comparisonOfStrongKraus a a₀ ha ha₀ hReading hReading₀ fun v _ hε =>
    krausColumn_strong a a₀ ha ha₀ hPoint v hε

private theorem processedDistance_stock {J Y : Iso H K} {O : Hilbert}
    (P : Channel K O) (τ : State H) :
    completeError (process P J) (process P Y) {τ} ≤ promisedStockError τ J Y := by
  apply Real.sSup_le _ (by unfold promisedStockError; positivity)
  rintro _ ⟨R, hR, ρ, τ', hτ', hρ, σ, σ', hσ, hσ', rfl⟩
  let : Countable R := hR
  have ht : τ' = τ := Set.mem_singleton_iff.mp hτ'
  subst τ'
  have hJ : Applies P (includeDensity J ρ) σ := fun i j B => by
    rw [includeBlocks]
    exact hσ i j B
  have hY : Applies P (includeDensity Y ρ) σ' := fun i j B => by
    rw [includeBlocks]
    exact hσ' i j B
  exact (predual_applies P hJ hY).trans (includeDensity_predual_le_promisedStock J Y hρ)

/-- The blank's single input promise constrains the field marginal. The
count floors apply to every extension of that marginal by an idle. -/
theorem Comparison.stock {native : Native.Index x → Pull H K} {actual : Pull H K}
    (C : Comparison native actual) (τ : State H) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ErrorLE (native i) actual ε {τ} := by
  apply eventuallyBoth_of_level
  intro bg bs
  have hcol (v : H.E) : Tendsto
      (fun i => C.column ⟨bg, bs, i⟩ v)
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 (C.limit v)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    simpa only [dist_eq_norm] using levelEventually (bg := bg) (bs := bs) (C.strong v δ hδ)
  filter_upwards [(promisedStockError_tendsto τ hcol).eventually (gt_mem_nhds hε)] with i hi
  exact ⟨process C.read (C.column ⟨bg, bs, i⟩), process C.read C.limit,
    fun B => ⟨C.nativePull _ B, C.actualPull B⟩,
    (processedDistance_stock C.read τ).trans hi.le⟩

/-- On the finite message register strong convergence controls the operator
norm of the dilation and hence the complete error for all message states. -/
theorem Comparison.message {α : Type} [Fintype α]
    {native : Native.Index x → Pull (Register α) K} {actual : Pull (Register α) K}
    (C : Comparison native actual) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ErrorLE (native i) actual ε := by
  classical
  apply eventuallyBoth_of_level
  intro bg bs
  let ℓ := (levelGrid bg bs x.Q.cutoff.series.threshold).tail
  let J := fun i : LevelSetting bg bs x.Q.cutoff.series.threshold => C.column ⟨bg, bs, i⟩
  let f := fun i => (J i).toContinuousLinearMap - C.limit.toContinuousLinearMap
  let basis := (EuclideanSpace.basisFun α ℂ).reindex (Fintype.equivFin α)
  have hterm (a : Fin (Fintype.card α)) : Tendsto (fun i => ‖f i (basis a)‖) ℓ (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    simpa [f, J, dist_eq_norm] using levelEventually (bg := bg) (bs := bs)
      (C.strong (basis a) δ hδ)
  have hs : Tendsto (fun i => ∑ a, ‖f i (basis a)‖ ^ 2) ℓ (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => (hterm a).pow 2)
  have hb : Tendsto (fun i => 2 * Real.sqrt (∑ a, ‖f i (basis a)‖ ^ 2)) ℓ (𝓝 0) := by
    simpa using hs.sqrt.const_mul 2
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with i hi
  refine ⟨process C.read (J i), process C.read C.limit,
    fun B => ⟨C.nativePull _ B, C.actualPull B⟩,
    (processedDistance C.read (J i) C.limit Set.univ).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_le_columns basis (f i))
    zero_le_two).trans hi.le

open QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical.Stations

variable {w : Field x} {S : History → Tangent} {e : QG.Canonical.Background x}
  {b : ℝ} {χ : Test} {Harm : Harmonics} {P : Prior e χ b Harm}
  {N : ℕ} {L C : ℝ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
  {system : Installation w S P k E L C}

/-- A common count rectangle for the exact received and blank pulls. Each
blank retains the original writer field and uses only the free wait
to the pilot entrance. -/
theorem wholeLimit_of_comparisons (F : NativeNetwork.Stages system)
    (R : NativeNetwork.Readers system)
    (hReceive : ∀ β d M, Nonempty (Comparison
      (fun i => NativeNetwork.nativeReceived (system.get d) (system.write β)
        (F.writerDrive β) (F.nativePilot d) (R.drive d) i M)
      (received (system.get d) (system.write β) M)))
    (hBlank : ∀ d M, Nonempty (Comparison
      (fun i => NativeNetwork.nativeBlank (system.get d) (F.nativePilot d) (R.drive d) i M)
      (NativeNetwork.actualBlank (system.get d) M))) :
    NativeNetwork.WholeLimit F R := by
  classical
  intro β ε hε
  apply eventuallyBoth_of_level
  intro bg bs
  let ι := Fin 5 × Mask
  have he (j : ι) :
      ∀ᶠ i in (levelGrid bg bs x.Q.cutoff.series.threshold).tail,
        ErrorLE (NativeNetwork.nativeReceived (system.get j.1) (system.write β)
          (F.writerDrive β) (F.nativePilot j.1) (R.drive j.1) ⟨bg, bs, i⟩ j.2)
          (received (system.get j.1) (system.write β) j.2) ε ∧
        ErrorLE (NativeNetwork.nativeBlank (system.get j.1) (F.nativePilot j.1)
          (R.drive j.1) ⟨bg, bs, i⟩ j.2)
          (NativeNetwork.actualBlank (system.get j.1) j.2) ε {(system.write β).field} := by
    obtain ⟨D⟩ := hReceive β j.1 j.2
    obtain ⟨B⟩ := hBlank j.1 j.2
    exact (levelEventually (D.message hε)).and (levelEventually (B.stock (system.write β).field hε))
  have hAll := (eventually_all_finite (Set.toFinite (Set.univ : Set ι))).mpr fun j _ => he j
  exact hAll.mono fun _ hi d M => hi (d, M) (Set.mem_univ _)

end QG.Scalar.Laboratory.NativeNetworkComparison
