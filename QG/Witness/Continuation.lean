import QG.Witness.Condition
import QG.Witness.Transfer

/-! Compare the entire joint output of a fixed design, including
any subsequent common adaptive experiment and all positive branches. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Witness
open ScalarModel Recognition

variable {F H L : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {n : ℕ} {δ : ℝ}

theorem initialIff (s : X) (ρ τ : State H) :
    ReadingBound (initial s ρ) (initial s τ) δ ↔ predual ρ τ ≤ δ := by
  refine ⟨fun h => ?_,ReadingBound.initialBound s⟩
  apply csSup_le (Set.nonempty_of_mem (zeroReading _ _))
  rintro _ ⟨T,_,ht,rfl⟩
  simpa only [Ensemble.read, initial, setIntegral_univ, integral_dirac] using h.event .univ ht

/-- The common suffix may use the idle. In particular this includes
each independent idle extension of a suffix on H. -/
def CommonTests (ρ τ : State H) (δ : ℝ) : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (K : Hilbert) (n : ℕ)
    (P : Adaptive H X K Y n) (s : X), ReadingBound (P.output s ρ) (P.output s τ) δ

theorem commonIff (ρ τ : State H) : CommonTests ρ τ δ ↔ predual ρ τ ≤ δ :=
  ⟨fun h => (initialIff () ρ τ).mp (h Unit Unit H 0 .done ()),
   fun h _ _ _ _ _ _ _ _ P s => (ReadingBound.initialBound s h).follow P⟩

/-- A complete comparison on all joint inputs, with existence of
the two amplified outputs and a bound for every presentation. -/
def JointComparison (A B : Channel F H) (δ : ℝ) : Prop :=
  ∀ (R : Type) [Countable R] (ρ : Density (Idle F R)),
    (∃ σ τ, Applies A ρ σ ∧ Applies B ρ τ) ∧
    ∀ σ τ, Applies A ρ σ → Applies B ρ τ → CommonTests (H := joint H R) σ τ δ

theorem processedJoint (P : Channel H L) (J Z : Iso F H)
    (he : 2 * ‖J.toContinuousLinearMap - Z.toContinuousLinearMap‖ ≤ δ) :
    JointComparison (process P J) (process P Z) δ := by
  intro R _ ρ
  obtain ⟨σ,ha,_⟩ := extendedState (process P J) ρ
  obtain ⟨τ,hb,_⟩ := extendedState (process P Z) ρ
  refine ⟨⟨σ,τ,ha,hb⟩,fun a b hj hz => (commonIff _ _).mpr ?_⟩
  apply csSup_le (Set.nonempty_of_mem (zeroReading a b))
  rintro _ ⟨T,_,ht,rfl⟩
  rw [processedRead P J hj, processedRead P Z hz]
  exact (idleOutput J.norm_toContinuousLinearMap_le Z.norm_toContinuousLinearMap_le ρ
    ((pullNorm (extendChannel R P).toOperation T).trans ht)).trans he

theorem JointComparison.promised {A B : Channel F H} (h : JointComparison A B δ)
    (hd : 0 ≤ δ) (promise : Set (Density F.E)) : completeError A B promise ≤ δ := by
  apply Real.sSup_le _ hd
  rintro _ ⟨R,_,ρ,_,_,_,σ,τ,ha,hb,rfl⟩
  exact (commonIff (H := joint H R) _ _).mp ((h R ρ).2 σ τ ha hb)

theorem CommonTests.observation {ρ τ : State H} (h : CommonTests ρ τ δ)
    (P : Adaptive H X L Y n) (s : X) {D : Set Y} (hd : MeasurableSet D) :
    let V := P.output s ρ
    let W := P.output s τ
    |(P.records ρ s).real D - (P.records τ s).real D| ≤ δ / 2 ∧
    (∀ T, ‖T‖ ≤ 1 → ‖V.read D T - W.read D T‖ ≤ δ) ∧
    ∀ p, ∀ hp : 0 < p, ∀ hv : p ≤ V.law.real D, ∀ hw : p ≤ W.law.real D,
      let V' := V.condition D (hp.trans_le hv)
      let W' := W.condition D (hp.trans_le hw)
      ReadingBound V' W' (2*δ/p) ∧ predual V'.average W'.average ≤ 2*δ/p :=
  let e := h X Y L n P s
  ⟨e.records hd,fun _ => e.event hd,fun _ hp hv hw =>
    ⟨e.condition hd hp hv hw,(e.condition hd hp hv hw).average⟩⟩

variable {c : Constants} {x : Realized c} {g s d m : ℕ} {Mask : Type} [Finite Mask]
    {G : ℕ → Hilbert} {K : Set (Fin n → ℝ)} {b : OrthonormalBasis (Fin d) ℂ (G 0).E}
    {level : Mask → SettingAt x g s → Level}
    {U : Mask → SettingAt x g s → (Fin n → ℝ) → Stages G}
    {V : Mask → (Fin n → ℝ) → Stages G}

theorem adaptiveOnAssignment (h : MixedCounts x) (hl : ∀ k, Eligible (level k))
    (hK : IsCompact K) (ht : ReachedTests x b m K level U V) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : SettingAt x g s, N ≤ a.g → N ≤ a.s →
      ∀ k, ∀ t ∈ K, ContractiveUntil (U k a t) m →
      ∀ (L : Hilbert) (P : Channel (G m) L) (J Z : Iso (G 0) (G m)),
      J.toContinuousLinearMap = runTo (U k a t) m → Z.toContinuousLinearMap = runTo (V k t) m →
      ∃ δ, 0 ≤ δ ∧ δ < ε ∧ JointComparison (process P J) (process P Z) δ := by
  apply Setting.eventually_removal.mp
  filter_upwards [wholeDesign (reachedOnAssignment h hl hK ht) hε] with a ha k t ht hu L P J Z hj hz
  refine ⟨_,by positivity,?_,processedJoint P J Z le_rfl⟩
  rw [hj,hz]
  exact (mul_le_mul_of_nonneg_left (runEstimate _ _ b hu) zero_le_two).trans_lt (ha k t ht)

end QG.Witness
