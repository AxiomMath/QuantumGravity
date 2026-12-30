import QG.Scalar.Laboratory.Communication.Probes.SignedBank
import QG.Scalar.Laboratory.Dials.LabCoherentCapBudget
import QG.Scalar.Laboratory.Controls.LabSpareClockPreparation

/-! One installed sharp-cap bank for finite presentations and compact dated profiles. -/

noncomputable section

open AddCircle MeasureTheory Set
open scoped Classical ENNReal Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Canonical.Timing QG.Canonical.InstalledSupply
open QG.ScalarModel.Lab (Ordinary Frequency Means Step pilotShift)
open QG.Scalar.Laboratory QG.Scalar.Microscopic

namespace QG.Scalar.Measurements.Laboratory.SignedBank

open private labStock_Lp_error from QG.Scalar.Laboratory.Dials.LabCircleCommonStock
open private dialBoundary_sectors dialClockAmp_annular from QG.Scalar.Laboratory.Dials.DialPacketCore
open private dialInstalled_zero_range from QG.Scalar.Laboratory.Dials.LabDialSpectator
open private dialCappedSpace_image from QG.Scalar.Laboratory.Dials.LabCircleStrictGapStock
open private dialPrepared_of_columns from QG.Scalar.Laboratory.Dials.LabCircleSharpPreparation

local instance : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m : ℕ} {F : QG.Canonical.Spares.Frame O m}

/-- The single installed bank retains the original modes, caps and excitation columns. -/
structure SharpStock (M : InstalledDialModes F r) (T : Columns x.H (Clock r → ℕ))
    (D R : ℝ) (B : DialBank x r) : Prop where
  modes : B.f = M.f
  nonzero : B.Q ≠ 0
  sign : Function.Commute B.Q x.θ.boundary.symmetry.sign
  disjoint : QG.Canonical.Spares.disjointClock F B
  low : ∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2
  zeroClock : ∀ v, B.Q v ∈ range (T.V 0)
  stockCut : ∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v
  rowCut : ∀ s k v, x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
    x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
      x.θ.boundary.symmetry.mate (B.V s k v)
  ordinaryColumn : ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
    (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v)

omit [Fintype ι] in
/-- The inner-cut errors and selection tolerances control every original normalized
column sum and every dated profile in the same installed sharp-cap stock. -/
theorem exists_stock_with_projection_budget
    (M : InstalledDialModes F r) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {d D R ε η ε₀ η₀ : ℝ} (hd : 0 ≤ d) (hGap : d < D)
    (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hη : 0 ≤ η)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    {J : Type*} [Finite J] (u : J → ℕ → x.H.E) (hu : ∀ i, HasSum (fun j => ‖u i j‖ ^ 2) 1)
    (hPrep : ∀ i, (∑' j, ENNReal.ofReal
      (‖u i j - zeroClockCapProjection T d (u i j)‖ ^ 2)) +
        ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hDated : ∀ z t, ‖profiles z t - zeroClockCapProjection T d (profiles z t)‖ ^ 2 +
      η₀ ^ 2 ≤ η ^ 2) :
    ∃ B : DialBank x r, SharpStock M T D R B ∧
      (∀ i, (∑' j, ENNReal.ofReal (‖u i j - B.Q (u i j)‖ ^ 2)) ≤ ENNReal.ofReal (ε ^ 2)) ∧
      (∀ z t, ‖profiles z t - B.Q (profiles z t)‖ ≤ η) ∧
      ∀ z, let g := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖g - B.Q.compLp g‖ ≤ η := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  obtain ⟨bank, hBank, _⟩ := M.vacuumDialBank
  have hL' (i : Clock r) : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp bank i))) (w.freeΦ (modeP (clockAmp bank i))) i := by
    simpa only [clockAmp, hBank] using hL i
  have hCore : ∃ P : DialPacketCore T M.f,
      P.space = (dialPhysicalPacketSpace x (clockAmp bank)).comap (T.V 0).toLinearMap := by
    rw [← hBank]
    exact dialPacketCore_of_ladders_with_space a S b hx T bank hL'
  obtain ⟨P, hP⟩ := hCore
  have hRange : range (T.V 0) =
      (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp bank) : Set x.H.E) := by
    rw [dialBoundary_sectors a S b hx]
    exact dialInstalled_zero_range a S b hx bank T hL'
  have hImage := dialCappedSpace_image P (clockAmp bank) hP hRange D
  have hSign : ∀ v ∈ (P.cappedSpace D).map (T.V 0).toLinearMap,
      x.θ.boundary.symmetry.sign v ∈ (P.cappedSpace D).map (T.V 0).toLinearMap := by
    intro v hv
    change v ∈ T.V 0 '' (P.cappedSpace D : Set T.rem.E) at hv
    change x.θ.boundary.symmetry.sign v ∈ T.V 0 '' (P.cappedSpace D : Set T.rem.E)
    rw [hImage] at hv ⊢
    exact sign_capped_packet (clockAmp bank) (fun i => (clockAmp_valid bank i).2) D hv
  have hBound (v : x.H.E) :
      Metric.infDist v (T.V 0 '' (P.cappedSpace D : Set T.rem.E)) ^ 2 ≤
        ‖v - zeroClockCapProjection T d v‖ ^ 2 := by
    rw [hImage, zeroClockCapProjection_error_sq]
    exact infDist_cappedPacketSpace_sq_le T hRange (dialClockAmp_annular bank) hGap v
  obtain ⟨e, _, hNorm, hVac⟩ := M.unitVacuum_in_zeroClock a S b hx T hL
  have heG : e ∈ closure (P.cappedSpace D : Set T.rem.E) := by
    apply (P.mem_closure_cappedSpace_iff D e).mpr
    rw [hImage]
    apply dialCappedPhysicalPacketSpace_closure_of_strictGap x (clockAmp bank)
      (dialClockAmp_annular bank) hGap _ _ (hVac d hd)
    change (T.V 0) e ∈ (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp bank) : Set x.H.E)
    rw [← hRange]
    exact mem_range_self e
  let E : Z × AddCircle (16 : ℝ) → x.H.E := fun q => profiles q.1 q.2
  have hE : Continuous E := (hProfiles.comp continuous_fst).eval continuous_snd
  obtain ⟨W, hWfin, hW, hNonzero, hComm, hResetBound, hProfileBound⟩ :=
    exists_slice_near_capped_distance P D e hNorm heG hSign u hu (isCompact_range hE) hε₀ hη₀
  let I := P.slice W (hW.trans (P.cappedSpace_le D))
  let B := I.toDialBank M.smooth M.distinct
  have hColumn := P.slice_toDialBank_column W (hW.trans (P.cappedSpace_le D)) M.smooth M.distinct
  have hZero (v : x.H.E) : B.Q v ∈ range (T.V 0) :=
    ⟨I.empty.toContinuousLinearMap.adjoint v, rfl⟩
  have hCap (v : x.H.E) : x.F.energy.P (Iic D) (B.Q v) = B.Q v :=
    P.cappedSpace_energy_fixed D (hW (I.empty.toContinuousLinearMap.adjoint v).property)
  obtain ⟨hSep, hSmall⟩ := M.forInstalledLowGram B rfl
  have hPointwise (z : Z) (t : AddCircle (16 : ℝ)) : ‖profiles z t - B.Q (profiles z t)‖ ≤ η := by
    apply le_of_sq_le_sq _ hη
    have hp := hProfileBound (E (z, t)) (mem_range_self (z, t))
    exact hp.trans ((add_le_add_left (hBound (profiles z t)) _).trans (hDated z t))
  refine ⟨B, ⟨rfl, hNonzero, hComm, hSep, hSmall, hZero, hCap,
    M.columns_energyCutoff_at_radius B rfl hCap hradius, hColumn⟩, ?_, hPointwise, ?_⟩
  · intro i
    exact (hResetBound i).trans
      ((add_le_add_left (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hBound (u i j))) _).trans
        (hPrep i))
  · intro z
    exact labStock_Lp_error _ B.Q (profiles z) hη (hPointwise z)

/-- The installed sign-invariant stock prepares every supplied finite reset/preset
presentation with its original physical pulse and gives the common dated-profile bounds. -/
theorem exists_prepared_bank_with_projection_budget
    (M : InstalledDialModes F r) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {d D R ε η ε₀ η₀ : ℝ} (hd : 0 ≤ d) (hGap : d < D)
    (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hη : 0 ≤ η)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    {J : Type*} [Finite J] (σ τ : J → State x.H) {L : J → ℝ} {y : J → Means ι}
    {g : J → List (Step ι)} {t : J → List (ℝ × ℝ)}
    (C : ∀ i, Circle O (L i) ε (y i) (g i) (t i))
    (hw : ∀ i, 0 < (C i).weight r) (s : J → Preset)
    (hReset : ∀ i, QG.Canonical.Spares.reset F.toColumns 0 x.o (σ i))
    (hSeed : ∀ i j, pilotShift A (y i) ((σ i).vec j) ∈ range (T.V 0))
    (hPulse : ∀ i j, (τ i).vec j =
      ordinaryClockPulse T (C i) (s i)
        (zeroClockCoordinate T (pilotShift A (y i) ((σ i).vec j))))
    (hPrep : ∀ i, (∑' j, ENNReal.ofReal
      (‖pilotShift A (y i) ((σ i).vec j) -
        zeroClockCapProjection T d (pilotShift A (y i) ((σ i).vec j))‖ ^ 2)) +
        ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hDated : ∀ z t, ‖profiles z t - zeroClockCapProjection T d (profiles z t)‖ ^ 2 +
      η₀ ^ 2 ≤ η ^ 2) :
    ∃ B : DialBank x r, SharpStock M T D R B ∧
      (∀ i, QG.Canonical.Spares.prepared F B (C i) (s i) (τ i) (σ i)) ∧
      (∀ z t, ‖profiles z t - B.Q (profiles z t)‖ ≤ η) ∧
      ∀ z, let u := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖u - B.Q.compLp u‖ ≤ η := by
  let u (i : J) (j : ℕ) := pilotShift A (y i) ((σ i).vec j)
  have hu (i : J) : HasSum (fun j => ‖u i j‖ ^ 2) 1 :=
    ((σ i).trace_one).congr_fun fun j => by
      change ‖pilotShift A (y i) ((σ i).vec j)‖ ^ 2 = ‖(σ i).vec j‖ ^ 2
      rw [(pilotShift A (y i)).norm_map]
  obtain ⟨B, hStock, hResetBound, hPointwise, hHaar⟩ :=
    exists_stock_with_projection_budget M a S b hx hL hd hGap hε₀ hη₀ hη hradius u hu hPrep
      profiles hProfiles hDated
  refine ⟨B, hStock, ?_, hPointwise, hHaar⟩
  intro i
  exact dialPrepared_of_columns B hStock.zeroClock hStock.ordinaryColumn (C i) (hw i) (s i) (σ i) (τ i)
    (hReset i) (hSeed i) (hPulse i) (hResetBound i)

open private coherent_smul_legSupport displacedVacuum_smul_eq_expVec from QG.Scalar.Laboratory.Dials.LabCoherentCapBudget

/-- Coherent-column identities give the quantitative error budgets for one sharp
sign-invariant bank across all supplied reset/preset presentations and dated profiles. -/
theorem exists_prepared_bank_with_coherent_columns
    (M : InstalledDialModes F r) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {d D R ε η ε₀ η₀ : ℝ} (hd : 0 ≤ d) (hGap : d < D)
    (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hη : 0 ≤ η)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    {K : Set ℝ} (hClock : ∀ s k, ∀ᵐ p ∂volume, ‖p‖ ∈ K → M.f s k p = 0)
    {R₀ Λ θ P : ℝ} (hR₀ : 0 ≤ R₀) (hθ : 0 < θ)
    (hBudget : let q := Real.exp (Λ * (Real.exp (θ * (c.hbar * R₀)) - 1) - θ * d)
      q + ε₀ ^ 2 ≤ ε ^ 2 ∧ P ^ 2 * q + η₀ ^ 2 ≤ η ^ 2)
    {J : Type*} [Finite J] (σ τ : J → State x.H) {L : J → ℝ} {y : J → Means ι}
    {g : J → List (Step ι)} {t : J → List (ℝ × ℝ)}
    (C : ∀ bit, Circle O (L bit) ε (y bit) (g bit) (t bit))
    (hw : ∀ bit, 0 < (C bit).weight r) (s : J → Preset)
    (hReset : ∀ bit, Canonical.Spares.reset F.toColumns 0 x.o (σ bit))
    (hPulse : ∀ bit j, (τ bit).vec j =
      ordinaryClockPulse T (C bit) (s bit)
        (zeroClockCoordinate T (pilotShift A (y bit) ((σ bit).vec j))))
    (hCoherentReset : ∀ bit j, ∃ (f : Amp) (z : ℂ),
      pilotShift A (y bit) ((σ bit).vec j) = z • x.F.D f x.F.o ∧ Amplitude f ∧
      (∀ᵐ p ∂volume, ∀ i, f p i ≠ 0 → i = sc ∨ ‖p‖ ∈ K) ∧
      (∀ᵐ p ∂volume, R₀ < ‖p‖ → f p = 0) ∧ (pairAmp f f).re ≤ Λ)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hProfileNorm : ∀ z t, ‖profiles z t‖ ≤ P)
    (hCoherentDated : ∀ z t, ∃ (f : Amp) (u : ℂ),
      profiles z t = u • x.F.D f x.F.o ∧ Amplitude f ∧
      (∀ᵐ p ∂volume, ∀ i, f p i ≠ 0 → i = sc ∨ ‖p‖ ∈ K) ∧
      (∀ᵐ p ∂volume, R₀ < ‖p‖ → f p = 0) ∧ (pairAmp f f).re ≤ Λ) :
    ∃ B : DialBank x r, SharpStock M T D R B ∧
      (∀ i, Canonical.Spares.prepared F B (C i) (s i) (τ i) (σ i)) ∧
      (∀ z t, ‖profiles z t - B.Q (profiles z t)‖ ≤ η) ∧
      ∀ z, let u := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖u - B.Q.compLp u‖ ≤ η := by
  obtain ⟨bank, hBank, _⟩ := M.vacuumDialBank
  have hL' (i : Clock r) : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp bank i))) (w.freeΦ (modeP (clockAmp bank i))) i := by
    simpa only [clockAmp, hBank] using hL i
  have hRange : range (T.V 0) =
      (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp bank) : Set x.H.E) := by
    rw [dialBoundary_sectors a S b hx]
    exact dialInstalled_zero_range a S b hx bank T hL'
  have hClockBank : ∀ s k, ∀ᵐ p ∂volume, ‖p‖ ∈ K → bank.f s k p = 0 := by
    rw [hBank]
    exact hClock
  let q := Real.exp (Λ * (Real.exp (θ * (c.hbar * R₀)) - 1) - θ * d)
  have hq : 0 < q := Real.exp_pos _
  have hCut : (Λ * (Real.exp (θ * (c.hbar * R₀)) - 1) - Real.log q) / θ ≤ d := by
    apply (div_le_iff₀ hθ).mpr
    simp only [q, Real.log_exp, sub_sub_cancel, mul_comm θ d, le_refl]
  choose fReset zReset hResetEq hResetAmp hResetLeg hResetRadius hResetIntensity using hCoherentReset
  have hSeed (bit : J) (j : ℕ) : pilotShift A (y bit) ((σ bit).vec j) ∈ range (T.V 0) := by
    rw [hResetEq bit j, displacedVacuum_smul_eq_expVec (hResetAmp bit j), hRange]
    exact (coherent_smul_legSupport (hResetAmp bit j) (hResetLeg bit j) _).mem_dialOrthogonalCoherentSpan
      (clockAmp bank) (fun i => (clockAmp_valid bank i).1) (clockAmp_pair bank)
      (clockAmp_ae_zero_of_scalar_or_radial bank K hClockBank)
  have hPrep (bit : J) : (∑' j, ENNReal.ofReal
      (‖pilotShift A (y bit) ((σ bit).vec j) -
        zeroClockCapProjection T d (pilotShift A (y bit) ((σ bit).vec j))‖ ^ 2)) +
        ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
    let u := fun j => pilotShift A (y bit) ((σ bit).vec j)
    have hu : HasSum (fun j => ‖u j‖ ^ 2) 1 :=
      ((σ bit).trace_one).congr_fun fun j => by
        change ‖pilotShift A (y bit) ((σ bit).vec j)‖ ^ 2 = ‖(σ bit).vec j‖ ^ 2
        rw [(pilotShift A (y bit)).norm_map]
    have hError := zeroClockCapProjection_coherentStock_tsum_le_of_cap bank T hRange hClockBank u
      (hResetEq bit) (hResetAmp bit) (hResetLeg bit) (hResetRadius bit) hR₀ hθ
      (hResetIntensity bit) hq hCut hu
    have hFin : ENNReal.ofReal q + ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
      rw [← ENNReal.ofReal_add hq.le (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hBudget.1
    rw [one_mul] at hError
    exact (add_le_add hError (le_refl (ENNReal.ofReal (ε₀ ^ 2)))).trans hFin
  have hDated (z : Z) (t : AddCircle (16 : ℝ)) :
      ‖profiles z t - zeroClockCapProjection T d (profiles z t)‖ ^ 2 + η₀ ^ 2 ≤ η ^ 2 := by
    obtain ⟨f, u, hEq, hf, hLeg, hRadius, hIntensity⟩ := hCoherentDated z t
    have hError := zeroClockCapProjection_displacedVacuum_smul_error_sq_le_of_cap bank T hRange hClockBank
      hf hLeg hRadius hR₀ hθ hIntensity hq hCut u
    rw [← hEq] at hError
    have hNorm := pow_le_pow_left₀ (norm_nonneg _) (hProfileNorm z t) 2
    have hBound := hError.trans (mul_le_mul_of_nonneg_right hNorm hq.le)
    exact (add_le_add hBound (le_refl (η₀ ^ 2))).trans hBudget.2
  exact exists_prepared_bank_with_projection_budget M a S b hx hL hd hGap hε₀ hη₀ hη hradius
    σ τ C hw s hReset hSeed hPulse hPrep profiles hProfiles hDated

/-- Every full pulse uses the same joint spare vacuum reset and the same selected
bank. The physical columns retain the original normalized clock coefficients. -/
theorem SharpStock.prepare_spare_family {M : InstalledDialModes F r} {D R ε : ℝ}
    {B : DialBank x r} (hStock : SharpStock M T D R B)
    {J : Type*} {L : J → ℝ} {y : J → Means ι}
    {g : J → List (Step ι)} {t : J → List (ℝ × ℝ)}
    (C : ∀ i, Circle O (L i) ε (y i) (g i) (t i))
    (hw : ∀ i, 0 < (C i).weight r) (s : J → Preset)
    (hZero : ∀ i j, pilotShift A (y i) ((labSpareVacuumReset F).vec j) ∈ range (T.V 0))
    (hPrep : ∀ i, (∑' j, ENNReal.ofReal
      (‖pilotShift A (y i) ((labSpareVacuumReset F).vec j) -
        B.Q (pilotShift A (y i) ((labSpareVacuumReset F).vec j))‖ ^ 2)) ≤ ENNReal.ofReal (ε ^ 2)) :
    ∃ τ : J → State x.H,
      (∀ i j, (τ i).vec j = ordinaryClockPulse T (C i) (s i)
        (zeroClockCoordinate T (pilotShift A (y i) ((labSpareVacuumReset F).vec j)))) ∧
      ∀ i, QG.Canonical.Spares.prepared F B (C i) (s i) (τ i) (labSpareVacuumReset F) := by
  let τ (i : J) := labSpareClockState F T (C i) (hw i) (s i) (hZero i)
  refine ⟨τ, fun _ _ => rfl, ?_⟩
  intro i
  apply labSpareClockState_prepared F T B (C i) (hw i) (s i) (hZero i) (hStock.ordinaryColumn (s i))
  simpa only [fun j => zeroClockCoordinate_reconstruct T (hZero i j)] using hPrep i

end QG.Scalar.Measurements.Laboratory.SignedBank
