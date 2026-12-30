import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanSupport

/-! The admitted source uses the literal generator span of the canonical
link. The preopening row, vacuum and soft components are separated by
the high nonscalar carrier legs in every generator. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Scalar.Binding QG.Canonical.BindingRanges
open scoped BigOperators Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.ProtectedLoanReturn

open PhysicalClockFactor (Inputs PlacementInputs)
open QG.Canonical.BH.IdleLaw (Link Placement Chart Table Live)
open QG.ScalarModel.BH.IdleLaw (clockParticles clockGroup)
open RadialEmissionBank (physicalLevels)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {F : Barrier}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {w : Field x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {T : Table B} {D : Placement M T} {K : Chart D}

private theorem closure_span_pairing_left {S : Set x.H.E} {u v : x.H.E}
    (hu : u ∈ closure (Submodule.span ℂ S : Set x.H.E))
    (h : ∀ w ∈ S, ⟪w, v⟫_ℂ = 0) : ⟪u, v⟫_ℂ = 0 := by
  have hspan : Submodule.span ℂ S ≤ (Submodule.span ℂ {v})ᗮ :=
    Submodule.span_le.mpr fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h w hw)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (closure_minimal hspan (Submodule.isClosed_orthogonal _) hu)

private theorem supported_pairing_zero {u v : x.H.E} {I L : ∀ n, Shell n → Spins n → Prop}
    (hu : QG.Canonical.BodyPlacement.Supported x u I) (hv : QG.Canonical.BodyPlacement.Supported x v L)
    (h : ∀ n k σ, I n k σ → L n k σ → False) : ⟪u, v⟫_ℂ = 0 := by
  apply (x.F.inner u v).unique
  suffices he : ∀ n, sectorInner (x.F.wave n u) (x.F.wave n v) = 0 by
    simpa only [he] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  intro n
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [hu n, hv n] with k huk hvk
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hz : x.F.wave n u k σ = 0
  · simp [hz]
  · have hv0 : x.F.wave n v k σ = 0 := by
      by_contra hne
      exact h n k σ (huk σ hz) (hvk σ hne)
    rw [hv0, mul_zero]

/-- The admitted read on a vector is zero exactly when that vector pairs
to zero with every literal generator of the same key and depth. -/
theorem admitted_level_zero_iff_generators (N : Link D K) (k j : ℕ) (v : x.H.E) :
    D.shifts.source.level k (j, true) v = 0 ↔
      ∀ s : Live B, s.val.1 = j → ∀ u ∈ (N.copies s).generators k, ⟪u, v⟫_ℂ = 0 := by
  let Q := D.shifts.source.level k (j, true)
  have hs : Q.adjoint = Q := (D.shifts.source.projection k (j, true)).1.adjoint_eq
  constructor
  · intro h s hj u hu
    have hf : Q u = u := (N.enclosure k j u).mpr
      (subset_closure (Submodule.subset_span ⟨s, hj, hu⟩))
    calc
      ⟪u, v⟫_ℂ = ⟪Q u, v⟫_ℂ := by rw [hf]
      _ = ⟪u, Q.adjoint v⟫_ℂ := (Q.adjoint_inner_right _ _).symm
      _ = 0 := by rw [hs]; change ⟪u, D.shifts.source.level k (j, true) v⟫_ℂ = 0; rw [h, inner_zero_right]
  · intro h
    apply ext_inner_left ℂ
    intro u
    change ⟪u, Q v⟫_ℂ = ⟪u, 0⟫_ℂ
    rw [inner_zero_right, ← hs, Q.adjoint_inner_right]
    have hf : Q (Q u) = Q u := DFunLike.congr_fun (D.shifts.source.projection k (j, true)).2 u
    apply closure_span_pairing_left ((N.enclosure k j (Q u)).mp hf)
    rintro z ⟨s, hj, hz⟩
    exact h s hj z hz

private theorem generator_has_high_nonscalar (N : Link D K) {s : Live B} {k : ℕ}
    {u : x.H.E} (hu : u ∈ (N.copies s).generators k) :
    QG.Canonical.BodyPlacement.Supported x u
      (fun n (q : Shell n) σ => 16 ≤ n ∧ ∃ i, σ i ≠ sc ∧ 1 < frequency c (q i)) := by
  obtain ⟨_, _, _, _, _, hplaced⟩ := hu
  intro n
  filter_upwards [hplaced.1 n] with q hq
  intro σ hσ
  obtain ⟨tt, scalar, row, _, htt, _, hparts⟩ := hq σ hσ
  let i := tt 0
  have hi : i ∈ clockParticles c (r s.val.1) q σ := by
    change i ∈ {l | l ∈ clockParticles c (r s.val.1) q σ}
    rw [hparts]
    exact Or.inl ⟨0, rfl⟩
  have hgroup := (Finset.mem_filter.mp hi).2
  have hspin : σ i ≠ sc := (htt 0).1
  have hr : 1 ≤ r s.val.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow : 1 ≤ (r s.val.1) ^ (4 / 5 : ℝ) := Real.one_le_rpow hr (by norm_num)
  rcases hgroup with h | h
  · have hcard : 16 ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tt tt.injective
    exact ⟨hcard, i, hspin, hpow.trans_lt h.2⟩
  · exact (hspin h.1).elim

/-- A full wave whose nonscalar frequencies are bounded by one is
orthogonal to every admitted generator, at any given scale and depth. -/
theorem admitted_level_zero_of_nonscalar_cut (N : Link D K) {v : x.H.E}
    (hv : QG.Canonical.BodyPlacement.Supported x v
      (fun n (q : Shell n) σ => ∀ i, σ i ≠ sc → frequency c (q i) ≤ 1)) (k j : ℕ) :
    D.shifts.source.level k (j, true) v = 0 := by
  apply (admitted_level_zero_iff_generators N k j v).mpr
  intro s _ u hu
  apply supported_pairing_zero (generator_has_high_nonscalar N hu) hv
  intro n q σ hgen hcut
  obtain ⟨i, hs, hhi⟩ := hgen.2
  exact (hhi.not_ge (hcut i hs))

private theorem section_nonscalar_le_one (p : Body.Calibration b) {n : ℕ} {a : ℝ}
    {copy hard : Bool} {U : Set ℝ} {g : Space3 → Sector n} {q : Shell (n+3)} {σ : Spins (n+3)}
    (ha : 1 ≤ a) (hw : Body.sectionWave p x a copy hard U g q σ ≠ 0) :
    ∀ i, σ i ≠ sc → frequency c (q i) ≤ 1 := by
  obtain ⟨π, hmark, hrow, _⟩ := MarkerRows.sectionWave_witness p hw
  have hwindows := hrow.2.2.2.2.1
  have hfilling : a ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hlow : a ^ (-3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hall : ∀ i : Fin (n+3), σ (π i) ≠ sc → frequency c (q (π i)) ≤ 1 := by
    refine Fin.addCases (fun i hn => ?_) (fun i hn => (hn (hmark i).1).elim)
    rcases hwindows i with h | h | h
    · exact h.2.trans hlow
    · exact h.2.trans hfilling
    · exact (hn h.1).elim
  intro i hi
  simpa only [Equiv.apply_symm_apply] using hall (π.symm i) (by simpa using hi)

private theorem section_column_nonscalar_cut {a : ℝ} {copy hard : Bool} {U : Set ℝ}
    {n : ℕ} {g : Space3 → Sector n} {v : x.H.E} (ha : 1 ≤ a)
    (hz : ∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0)
    (hv : x.F.wave (n+3) v =ᵐ[volume] Body.sectionWave p x a copy hard U g) :
    QG.Canonical.BodyPlacement.Supported x v
      (fun n (q : Shell n) σ => ∀ i, σ i ≠ sc → frequency c (q i) ≤ 1) := by
  intro l
  by_cases hl : l = n+3
  · subst l
    filter_upwards [hv] with q hq
    intro σ hσ
    rw [hq] at hσ
    exact section_nonscalar_le_one p ha hσ
  · filter_upwards [hz l hl] with q hq
    intro σ hσ
    exact (hσ (congrFun hq σ)).elim

/-- All binding marker rows of either shift and arbitrary price restriction avoid the
admitted source. The entire closed span keeps the exclusion. -/
theorem admitted_level_zero_of_marker_row (N : Link D K) {first : ℕ} (hfirst : 1 ≤ first)
    {copy : Bool} {U : Set ℝ} {v : x.H.E} (hv : v ∈ Body.spanAt p x first copy U) (k j : ℕ) :
    D.shifts.source.level k (j, true) v = 0 := by
  let Q := D.shifts.source.level k (j, true)
  apply closure_minimal (Submodule.span_le.mpr ?_) Q.isClosed_ker hv
  rintro u ⟨m, hm, n, g, hard, hz, hu⟩
  have ha : 1 ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hfirst.trans hm)
  exact admitted_level_zero_of_nonscalar_cut N (section_column_nonscalar_cut ha hz hu) k j

/-- The hard row at every occupied housing level is part of the unshifted marker span. -/
theorem admitted_level_zero_of_hard_row (N : Link D K) {first : ℕ} (hfirst : 1 ≤ first)
    {v : x.H.E} (hv : v ∈ hardRow p x first) (k j : ℕ) :
    D.shifts.source.level k (j, true) v = 0 := by
  let Q := D.shifts.source.level k (j, true)
  apply closure_minimal (Submodule.span_le.mpr ?_) Q.isClosed_ker hv
  rintro u ⟨m, hm, n, g, hz, hu⟩
  have ha : 1 ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hfirst.trans hm)
  exact admitted_level_zero_of_nonscalar_cut N (section_column_nonscalar_cut ha hz hu) k j

/-- The binding assignment's two actual row projections have admitted-free ranges in
ordinary field coordinates. -/
theorem admitted_level_zero_assignment (N : Link D K) (copy : Bool) (v : x.H.E) (k j : ℕ) :
    D.shifts.source.level k (j, true) (M.P copy v) = 0 := by
  have hv : M.P copy v ∈ Set.range (M.P copy) := ⟨v, rfl⟩
  rw [(M.rows copy).2] at hv
  exact admitted_level_zero_of_marker_row N (Nat.le_of_lt M.large) hv k j

/-- The sixteen injected carrier indices also exclude any field supported
in the sectors with fewer than sixteen particles. -/
theorem admitted_level_zero_of_low_number (N : Link D K) {v : x.H.E}
    (hv : ∀ n, 16 ≤ n → x.F.wave n v =ᵐ[volume] 0) (k j : ℕ) :
    D.shifts.source.level k (j, true) v = 0 := by
  apply (admitted_level_zero_iff_generators N k j v).mpr
  intro s _ u hu
  have hLow : QG.Canonical.BodyPlacement.Supported x v (fun n _ _ => n < 16) := by
    intro n
    by_cases hn : 16 ≤ n
    · filter_upwards [hv n hn] with q hq
      intro σ hσ
      exact (hσ (congrFun hq σ)).elim
    · exact ae_of_all _ (fun _ _ _ => Nat.lt_of_not_ge hn)
  exact supported_pairing_zero (generator_has_high_nonscalar N hu) hLow
    (fun _ _ _ hg hl => hl.not_ge hg.1)

/-- Both five/six-particle vacancy banks of the preopening constructions
are disjoint from the admitted source, irrespective of their energy label. -/
theorem admitted_level_zero_of_vacancy (N : Link D K) {I : Set ℝ} (V : Vacancy x I)
    {v : x.H.E} (hv : V.reads v) (k j : ℕ) :
    D.shifts.source.level k (j, true) v = 0 :=
  admitted_level_zero_of_low_number N (fun n hn =>
    hv.1 n (by omega) (by omega)) k j

theorem admitted_level_zero_vacuum (N : Link D K) (k j : ℕ) :
    D.shifts.source.level k (j, true) x.o = 0 := by
  rw [show x.o = x.F.o from x.Q.vacuum]
  exact admitted_level_zero_of_low_number N (fun n hn =>
    QG.Boson.vacuum_positive x.F (by omega : n ≠ 0)) k j

variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
  {C δ : ℝ} {G : Housing M d R s₀ C δ} {W : Ports E t}
  {H : HousingTensor G} {P : PortBank W}

/-- The full soft number and energy bound excludes every high nonscalar
clock leg, including at the smallest dyadic key. -/
theorem admitted_level_zero_of_soft (N : Link D K) {ζ : ℝ} (hR : 0 < R)
    (hBudget : ((2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    {v : x.H.E} (hv : soft x R ζ v) (k j : ℕ) :
    D.shifts.source.level k (j, true) v = 0 := by
  apply admitted_level_zero_of_nonscalar_cut N _ k j
  intro n
  filter_upwards [hv n] with q hq
  intro σ hn i _
  have hs : ¬ (2 * ⌈loan ζ R⌉₊ < n ∨ ∃ i, 3 * bandwidth R < frequency c (q i)) :=
    fun h => hn (congrFun (hq h) σ)
  push Not at hs
  have hc : 0 ≤ 3 * bandwidth R := by unfold bandwidth; positivity
  have hnpos : 0 < n := (Nat.zero_le i.val).trans_lt i.isLt
  have hi : (1 : ℝ) ≤ ((2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * ⌈loan ζ R⌉₊ from hnpos.trans_le hs.1)
  exact (hs.2 i).trans ((le_mul_of_one_le_left hc hi).trans hBudget)

/-- Coherent combinations and norm limits of the checked preopening
components still have zero admitted reads. The low-number part covers
the true vacuum and the physical vacancy sectors. -/
theorem admitted_level_zero_of_preopening_span (N : Link D K) (hR : 0 < R)
    (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    {v : x.H.E} (hv : v ∈ closure (Submodule.span ℂ
      {u | (∃ copy : Bool, u ∈ Set.range (M.P copy)) ∨
        soft x R d.ζ u ∨ (∀ n, 16 ≤ n → x.F.wave n u =ᵐ[volume] 0)} : Set x.H.E))
    (k j : ℕ) : D.shifts.source.level k (j, true) v = 0 := by
  let Q := D.shifts.source.level k (j, true)
  apply closure_minimal (Submodule.span_le.mpr ?_) Q.isClosed_ker hv
  rintro u (⟨copy, v, rfl⟩ | hsoft | hlow)
  · exact admitted_level_zero_assignment N copy v k j
  · exact admitted_level_zero_of_soft N hR hBudget hsoft k j
  · exact admitted_level_zero_of_low_number N hlow k j

/-- Every occupied record housing column is in the unshifted hard row before the final
field identification. -/
theorem admitted_level_zero_housing (N : Link D K) (a : Fin (s₀+1))
    (u : (Level d R a.val).E) (v : H.modes.E) (k j : ℕ) :
    D.shifts.source.level k (j, true) (G.V a.val u (H.softIso v)) = 0 :=
  admitted_level_zero_of_hard_row N (Nat.le_of_lt M.large) (H.hard a u v) k j

private theorem softIso_mem (v : H.modes.E) : soft x R d.ζ (H.softIso v) := by
  have h : H.softIso v ∈ Set.range H.softIso := ⟨v, rfl⟩
  rwa [H.softSpace] at h

/-- On each literal record column, the mounted read retains the actual equipment overlap.
The returned ordinary field is either soft or in the occupied hard row, and both give zero
admitted read. -/
theorem admitted_level_mounted_column (N : Link D K) (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (a : JointColumn H P) (k j : ℕ) :
    D.shifts.source.level k (j, true) (mountedReturn H P e he a.vector) = 0 := by
  rw [mountedReturn_column, map_smul]
  let a' := QG.Scalar.Records.returnedColumn a
  have hField : D.shifts.source.level k (j, true) (x.J.symm a'.field) = 0 := by
    cases h : a'.level with
    | none =>
      rw [JointColumn.field, h, x.J.symm_apply_apply]
      exact admitted_level_zero_of_soft N hR hBudget (softIso_mem a'.soft) k j
    | some r =>
      rw [JointColumn.field, h, x.J.symm_apply_apply]
      exact admitted_level_zero_housing N r.1 (ket r.2) a'.soft k j
  rw [hField, smul_zero]

/-- The exact admitted exclusion extends over arbitrary coherent sums and norm limits of
literal record columns with their full kit equipment. -/
theorem admitted_level_mounted_closed_columns (N : Link D K)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    {u : E.kit.H.E}
    (hu : u ∈ closure (Submodule.span ℂ (Set.range (fun a : JointColumn H P => a.vector)) :
      Set E.kit.H.E)) (k j : ℕ) :
    D.shifts.source.level k (j, true) (mountedReturn H P e he u) = 0 := by
  let Q := (D.shifts.source.level k (j, true)).comp (mountedReturn H P e he)
  apply closure_minimal (Submodule.span_le.mpr ?_) Q.isClosed_ker hu
  rintro _ ⟨a, rfl⟩
  exact admitted_level_mounted_column N e he hR hBudget a k j

/-- The matched soft component of any mounted return makes zero
contribution to the admitted read. -/
theorem admitted_level_mountedReturn (N : Link D K) (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (u : E.kit.H.E) (k j : ℕ) :
    D.shifts.source.level k (j, true) (mountedReturn H P e he u) =
      D.shifts.source.level k (j, true) (mountedReturnResidual (H := H) (P := P) e he u) := by
  rw [mountedReturnResidual, map_sub, admitted_level_zero_of_soft N hR hBudget (softIso_mem _),
    sub_zero]

variable {Src : RadialEmissionBank.PhysicalSources x} {Bank : RadialEmissionBank.FactorInputs Src}
  (A : Inputs Bank f) (L : PlacementInputs A M T)
  {K₀ : Chart (PhysicalClockFactor.placement A L)}
  (N : Link (PhysicalClockFactor.placement A L) K₀)

section Reached

variable {a : QG.Canonical.BH.Inputs B} [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]
  (S : OnInputs a) (i l : Bool) (ε : ℝ)

set_option maxHeartbeats 1000000 in
/-- The admitted-source exclusion for the original successful adjoint
is the vanishing of the original successful analysis on the literal
canonical generators. Both quantifiers range over the full carriers. -/
theorem admitted_successfulReturn_iff_analysis_generators :
    (∀ (z : (ReachedCarrier (a := a) (R := R)).E) k j,
      Bank.source.level k (j, true) (successfulReturn (R := R) S i l ε z) = 0) ↔
      ∀ (k : ℕ) (s : Live B) u, u ∈ (N.copies s).generators k →
        analysis (R := R) S i l ε u = 0 := by
  constructor
  · intro h k s u hu
    apply ext_inner_right ℂ
    intro z
    rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right]
    exact (admitted_level_zero_iff_generators N k s.val.1 _).mp (h z k s.val.1) s rfl u hu
  · intro h z k j
    apply (admitted_level_zero_iff_generators N k j _).mpr
    intro s _ u hu
    rw [ContinuousLinearMap.adjoint_inner_right, h k s u hu, inner_zero_left]

set_option maxHeartbeats 1000000 in
/-- After the independent reached-to-kit calibration, only the pairing of
the actual off-soft mounted residual with the canonical generators remains
for the admitted source. The radial bank tests are separate. -/
theorem admitted_successfulReturn_iff_residual_generators
    (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1) :
    (∀ (z : (ReachedCarrier (a := a) (R := R)).E) k j,
      Bank.source.level k (j, true) (successfulReturn (R := R) S i l ε z) = 0) ↔
    ∀ (z : (ReachedCarrier (a := a) (R := R)).E) (k : ℕ) (s : Live B) u,
      u ∈ (N.copies s).generators k →
      ⟪u, mountedReturnResidual (H := H) (P := P) e he (put (success i l ε z))⟫_ℂ = 0 := by
  have hRead (z : (ReachedCarrier (a := a) (R := R)).E) (k j : ℕ) :
      Bank.source.level k (j, true) (successfulReturn (R := R) S i l ε z) =
        (PhysicalClockFactor.placement A L).shifts.source.level k (j, true)
          (mountedReturnResidual (H := H) (P := P) e he (put (success i l ε z))) := by
    rw [← hCal z]
    exact admitted_level_mountedReturn N e he hR hBudget _ k j
  constructor
  · intro h z k s u hu
    apply (admitted_level_zero_iff_generators N k s.val.1 _).mp _ s rfl u hu
    rw [← hRead]
    exact h z k s.val.1
  · intro h z k j
    rw [hRead]
    exact (admitted_level_zero_iff_generators N k j _).mpr fun s _ u hu => h z k s u hu

set_option maxHeartbeats 1000000 in
/-- On calibrated tested inputs, a physical record-column placement supplies the full
returned admitted-source exclusion at every key and depth. -/
theorem admitted_successfulReturn_of_mounted_closed_columns
    (N : Link (PhysicalClockFactor.placement A L) K₀)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (hColumns : ∀ z : (ReachedCarrier (a := a) (R := R)).E, put (success i l ε z) ∈
      closure (Submodule.span ℂ (Set.range (fun a : JointColumn H P => a.vector)) : Set E.kit.H.E))
    (z : (ReachedCarrier (a := a) (R := R)).E) (k j : ℕ) :
    Bank.source.level k (j, true) (successfulReturn (R := R) S i l ε z) = 0 := by
  rw [← hCal z]
  exact admitted_level_mounted_closed_columns N e he hR hBudget (hColumns z) k j

end Reached

end QG.Scalar.Microscopic.ProtectedLoanReturn
