import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningSourceBands
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

/-! The original occupied preimage and the physical radial chains at
every depth. The admitted generator enclosure is upstream of the clock
placement and chart. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.OpeningOccupiedRestrictions

open OpeningSourceBands
open RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  physicalLevel_earlier_fixed)
open QG.Canonical.BodyPlacement (Supported)
open private supported_pairing_zero closure_span_pairing_left section_column_nonscalar_cut
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
  {D : QG.Canonical.BH.HighClock x f J} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {S : PhysicalSources x} {E : FactorInputs S}

/-- On the cut inverse placement, only the fixed head and the
pure-scalar parts of degrees five and six enter this identity test. -/
def BindingSupport (D : QG.Canonical.BH.HighClock x f J) (M : Body.Assignment f p) : Prop :=
  ∀ j ≥ D.s.floor, ∀ u : (D.H j).E,
    M.fixed (inversePlaced D j u) = 0 ∧
      MovingCompatibility.NoScalarVacancyWaves x (inversePlaced D j u)

/-- The supplied eight-particle floor already excludes both scalar
vacancy sectors, so only the installed fixed-head test remains. -/
theorem bindingSupport_of_count (count : InversePlacedCount D 8)
    (fixed : ∀ j ≥ D.s.floor, ∀ u : (D.H j).E, M.fixed (inversePlaced D j u) = 0) :
    BindingSupport D M := by
  intro j hj u
  refine ⟨fixed j hj u, fun n hn => ?_⟩
  have h := inversePlaced_wave_zero_of_count D count hj u (by omega : n < 8)
  filter_upwards [h] with k hk
  exact congrFun hk _

theorem binding_fixes_lateProjection (B : Binding M) (support : BindingSupport D M) :
    ∀ j v, f.binding (lateProjection D j v) = lateProjection D j v := by
  intro j
  apply (forall_lateProjection_iff D (p := fun v => f.binding v = v) (map_zero f.binding)).mpr
  intro hj u
  have h := MovingCompatibility.binding_fixes_of_support B (support j hj u).1 (support j hj u).2
  change f.binding (f.binding.symm (inversePlaced D j u)) = f.binding.symm (inversePlaced D j u)
  rw [f.binding.apply_symm_apply]
  exact f.binding.symm_apply_eq.mpr h.symm |>.symm

/-- The same absence of scalar vacancy waves separates the entire late
projection from every physical vacancy, regardless of the vacancy band. -/
theorem late_annihilates_vacancy (B : Binding M) (support : BindingSupport D M)
    {I : Set ℝ} (V : Vacancy x I) {v : x.H.E} (hv : V.reads v) (j : ℕ) :
    lateProjection D j v = 0 := by
  apply apply_eq_zero_of_inner (lateProjection_project D j).1
  intro w
  apply (forall_lateProjection_iff D (p := fun z => ⟪z, v⟫_ℂ = 0) (inner_zero_left _)).mpr _ w
  intro hj u
  have h := MovingCompatibility.binding_fixes_of_support B (support j hj u).1 (support j hj u).2
  have he : transported D j u = inversePlaced D j u := by
    change f.binding.symm (inversePlaced D j u) = inversePlaced D j u
    exact f.binding.symm_apply_eq.mpr h.symm
  rw [he, ← inner_conj_symm]
  rw [MovingCompatibility.inner_eq_zero_of_noScalarVacancy V hv (support j hj u).2, map_zero]

/-- Exact orthogonality on every scale used by the installed assignment. The floor can be
selected using the uniform row theorem. -/
def RowVacancySeparation (x : Realized c) (p : Body.Calibration b) (floor : ℕ) : Prop :=
  ∀ m ≥ floor, ∀ copy {u : x.H.E}, u ∈ rowSpan x p m copy univ →
    ∀ {I : Set ℝ} (V : Vacancy x I) {v : x.H.E}, V.reads v → ⟪u, v⟫_ℂ = 0

theorem exists_row_vacancy_floor :
    ∃ floor ≥ 1024, ∀ first ≥ floor, RowVacancySeparation x p first := by
  obtain ⟨floor, large, rows, _⟩ := BindingCopySupport.exists_uniform_orthogonality_floor p x
  exact ⟨floor, large, fun first hfirst m hm copy _ hu _ V _ hv =>
    rows m (hfirst.trans hm) copy univ hu V hv⟩

theorem row_aggregate_annihilates_vacancy (B : Binding M)
    (rows : RowVacancySeparation x p M.first) (copy : Bool)
    {I : Set ℝ} (V : Vacancy x I) {v : x.H.E} (hv : V.reads v) :
    M.P copy v = 0 := by
  apply (B.compression.rowSum copy v).unique
  refine (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0).congr_fun ?_
  intro m
  by_cases hm : M.first ≤ m
  · apply apply_eq_zero_of_inner (B.compression.rowProjection m copy).1
    intro w
    refine rows m hm copy ?_ V hv
    rw [← B.compression.rowRange m hm copy]
    exact ⟨w, rfl⟩
  · rw [B.compression.rowBeforeStart m (lt_of_not_ge hm), zero_apply]

theorem fixed_annihilates_vacancy (B : Binding M)
    (rows : RowVacancySeparation x p M.first)
    {I : Set ℝ} (V : Vacancy x I) {v : x.H.E} (hv : V.reads v) :
    M.fixed v = 0 := by
  have hright := row_aggregate_annihilates_vacancy B rows true V hv
  have hleft := row_aggregate_annihilates_vacancy B rows false V hv
  have hmove : M.moving * M.P true = M.moving := by
    simpa only [star_mul, M.reserved.1.1.star_eq, (M.rows true).1.1.star_eq]
      using congrArg star M.reserved.2
  have hz : M.moving v = 0 := by
    rw [← DFunLike.congr_fun hmove v]
    change M.moving (M.P true v) = 0
    rw [hright, map_zero]
  rw [M.pa]
  change M.P false v + (M.P true v - M.moving v) = 0
  rw [hleft, hright, hz, sub_zero, add_zero]

variable (O : LateRanges.OldImage M (lateProjection D))

include O in
/-- Split the literal occupied preimage into its old reserve component
and its actual old defect, for every full late block. -/
theorem old_head_split (j : ℕ) (v : x.H.E) :
    let z := f.occupied.symm (lateProjection D j v)
    z = M.P true z + (1 - M.moving) z := by
  let z := f.occupied.symm (lateProjection D j v)
  have hz : O.image z = z := O.onBlock (lateProjection_project D) (lateProjection_apart D) j v
  have hg : M.P true z = M.moving z := by
    have h := DFunLike.congr_fun O.good z
    change M.P true (O.image z) = M.moving (O.image z) at h
    rwa [hz] at h
  change z = M.P true z + (z - M.moving z)
  rw [hg, add_comm, sub_add_cancel]

/-- On the admitted side, the generators and their exact closed-span
enclosure can be supplied before forming the physical clock chart. -/
structure AdmittedEnclosure (E : FactorInputs S) where
  generators : ℕ → ℕ → Set x.H.E
  enclosure : ∀ d i v, E.source.level d (i, true) v = v ↔
    v ∈ closure (Submodule.span ℂ (generators d i) : Set x.H.E)
  support : ∀ d i u, u ∈ generators d i →
    Supported x u (fun n (k : Shell n) σ =>
      16 ≤ n ∧ ∃ a, σ a ≠ sc ∧ 1 < frequency c (k a))

open QG.Canonical.BH.IdleLaw (Live Table Feed)
open QG.ScalarModel.BH.IdleLaw (clockParticles)

/-- Use the literal copy generators at the original keys and depths.
The closed-span identity concerns the source chain alone. -/
def admittedEnclosureOfCopies
    {w : Field x} {F : Barrier} {Sys : QG.Canonical.BH.System w f J F}
    (T : Table Sys) (feed : ∀ s : Live Sys, Feed p (T.atKey s)) (IZ : Iso x.H x.H)
    (copies : ∀ s : Live Sys, EmissionSpace.Copies p (T.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ)
    (enclosure : ∀ d i v, E.source.level d (i, true) v = v ↔
      v ∈ closure (Submodule.span ℂ
        {u | ∃ s : Live Sys, s.val.1 = i ∧ u ∈ (copies s).generators d} : Set x.H.E)) :
    AdmittedEnclosure E where
  generators d i := {u | ∃ s : Live Sys, s.val.1 = i ∧ u ∈ (copies s).generators d}
  enclosure := enclosure
  support := by
    rintro d i u ⟨s, _, _, _, _, _, _, placed⟩ n
    filter_upwards [placed.1 n] with k hk σ hσ
    obtain ⟨tt, scalar, row, _, htt, _, hparts⟩ := hk σ hσ
    let a := tt 0
    have ha : a ∈ clockParticles c (r s.val.1) k σ := by
      change a ∈ {l | l ∈ clockParticles c (r s.val.1) k σ}
      rw [hparts]
      exact Or.inl ⟨0, rfl⟩
    have hspin : σ a ≠ sc := (htt 0).1
    have hr : 1 ≤ r s.val.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow : 1 ≤ (r s.val.1) ^ (4 / 5 : ℝ) := Real.one_le_rpow hr (by norm_num)
    rcases (Finset.mem_filter.mp ha).2 with ht | ht
    · have hn : 16 ≤ n := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tt tt.injective
      exact ⟨hn, a, hspin, hpow.trans_lt ht.2⟩
    · exact (hspin ht.1).elim

private theorem admitted_annihilates_row (A : AdmittedEnclosure E)
    (d i : ℕ) (copy : Bool) (v : x.H.E) :
    E.source.level d (i, true) (M.P copy v) = 0 := by
  have hrow : M.P copy v ∈ Body.spanAt p x M.first copy univ := by
    rw [← (M.rows copy).2]
    exact ⟨v, rfl⟩
  apply apply_eq_zero_of_inner (E.source.projection d (i, true)).1
  intro w
  have h := DFunLike.congr_fun (E.source.projection d (i, true)).2 w
  apply closure_span_pairing_left ((A.enclosure d i _).mp h)
  intro u hu
  rw [← inner_conj_symm]
  suffices hz : ⟪M.P copy v, u⟫_ℂ = 0 by rw [hz, map_zero]
  apply closure_span_pairing_left hrow
  rintro z ⟨m, hm, n, g, hard, hzero, hwave⟩
  have hscale : (1 : ℝ) ≤ (m : ℝ) ^ 4 :=
    one_le_pow₀ (by exact_mod_cast (Nat.le_of_lt M.large).trans hm)
  apply supported_pairing_zero (section_column_nonscalar_cut hscale hzero hwave) (A.support d i u hu)
  rintro _ k σ hcut ⟨_, a, ha, hhi⟩
  exact hhi.not_ge (hcut a ha)

private theorem admitted_annihilates_vacancy (A : AdmittedEnclosure E)
    {I : Set ℝ} (V : Vacancy x I) {v : x.H.E} (hv : V.reads v) (d i : ℕ) :
    E.source.level d (i, true) v = 0 := by
  apply apply_eq_zero_of_inner (E.source.projection d (i, true)).1
  intro w
  have h := DFunLike.congr_fun (E.source.projection d (i, true)).2 w
  apply closure_span_pairing_left ((A.enclosure d i _).mp h)
  intro u hu
  have hlow : Supported x v (fun n _ _ => n < 16) := by
    intro n
    by_cases hn : 16 ≤ n
    · filter_upwards [hv.1 n (by omega) (by omega)] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim
    · exact ae_of_all _ (fun _ _ _ => Nat.lt_of_not_ge hn)
  exact supported_pairing_zero (A.support d i u hu) hlow (fun _ _ _ hgen hlo => hlo.not_ge hgen.1)

theorem admitted_annihilates_old (K : Moving O) (A : AdmittedEnclosure E)
    (d i j : ℕ) (v : x.H.E) :
    E.source.level d (i, true) (f.occupied.symm (lateProjection D j v)) = 0 := by
  let z := f.occupied.symm (lateProjection D j v)
  have hh := old_head_split O j v
  change z = _ at hh
  change E.source.level d (i, true) z = 0
  rw [hh]
  rw [map_add, admitted_annihilates_row A,
    admitted_annihilates_vacancy A _ (K.oldDefect j v), add_zero]

variable {D₀ second : ℕ → Op x.H} {L : LaterVacancies f D₀ second}
  (B : Binding M) (K : Moving O) (compat : Compatible B K L)
  (patch : ∀ out i, L.patch out i = EmissionBanks.patch x (out, i))
  (rows : RowVacancySeparation x p M.first)

include B K compat patch rows

/-- The actual row read and the old defect are orthogonal to both
radial chains, uniformly in all depths and both source and target bins. -/
theorem radial_annihilates_old (out : Bool) (d i j : ℕ) (v : x.H.E) :
    (physicalLevels S out).level d i (f.occupied.symm (lateProjection D j v)) = 0 := by
  let z := f.occupied.symm (lateProjection D j v)
  let R := (physicalLevels S out).level d i
  apply apply_eq_zero_of_inner ((physicalLevels S out).projection d i).1
  intro w
  change ⟪R w, z⟫_ℂ = 0
  have hr : (L.patch out i).reads (R w) := (patch out i).symm ▸
    EmissionBanks.patch_reads_of_depth x (out, i) d (physicalLevel_reads S out d i w)
  have hz := old_head_split O j v
  change z = _ at hz
  rw [hz]
  rw [inner_add_right, ← (M.P true).adjoint_inner_left, (M.rows true).1.1.adjoint_eq,
    row_aggregate_annihilates_vacancy B rows true _ hr, inner_zero_left, zero_add,
    ← inner_conj_symm, VacancyPatchBanks.inner_eq_zero_of_apart x _ _
      (compat.laterMovingApart (.defect j) out i) (K.oldDefect j v) hr, map_zero]

theorem originalSource (A : AdmittedEnclosure E) (d : ℕ) (i : ℕ × Bool) (j : ℕ) (v : x.H.E) :
    E.source.level d i (f.occupied.symm (lateProjection D j v)) = 0 := by
  rcases i with ⟨i, side⟩
  cases side with
  | false =>
    rw [E.defectLevel]
    exact radial_annihilates_old O B K compat patch rows false d i j v
  | true => exact admitted_annihilates_old O K A d i j v

private theorem old_annihilates_radial (out : Bool) (d i j : ℕ) (v : x.H.E) :
    pullOp f.occupied (lateProjection D j) ((physicalLevels S out).level d i v) = 0 := by
  have h := radial_annihilates_old (S := S) O B K compat patch rows out d i j
  let R := (physicalLevels S out).level d i
  have hs := (physicalLevels S out).projection d i
  have hFix : R (R v) = R v := DFunLike.congr_fun hs.2 v
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right]
  change ⟪w, f.occupied.symm (lateProjection D j (f.occupied (R v)))⟫_ℂ = 0
  rw [← f.occupied.inner_map_map, f.occupied.apply_symm_apply,
    ← (lateProjection D j).adjoint_inner_left, (lateProjection_project D j).1.adjoint_eq,
    ← f.occupied.symm.inner_map_map, f.occupied.symm_apply_apply]
  rw [← hFix, ← R.adjoint_inner_left, hs.1.adjoint_eq, h, inner_zero_left]

/-- The installed occupied factor fixes the literal radial levels. The
same cut support that proves the binding identity also supplies the
remaining late-head orthogonality. -/
theorem occupied_fixed_radial (support : BindingSupport D M) (out : Bool)
    (d i : ℕ) (v : x.H.E) :
    f.occupied ((physicalLevels S out).level d i v) = (physicalLevels S out).level d i v := by
  have hv := physicalLevel_reads S out d i v
  exact (physicalLevel_earlier_fixed B K compat patch out d i v
    (fixed_annihilates_vacancy B rows _ hv)
    (fun j => old_annihilates_radial O B K compat patch rows out d i j v)
    (late_annihilates_vacancy B support _ hv)).2

/-- Package the occupied restrictions and source disjointness for the exact defect columns.
Their second-column geometry is determined by the microscopic placement. -/
def columnInputs (support : BindingSupport D M) (A : AdmittedEnclosure E)
    (defect : ℕ → DefectData x.H) (full : ∀ j, (defect j).source = lateProjection D j)
    (secondApart : Pairwise (fun i j => (defect i).second.adjoint * (defect j).second = 0))
    (enclosed : ∀ j, E.enclosure * (defect j).second = (defect j).second)
    (targetHead : ∀ j v, (physicalLevels S true).level 0 j (E.head ((defect j).second v)) =
      E.head ((defect j).second v)) : PhysicalClockFactor.ColumnInputs E f where
  defect := defect
  apart := by
    intro i j hij
    rw [full, full]
    exact lateProjection_apart D hij
  secondApart := secondApart
  enclosed := enclosed
  targetHead := targetHead
  occupiedTarget := occupied_fixed_radial O B K compat patch rows support true 0
  originalSource j d i v := by
    rw [full]
    exact originalSource O B K compat patch rows A d i j v
  originalTarget j d i v := by
    rw [full]
    exact radial_annihilates_old O B K compat patch rows true d i j v

end QG.Scalar.Microscopic.OpeningOccupiedRestrictions
