import QG.Scalar.Laboratory.Controls.LabComparedDial
import QG.Scalar.Laboratory.Controls.StockState

/-! The original vacuum marginal on the working remainder, with the
same countable reset presentation for every later disjoint dial bank. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply
open private dialInstalled_zero_range from QG.Scalar.Laboratory.Dials.LabDialSpectator
open private amplitude_finset_sum pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι}

private def labVacuumResetIndex (ι : Type) [Fintype ι] : (ι → ℕ) ↪ ℕ := by
  let _ : Encodable (ι → ℕ) := Encodable.ofCountable _
  exact ⟨Encodable.encode, Encodable.encode_injective⟩

omit [Fintype ι] in
private def labVacuumResetColumn (D : Ordinary A) (a : ι → ℕ) : x.H.E :=
  D.V 0 ((D.V a).toContinuousLinearMap.adjoint x.o)

/-- The normalized vacuum reset on the supplied ordinary working columns.
The occupation index is embedded into the natural numbers and unused
indices carry the zero column. -/
def labVacuumReset (D : Ordinary A) : State x.H := by
  let e := labVacuumResetIndex ι
  let f := labVacuumResetColumn D
  refine ⟨Function.extend e f 0, ?_⟩
  have h : HasSum (fun a => ‖f a‖ ^ 2) 1 := by
    simpa only [f, labVacuumResetColumn, (D.V 0).norm_map, QG.Cutoffs.vacuumNorm x.D, one_pow] using
      columnCoefficients_hasSum D.toColumns x.o
  have he (j : ℕ) : ‖Function.extend e f 0 j‖ ^ 2 =
      Function.extend e (fun a => ‖f a‖ ^ 2) 0 j := by
    have hzero : (fun z : x.H.E => ‖z‖ ^ 2) ∘ (0 : ℕ → x.H.E) = 0 := by
      funext i
      simp
    rw [Function.apply_extend (fun z : x.H.E => ‖z‖ ^ 2) e 0 j, hzero]
    rfl
  simp only [he]
  exact (hasSum_extend_zero e.injective).mpr h

/-- This presentation computes the original `startingAxes` reading on
every bounded operator, with the actual vacuum marginal. -/
theorem labVacuumReset_startingAxes (D : Ordinary A) : startingAxes D (labVacuumReset D) := by
  intro B
  let e := labVacuumResetIndex ι
  let f := labVacuumResetColumn D
  change (∑' j, ev (Function.extend e f 0 j) B) = ∑' a, ev (f a) B
  have he (j : ℕ) : ev (Function.extend e f 0 j) B =
      Function.extend e (fun a => ev (f a) B) 0 j := by
    have hzero : (fun z : x.H.E => ev z B) ∘ (0 : ℕ → x.H.E) = 0 := by
      funext i
      simp [ev]
    rw [Function.apply_extend (fun z : x.H.E => ev z B) e 0 j, hzero]
    rfl
  simp only [he, tsum_extend_zero e.injective]

private theorem labVacuumReset_vec (D : Ordinary A) (j : ℕ) :
    (labVacuumReset D).vec j = 0 ∨ ∃ a, (labVacuumReset D).vec j = labVacuumResetColumn D a := by
  let e := labVacuumResetIndex ι
  let f := labVacuumResetColumn D
  change Function.extend e f 0 j = 0 ∨ ∃ a, Function.extend e f 0 j = f a
  by_cases hj : j ∈ range e
  · obtain ⟨a, rfl⟩ := hj
    exact Or.inr ⟨a, e.injective.extend_apply f 0 a⟩
  · exact Or.inl (Function.extend_apply' (f := e) f 0 j hj)

variable {D : Ordinary A} {m r : ℕ}

omit [Fintype ι] in
/-- The actual vacuum lies in the ordinary zero-clock column for every
supplied ladder family of both dial copies. -/
theorem labVacuum_mem_dialZero (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (B : Canonical.Timing.DialBank x r)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    x.o ∈ range (T.V 0) := by
  have hRange := dialInstalled_zero_range a S b hx B T hL
  have hVac : x.o = S.expVec 0 := x.Q.vacuum.trans
    (congrArg (fun B : BoundaryData c x.H => B.fock.o) hx)
  let g : QG.Scalar.Microscopic.RemainderAmplitude (clockAmp B) :=
    ⟨⟨0, zero_amplitude⟩, fun j => by simp [pairAmp]⟩
  rw [hRange, hVac]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self g))

/-- Every reset presentation column lies in the ordinary zero-clock range
for all disjoint working and dial frames. -/
theorem labVacuumReset_mem_dialZero (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    ∀ j, (labVacuumReset D).vec j ∈ range (T.V 0) := by
  let Q := projector (T.V 0)
  have hQ_vac : Q x.o = x.o := by
    obtain ⟨z, hz⟩ := labVacuum_mem_dialZero a S b hx B T hL
    rw [← hz]
    change T.V 0 ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 z)) = T.V 0 z
    rw [adjointIso]
  have hLines := dialWorking_lines_commute a S b hx B T hL (dialWorking_pair_eq_zero F B hB)
  have hq (i : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 i).1
  have hp (i : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 i).2
  obtain ⟨R, hR⟩ := labOrdinary_spectator_of_lines D Q hq hp hLines
  intro j
  rcases labVacuumReset_vec D j with h | ⟨k, h⟩
  · exact ⟨0, by rw [h, map_zero]⟩
  · have hOp := labColumns_intertwiner_commutes D.toColumns (R₀ := R) hR k 0
    have hc := DFunLike.congr_fun hOp.eq x.o
    change Q (labVacuumResetColumn D k) = D.V 0 ((D.V k).toContinuousLinearMap.adjoint (Q x.o)) at hc
    rw [hQ_vac] at hc
    exact ⟨(T.V 0).toContinuousLinearMap.adjoint (labVacuumResetColumn D k), hc.trans h.symm⟩

/-- The original pilot displacement sends every reset presentation column
into the same ordinary zero-clock range, for arbitrary pilot means. -/
theorem labVacuumReset_pilotShift_mem_dialZero (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (y : Means ι) : ∀ j, pilotShift A y ((labVacuumReset D).vec j) ∈ range (T.V 0) := by
  let f (i : ι) := (-y i (-1)) • A.p i
  have hf (i : ι) : Amplitude (f i) := by
    simpa only [f, Complex.coe_smul] using amplitude_smul ((-y i (-1) : ℝ) : ℂ) (A.skew.1 i).2
  have hOrth := dialWorking_pair_eq_zero F B hB
  have hPair (j : Clock r) : pairAmp (clockAmp B j) (∑ i, f i) = 0 := by
    rw [pair_finset_sum _ _ (clockAmp_valid B j).1 (fun i _ => hf i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [show f i = ((-y i (-1) : ℝ) : ℂ) • A.p i from (Complex.coe_smul _ _).symm,
      pair_smul_right, (hOrth j i).2, mul_zero]
  have hRange := dialInstalled_zero_range a S b hx B T hL
  let Q := projector (T.V 0)
  have hDisp := dialZeroClock_displacement_commutes S (clockAmp B) T hRange
    (amplitude_finset_sum f Finset.univ (fun i _ => hf i))
    (fun j => ⟨(clockAmp_valid B j).1, hPair j⟩)
  have hF : x.F.D = S.displacement := congrArg (fun B : BoundaryData c x.H => B.fock.D) hx
  intro j
  obtain ⟨z, hz⟩ := labVacuumReset_mem_dialZero F a S b hx B hB T hL j
  rw [← hz]
  change x.F.D (∑ i, f i) (T.V 0 z) ∈ range (T.V 0)
  rw [hF]
  have he := DFunLike.congr_fun hDisp.eq (T.V 0 z)
  change Q (S.displacement (∑ i, f i) (T.V 0 z)) =
    S.displacement (∑ i, f i) (T.V 0 ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 z))) at he
  rw [adjointIso] at he
  exact ⟨(T.V 0).toContinuousLinearMap.adjoint (S.displacement (∑ i, f i) (T.V 0 z)), he⟩

/-- A single vacuum reset presentation serves both main and calibration
pilots before any disjoint dial bank is chosen. -/
theorem exists_labVacuumReset_pair (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (y : Bool → Means ι) :
    ∃ σ : Bool → State x.H, (∀ k, startingAxes D (σ k)) ∧
      ∀ (r : ℕ) (B : Canonical.Timing.DialBank x r) (_ : Canonical.Spares.disjointClock F B)
        (T : Columns x.H (Clock r → ℕ))
        (_ : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
          (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
        (k : Bool) (j : ℕ), pilotShift A (y k) ((σ k).vec j) ∈ range (T.V 0) := by
  exact ⟨fun _ => labVacuumReset D, fun _ => labVacuumReset_startingAxes D,
    fun _ B hB T hL k => labVacuumReset_pilotShift_mem_dialZero F a S b hx B hB T hL (y k)⟩

end QG.Scalar.Laboratory
