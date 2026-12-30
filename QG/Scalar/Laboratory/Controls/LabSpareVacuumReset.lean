import QG.Scalar.Laboratory.Controls.LabVacuumReset

/-! The canonical reset on the full working and spare columns, fixed
before choosing a later disjoint clock. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means pilotShift)
open private labVacuumResetIndex from QG.Scalar.Laboratory.Controls.LabVacuumReset
open private dialInstalled_zero_range from QG.Scalar.Laboratory.Dials.LabDialSpectator
open private amplitude_finset_sum pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {m r : ℕ}

omit [Fintype ι] in
private def labSpareResetColumn (F : Canonical.Spares.Frame D m)
    (a : (ι ⊕ Fin m) → ℕ) : x.H.E :=
  F.V 0 ((F.V a).toContinuousLinearMap.adjoint x.o)

/-- The normalized vacuum reset on the original joint working and spare
columns, with zero padding outside the occupation enumeration. -/
def labSpareVacuumReset (F : Canonical.Spares.Frame D m) : State x.H := by
  let e := labVacuumResetIndex (ι ⊕ Fin m)
  let f := labSpareResetColumn F
  refine ⟨Function.extend e f 0, ?_⟩
  have h : HasSum (fun a => ‖f a‖ ^ 2) 1 := by
    simpa only [f, labSpareResetColumn, (F.V 0).norm_map, QG.Cutoffs.vacuumNorm x.D, one_pow] using
      columnCoefficients_hasSum F.toColumns x.o
  have he (j : ℕ) : ‖Function.extend e f 0 j‖ ^ 2 =
      Function.extend e (fun a => ‖f a‖ ^ 2) 0 j := by
    have hzero : (fun z : x.H.E => ‖z‖ ^ 2) ∘ (0 : ℕ → x.H.E) = 0 := by
      funext i
      simp
    rw [Function.apply_extend (fun z : x.H.E => ‖z‖ ^ 2) e 0 j, hzero]
    rfl
  simp only [he]
  exact (hasSum_extend_zero e.injective).mpr h

/-- The joint occupation enumeration computes the canonical spare reset
on every bounded test operator. -/
theorem labSpareVacuumReset_reset (F : Canonical.Spares.Frame D m) :
    Canonical.Spares.reset F.toColumns 0 x.o (labSpareVacuumReset F) := by
  intro B
  let e := labVacuumResetIndex (ι ⊕ Fin m)
  let f := labSpareResetColumn F
  change (∑' j, ev (Function.extend e f 0 j) B) = ∑' a, ev (f a) B
  have he (j : ℕ) : ev (Function.extend e f 0 j) B =
      Function.extend e (fun a => ev (f a) B) 0 j := by
    have hzero : (fun z : x.H.E => ev z B) ∘ (0 : ℕ → x.H.E) = 0 := by
      funext i
      simp [ev]
    rw [Function.apply_extend (fun z : x.H.E => ev z B) e 0 j, hzero]
    rfl
  simp only [he, tsum_extend_zero e.injective]

/-- Every joint reset column lies in the zero-clock range of any
supplied disjoint dial. The spectator acts on the full original working
and spare factorization. -/
theorem labSpareVacuumReset_mem_dialZero (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    ∀ j, (labSpareVacuumReset F).vec j ∈ range (T.V 0) := by
  let Q := projector (T.V 0)
  have hQ_vac : Q x.o = x.o := by
    obtain ⟨u, hu⟩ := labVacuum_mem_dialZero a S b hx B T hL
    rw [← hu]
    change T.V 0 ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 u)) = T.V 0 u
    rw [adjointIso]
  obtain ⟨G, hGq, hGp⟩ := Fields.oscillatorFrame a S b hx w F.pairs
  let O : Ordinary G := ⟨F.toColumns, by simpa only [hGq, hGp] using F.ladder⟩
  have hOrth (j : Clock r) (i : ι ⊕ Fin m) :
      pairAmp (clockAmp B j) (G.q i) = 0 ∧ pairAmp (clockAmp B j) (G.p i) = 0 := by
    rcases j with ⟨⟨s, k⟩, reflected⟩
    rw [hGq, hGp]
    have h := hB s k i
    cases reflected
    · exact ⟨h.1, h.2.1⟩
    · exact h.2.2
  have hLines := dialWorking_lines_commute a S b hx B T hL hOrth
  have hq (i : ι ⊕ Fin m) := Fields.field_ordinary x a S b hx w (G.skew.1 i).1
  have hp (i : ι ⊕ Fin m) := Fields.field_ordinary x a S b hx w (G.skew.1 i).2
  obtain ⟨R, hR⟩ := labOrdinary_spectator_of_lines O Q hq hp hLines
  let e := labVacuumResetIndex (ι ⊕ Fin m)
  let f := labSpareResetColumn F
  intro j
  change Function.extend e f 0 j ∈ range (T.V 0)
  by_cases hj : j ∈ range e
  · obtain ⟨k, rfl⟩ := hj
    rw [e.injective.extend_apply]
    have h := labColumns_intertwiner_commutes F.toColumns (R₀ := R) hR k 0
    have hc := DFunLike.congr_fun h.eq x.o
    change Q (f k) = F.V 0 ((F.V k).toContinuousLinearMap.adjoint (Q x.o)) at hc
    rw [hQ_vac] at hc
    exact ⟨(T.V 0).toContinuousLinearMap.adjoint (f k), hc⟩
  · rw [Function.extend_apply' (f := e) f 0 j hj]
    exact ⟨0, (T.V 0).map_zero⟩

/-- The original pilot shift preserves the supplied ordinary zero-clock
range for each disjoint jointly reset frame. -/
theorem labSpareVacuumReset_pilotShift_mem_dialZero (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (y : Means ι) : ∀ j, pilotShift A y ((labSpareVacuumReset F).vec j) ∈ range (T.V 0) := by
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
  obtain ⟨z, hz⟩ := labSpareVacuumReset_mem_dialZero F a S b hx B hB T hL j
  rw [← hz]
  change x.F.D (∑ i, f i) (T.V 0 z) ∈ range (T.V 0)
  rw [hF]
  have he := DFunLike.congr_fun hDisp.eq (T.V 0 z)
  change Q (S.displacement (∑ i, f i) (T.V 0 z)) =
    S.displacement (∑ i, f i) (T.V 0 ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 z))) at he
  rw [adjointIso] at he
  exact ⟨(T.V 0).toContinuousLinearMap.adjoint (S.displacement (∑ i, f i) (T.V 0 z)), he⟩

/-- One joint reset serves both pilots before choosing the cutoff, bank,
or ordinary dial ladders. -/
theorem exists_labSpareVacuumReset_pair (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (y : Bool → Means ι) :
    ∃ σ : State x.H, Canonical.Spares.reset F.toColumns 0 x.o σ ∧
      ∀ (r : ℕ) (B : Canonical.Timing.DialBank x r) (_ : Canonical.Spares.disjointClock F B)
        (T : Columns x.H (Clock r → ℕ))
        (_ : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
          (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
        (k : Bool) (j : ℕ), pilotShift A (y k) (σ.vec j) ∈ range (T.V 0) := by
  exact ⟨labSpareVacuumReset F, labSpareVacuumReset_reset F,
    fun _ B hB T hL k => labSpareVacuumReset_pilotShift_mem_dialZero F a S b hx B hB T hL (y k)⟩

end QG.Scalar.Laboratory
