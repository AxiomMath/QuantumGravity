import QG.Scalar.Laboratory.Communication.Offers.HeadStock
import QG.Scalar.Laboratory.Communication.Offers.AlignedHead

/-! One sharp stock and two full centre comparisons for the aligned ordinary
pulse at every preset of a normalized circle family. -/

noncomputable section

open Filter Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Means Step pilotShift)
open SignedBank AlignedReset AlignedSupply
open private occupiedClock_injective from QG.Scalar.Laboratory.Dials.DialOrdinaryColumns

set_option autoImplicit false

local instance presetHeadPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m : ℕ} {ε : ℝ}
  {y : Preset → Means ι} {g : Preset → List (Step ι)} {dates : Preset → List (ℝ × ℝ)}

/-- The unit circles and compact row set fix all finite heads, a common
tolerance, and the rank tail. At every such rank, a single sharp stock
works with the supplied clock modes and ladders. The same bank serves
every preset, every shared occupation enumeration and every common
drive with the required block graphs and conjugate rows. -/
theorem exists_preset_sharp_stock_centre_estimates
    (F : Canonical.Spares.Frame O m) (hε : 0 < ε)
    (C : ∀ s, Circle O 1 ε (y s) (g s) (dates s)) (P : ∀ s, Trajectory (C s))
    (V : Set (Op x.H)) (hVc : IsCompact V) (hVn : ∀ Q ∈ V, ‖Q‖ ≤ 1)
    (a : Shear c) (X : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary X b)
    {η : ℝ} (hη : 0 < η) :
    ∃ (I : Preset → Finset ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧
      ∀ᶠ r : ℕ in atTop,
        (∀ s, 1 - ε ≤ (C s).weight r ∧ 0 < (C s).weight r) ∧
        ∀ (M : InstalledDialModes F r) (T : Columns x.H (Clock r → ℕ))
          (_hL : ∀ i : Clock r,
            let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
            ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
          (R : ℝ) (_hRadius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
          (_hDrive : ∀ s z, Commute (projector (T.V 0)) ((C s).B z))
          (_hRows : ∀ Q ∈ V, ∀ j k,
            Commute ((T.V k).toContinuousLinearMap.comp (T.V j).toContinuousLinearMap.adjoint) Q),
          ∃ (B : DialBank x r) (D : ℝ), 0 ≤ D ∧ SharpStock M T D R B ∧
            (∀ s, (∑' j, ENNReal.ofReal (‖spareShiftedColumns F (y s) j -
              B.Q (spareShiftedColumns F (y s) j)‖ ^ 2)) ≤ ENNReal.ofReal (δ ^ 2)) ∧
            (∀ z, circleStockMiss B.Q (presetHeadProfiles P I V (fun s => spareShiftedColumns F (y s)) z) ≤ δ) ∧
            ∀ e : ℕ ≃ Occupations ι m r, ∃ τ : Preset → State x.H,
              (∀ s j, (τ s).vec j = ordinaryClockPulse T (C s) s
                (zeroClockCoordinate T (pilotShift A (y s) ((ordinaryReset F e).vec j)))) ∧
              (∀ s, Canonical.Spares.prepared F B (C s) s (τ s) (ordinaryReset F e)) ∧
              ∀ (d : Op x.H) (hd : conjugateRows B d) (_hBlock : ∀ s, blockClock B (C s) d s) s,
                CircleCentreEstimates (P s) B s d hd.1 (τ s)
                  (fun j => pilotShift A (y s) ((ordinaryReset F e).vec j)) V η := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype Preset := Fintype.ofFinite _
  let v (s : Preset) := spareShiftedColumns F (y s)
  have hv (s : Preset) : HasSum (fun j => ‖v s j‖ ^ 2) 1 := spareShiftedColumns_hasSum F (y s)
  choose I tol hTol hRank using
    fun s => circle_centre_errors_eventually (P s) s V hVc hVn (v s) (hv s) hη
  let bounds : Option Preset → ℝ := fun s => s.elim ε tol
  let nonempty : (Finset.univ : Finset (Option Preset)).Nonempty := ⟨none, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' nonempty bounds
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun s _ => by
    cases s with
    | none => exact hε
    | some s => exact hTol s
  have hδε : δ ≤ ε := Finset.inf'_le bounds (Finset.mem_univ none)
  have hδtol (s : Preset) : δ ≤ tol s := Finset.inf'_le bounds (Finset.mem_univ (some s))
  refine ⟨I, δ, hδ, hδε, ?_⟩
  filter_upwards [eventually_all.mpr hRank,
    eventually_all.mpr (fun s => labCircle_eventually_weight (C s) hε)] with r hRank hWeight
  refine ⟨hWeight, ?_⟩
  intro M T hL R hRadius hDrive hRows
  obtain ⟨bank, hBank, _, _, hDisjoint, _⟩ := M.vacuumDialBank
  have hL' (i : Clock r) : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp bank i))) (w.freeΦ (modeP (clockAmp bank i))) i := by
    simpa only [clockAmp, hBank] using hL i
  have hZero (s : Preset) : ∀ j, v s j ∈ range (T.V 0) :=
    labSpareVacuumReset_pilotShift_mem_dialZero F a X b hx bank hDisjoint T hL' (y s)
  have hZeroRows (Q : Op x.H) (hQ : Q ∈ V) : Commute (projector (T.V 0)) Q := hRows Q hQ 0 0
  let _ : CompactSpace (PresetProfileIndex x I V) := presetProfileIndex_compact I hVc
  obtain ⟨B, D, hD, hStock, hProj, _, hHaar⟩ :=
    exists_sharp_stock_for_profiles M T a X b hx hL hδ hδ hRadius v hv hZero
      (presetHeadProfiles P I V v) (presetHeadProfiles_continuous P I V v)
      (presetHeadProfiles_mem_zeroClock P T I V v hZero hDrive hZeroRows)
  refine ⟨B, D, hD, hStock, hProj, hHaar, ?_⟩
  intro e
  let hw (s : Preset) := (hWeight s).2
  let hAligned (s : Preset) := ordinaryReset_pilotShift_mem_zero F e T (y s) (hZero s)
  let τ (s : Preset) := ordinaryPulseState F e T (C s) (hw s) s (hAligned s)
  refine ⟨τ, fun _ _ => rfl, ?_, ?_⟩
  · intro s
    exact ordinaryPulseState_prepared F e T hStock (C s) (hw s) s (hAligned s)
      ((hProj s).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hδε 2)))
  · intro d hd hBlock s
    apply circleCentreEstimates_aligned F e T (P s) B (hw s) s (hZero s) (hAligned s) d hd.1 V
    have hPrep : centreColumnError (unalignedPulseState F T (C s) (hw s) s (hZero s)).vec
        (fun j => startClock B (C s) s (v s j)) ≤ ENNReal.ofReal (tol s ^ 2) := by
      rw [unalignedPulseState_error F T (C s) (hw s) s (hZero s) hStock]
      exact (hProj s).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le (hδtol s) 2))
    have hOrth : OrthogonalFamily ℂ (fun _ => T.rem.E)
        (fun k : ScalarModel.Lab.Frequency r => T.V (occupiedClock (s, k) false)) := by
      intro k l hkl u v
      exact T.orthogonal _ _ (fun h => hkl (congrArg Prod.snd (occupiedClock_injective false h))) u v
    have hComm (Q : Op x.H) (hQ : Q ∈ V) (k : ScalarModel.Lab.Frequency r) :
        Commute Q (labUncompressedColumn (T.V 0) (fun l => T.V (occupiedClock (s, l) false)) k) :=
      (hRows Q hQ 0 (occupiedClock (s, k) false)).symm
    obtain ⟨hPre, hPost⟩ := hRank s B d hd.1 (hBlock s) (unalignedPulseState F T (C s) (hw s) s (hZero s))
      (unalignedPulseState_norm F T (C s) (hw s) s (hZero s)) hPrep T.rem (T.V 0)
      (fun k => T.V (occupiedClock (s, k) false)) hOrth hComm (hStock.ordinaryColumn s)
      (fun z => (hHaar ⟨s, z⟩).trans (hδtol s))
    exact ⟨hPre, hPost⟩

end QG.Scalar.Measurements.Laboratory
