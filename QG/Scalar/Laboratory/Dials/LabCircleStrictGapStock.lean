import QG.Scalar.Laboratory.Dials.DialPreparedPair
import QG.Scalar.Laboratory.Dials.DialStrictGapClosure
import QG.Scalar.Laboratory.Dials.LabCircleCappedStock
import QG.Scalar.Laboratory.Dials.LabDialSpectator

/-! Select the installed dial stock from sharp cuts on its original physical inputs. -/

noncomputable section

open AddCircle MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply QG.Scalar.Microscopic

open private dialBoundary_sectors dialClockAmp_annular from QG.Scalar.Laboratory.Dials.DialPacketCore
open private dialInstalled_zero_range from QG.Scalar.Laboratory.Dials.LabDialSpectator

local instance : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

/-- The cap-constrained packet core on the residual factor has exactly the
original capped packet image under the installed zero-clock column. -/
private theorem dialCappedSpace_image
    (P : DialPacketCore T f) (e : Clock r → Amp)
    (hP : P.space = (dialPhysicalPacketSpace x e).comap (T.V 0).toLinearMap)
    (hRange : range (T.V 0) = (dialOrthogonalCoherentSpan (visitSectors x) e : Set x.H.E))
    (D : ℝ) :
    T.V 0 '' (P.cappedSpace D : Set T.rem.E) = (dialCappedPhysicalPacketSpace x e D : Set x.H.E) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, sub_eq_zero.mpr (P.cappedSpace_energy_fixed D hu)⟩
    have hCore := P.cappedSpace_le D hu
    rw [hP] at hCore
    exact hCore
  · intro hv
    have hZero : v ∈ range (T.V 0) := by
      rw [hRange]
      exact dialPhysicalPacketSpace_le x e hv.1
    obtain ⟨u, rfl⟩ := hZero
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · rw [hP]
      exact hv.1
    · exact sub_eq_zero.mp hv.2

variable {w : Field x} {ι : Type} [Fintype ι] {G : OscFrame w ι} {O : Ordinary G}
  {m : ℕ} {F : Canonical.Spares.Frame O m}

omit [Fintype ι] in
/-- One installed bank at (D) prepares both physical zero-clock
presentations and approximates every member of the compact family in the
original probability Haar norm when all the original inputs lie below (d<D). -/
theorem InstalledDialModes.exists_bank_prepared_for_profiles_with_columns_of_strictGap
    (M : InstalledDialModes F r) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {d D : ℝ} (hGap : d < D)
    (u : Bool → ℕ → x.H.E) (hu : ∀ bit, HasSum (fun j => ‖u bit j‖ ^ 2) 1)
    (hU : ∀ bit j, u bit j ∈ range (T.V 0) ∧ x.F.energy.P (Iic d) (u bit j) = u bit j)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hF : ∀ z t, profiles z t ∈ range (T.V 0) ∧
      x.F.energy.P (Iic d) (profiles z t) = profiles z t)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (P : DialPacketCore T M.f) (B : Canonical.Timing.DialBank x r), B.f = M.f ∧ B.Q ≠ 0 ∧
      (∀ v, B.Q v ∈ T.V 0 '' (P.cappedSpace D : Set T.rem.E)) ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      (∀ bit, (∑' j, ENNReal.ofReal (‖u bit j - B.Q (u bit j)‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      (∀ z, let g := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖g - B.Q.compLp g‖ ≤ η) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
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
  have hClosure (v : x.H.E) (hZero : v ∈ range (T.V 0))
      (hCut : x.F.energy.P (Iic d) v = v) :
      v ∈ closure (T.V 0 '' (P.cappedSpace D : Set T.rem.E)) := by
    rw [hImage]
    rw [hRange] at hZero
    exact dialCappedPhysicalPacketSpace_closure_of_strictGap x (clockAmp bank)
      (dialClockAmp_annular bank) hGap v hZero hCut
  let v (bit : Bool) (j : ℕ) := zeroClockCoordinate T (u bit j)
  have hOriginal bit j : T.V 0 (v bit j) = u bit j :=
    zeroClockCoordinate_reconstruct T (hU bit j).1
  have hv (bit : Bool) : HasSum (fun j => ‖v bit j‖ ^ 2) 1 :=
    (hu bit).congr_fun fun j => by rw [← (T.V 0).norm_map (v bit j), hOriginal]
  have hV bit j : v bit j ∈ closure (P.cappedSpace D : Set T.rem.E) := by
    apply (P.mem_closure_cappedSpace_iff D (v bit j)).mpr
    rw [hOriginal]
    exact hClosure _ (hU bit j).1 (hU bit j).2
  obtain ⟨B, hB, hNonzero, hStock, hCap, hPrep, hProfile, hColumn⟩ :=
    P.exists_bank_prepared_for_profiles_with_columns_at_cap D M.smooth M.distinct v hv hV
      profiles hProfiles (fun z t => hClosure _ (hF z t).1 (hF z t).2) hε hη
  exact ⟨P, B, hB, hNonzero, hStock, hCap, by simpa only [hOriginal] using hPrep, hProfile, hColumn⟩

end QG.Scalar.Laboratory
