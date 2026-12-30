import QG.Scalar.Laboratory.Dials.DialPacketExcite
import QG.Scalar.Laboratory.Dials.DialPacketMate

/-! Dense smooth packet supply for the installed ordinary and reflected dial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {r : ℕ} {w : Field x}

private theorem dialAnnular_mate {f : Amp} (hf : Annular f) : Annular (realMate f) := by
  obtain ⟨hvalid, hs, lo, hi, hlo, hlt, hb⟩ := hf
  refine ⟨mate_valid hvalid, fun i n => ?_, lo, hi, hlo, hlt, fun k hk => ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp ((hs i n).comp contDiff_neg)
  · have hz := hb (-k) (by simpa only [norm_neg] using hk)
    funext i
    simp [realMate, hz]

private theorem dialClockAmp_annular (B : Canonical.Timing.DialBank x r) (i : Clock r) :
    Annular (clockAmp B i) := by
  rcases i with ⟨⟨p, k⟩, b⟩
  cases b
  · exact (B.smooth p k).1
  · exact dialAnnular_mate (B.smooth p k).1

private theorem dialBoundary_sectors (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    visitSectors x = S := by
  exact congrArg (fun B : BoundaryData c x.H =>
    (⟨B.fock.wave, B.fock.valid, B.fock.inner, B.fock.full⟩ : Sectors x.H)) hx

set_option maxHeartbeats 1000000 in
/-- On the original physical sectors, the ordinary clock ladder family has
a common dense complex-linear finite-packet core. Excitation is in its exact
one-quantum columns, and the physical mate uses the reflected columns.
Its underlying space is exactly the pullback of the physical packet span. -/
theorem dialPacketCore_of_ladders_with_space (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (T : Columns x.H (Clock r → ℕ))
    (B : Canonical.Timing.DialBank x r)
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    ∃ P : DialPacketCore T B.f,
      P.space = (dialPhysicalPacketSpace x (clockAmp B)).comap (T.V 0).toLinearMap := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  let e := clockAmp B
  have hS := dialBoundary_sectors a S b hx
  have he : ∀ i, Annular (e i) := dialClockAmp_annular B
  have ho (i j : Clock r) : pairAmp (e i) (e j) =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := by
    have h := clockAmp_pair B i j
    by_cases hij : i = j <;> simpa [hij] using h
  have hQ (i : Clock r) : Stone (w.freeΦ (modeQ (e i)))
      (fun t => (visitSectors x).displacement (t • modeQ (e i))) := by
    rw [hS]
    exact Fields.field_ordinary x a S b hx w (amplitude_smul _ (he i).1)
  have hP (i : Clock r) : Stone (w.freeΦ (modeP (e i)))
      (fun t => (visitSectors x).displacement (t • modeP (e i))) := by
    rw [hS]
    exact Fields.field_ordinary x a S b hx w (amplitude_smul _ (he i).1)
  have hRange := dialLadder_zero_range (visitSectors x) T e (fun i => (he i).1) ho hQ hP hL
  let Z := dialPhysicalPacketSpace x e
  have hClosure := dialPhysicalPacketSpace_closure x e he ho
  let V := (T.V 0).toContinuousLinearMap
  let U := Z.comap (T.V 0).toLinearMap
  have hReconstruct {z : x.H.E} (hz : z ∈ Z) : V (V.adjoint z) = z := by
    have h := dialPhysicalPacketSpace_le x e hz
    change z ∈ (dialOrthogonalCoherentSpan (visitSectors x) e : Set x.H.E) at h
    rw [← hRange] at h
    obtain ⟨v, rfl⟩ := h
    exact congrArg V (Recognition.adjointIso (T.V 0) v)
  have hDense : Dense (U : Set T.rem.E) := by
    intro v
    have h : T.V 0 v ∈ closure (Z : Set x.H.E) := by
      change T.V 0 v ∈ ((dialPhysicalPacketSpace x e).topologicalClosure : Set x.H.E)
      rw [hClosure, ← hRange]
      exact Set.mem_range_self v
    have himage : V.adjoint '' (Z : Set x.H.E) ⊆ (U : Set T.rem.E) := by
      rintro _ ⟨z, hz, rfl⟩
      change V (V.adjoint z) ∈ Z
      rwa [hReconstruct hz]
    have hImg : V.adjoint (T.V 0 v) ∈ closure (V.adjoint '' (Z : Set x.H.E)) :=
      mem_closure_image V.adjoint.continuous.continuousAt h
    have hv := closure_mono himage hImg
    change V.adjoint (T.V 0 v) ∈ closure (U : Set T.rem.E) at hv
    rwa [Recognition.adjointIso (T.V 0) v] at hv
  refine ⟨⟨U, hDense, fun v hv => dialPhysicalPacketSpace_packet x e hv, ?_, ?_⟩, rfl⟩
  · intro i v hv
    let A : Op x.H := (T.V (occupiedClock i false)).toContinuousLinearMap.comp V.adjoint
    have hA : A (T.V 0 v) = T.V (occupiedClock i false) v := by
      change T.V (occupiedClock i false) (V.adjoint (T.V 0 v)) = _
      rw [Recognition.adjointIso (T.V 0) v]
    rw [← hA]
    apply dialPhysicalPacketSpace_excite e (B.smooth i.1 i.2).1.1 A _ _ hv
    intro z hz f hf
    have hz' : z ∈ Z := Submodule.subset_span hz
    have hh := dialLadder_coherent_raise (visitSectors x) T (he (i, false)).1 hf
      (hQ (i, false)) (hP (i, false)) (hL (i, false)) 0 (V.adjoint z)
    have hPair : ⟪A z, (visitSectors x).expVec f⟫_ℂ =
        pairAmp (B.f i.1 i.2) f * ⟪z, (visitSectors x).expVec f⟫_ℂ := by
      have hh' : ⟪A z, (visitSectors x).expVec f⟫_ℂ =
          pairAmp (B.f i.1 i.2) f * ⟪V (V.adjoint z), (visitSectors x).expVec f⟫_ℂ := by
        change ⟪T.V (occupiedClock i false) (V.adjoint z), (visitSectors x).expVec f⟫_ℂ =
          pairAmp (B.f i.1 i.2) f * ⟪T.V 0 (V.adjoint z), (visitSectors x).expVec f⟫_ℂ
        simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_mul,
          occupiedClock, e, clockAmp, Bool.false_eq_true, ite_false] using hh
      rwa [hReconstruct hz'] at hh'
    simpa only [map_mul, pair_conj, inner_conj_symm] using congrArg (starRingEnd ℂ) hPair
  · intro i v _
    exact dialLadder_physical_mate S a b hx T B hL i v

/-- The ladder family supplies a common dense smooth finite-packet core. -/
theorem dialPacketCore_of_ladders (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (T : Columns x.H (Clock r → ℕ))
    (B : Canonical.Timing.DialBank x r)
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    Nonempty (DialPacketCore T B.f) := by
  obtain ⟨P, _⟩ := dialPacketCore_of_ladders_with_space a S b hx T B hL
  exact ⟨P⟩

variable {ι : Type} {G : OscFrame w ι} {U : Ordinary G} {m : ℕ}
  {F : Canonical.Spares.Frame U m}

/-- The finite-packet core uses the same columns of any supplied ordinary
ladder witness for the installed dial modes. -/
theorem InstalledDialModes.packetCore_of_ladders (M : InstalledDialModes F r)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i) :
    Nonempty (DialPacketCore T M.f) := by
  obtain ⟨B, hB, _⟩ := M.vacuumDialBank
  have h : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i := by
    simpa only [clockAmp, hB] using hL
  rw [← hB]
  exact dialPacketCore_of_ladders a S b hx T B h

/-- One installed family supplies both the ordinary ladder graphs and the
dense finite-packet core on their common untouched factor. -/
theorem InstalledDialModes.exists_packetCore (M : InstalledDialModes F r)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    ∃ (T : Columns x.H (Clock r → ℕ)) (_ : DialPacketCore T M.f), ∀ i,
      let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i := by
  obtain ⟨T, hT⟩ := M.ordinaryColumns a S b hx
  obtain ⟨P⟩ := M.packetCore_of_ladders a S b hx T hT
  exact ⟨T, P, hT⟩

end QG.Scalar.Laboratory
