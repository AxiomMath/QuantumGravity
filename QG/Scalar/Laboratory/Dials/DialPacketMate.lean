import QG.Scalar.Laboratory.Dials.DialPacketAllocation

/-! Reflection of the installed ordinary one-quantum columns. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply
open QG.Scalar.Microscopic
open private visitRemainderSubmodule from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {x : Realized c} {r : ℕ} {w : Field x}

private def dialReflection (i : Clock r) : Clock r := (i.1, !i.2)

private theorem dialRemainder_mate (S : Sectors x.H) (B : Canonical.Timing.DialBank x r) {v : x.H.E}
    (hv : v ∈ dialOrthogonalCoherentSpan S (clockAmp B)) :
    S.mate v ∈ dialOrthogonalCoherentSpan S (clockAmp B) := by
  let Z := dialOrthogonalCoherentSpan S (clockAmp B)
  have hClosed : IsClosed (Z : Set x.H.E) := Submodule.isClosed_topologicalClosure _
  let P := Z.comap S.mateEquiv.toLinearEquiv.toLinearMap
  have hPClosed : IsClosed (P : Set x.H.E) := hClosed.preimage S.mate_continuous
  have hMode (i : Clock r) : clockAmp B (dialReflection i) = realMate (clockAmp B i) := by
    rcases i with ⟨i, b⟩
    cases b
    · simp [clockAmp, dialReflection]
    · simpa [clockAmp, dialReflection] using (mate_involutive (B.f i.1 i.2)).symm
  have hSpan : Submodule.span ℂ
      (Set.range (fun g : RemainderAmplitude (clockAmp B) => S.expVec g.val.val)) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change S.mate (S.expVec g.val.val) ∈ Z
    rw [S.onMate _ g.val.property]
    let z : RemainderAmplitude (clockAmp B) :=
      ⟨⟨realMate g.val.val, mate_valid g.val.property⟩, fun i => by
        rw [← mate_involutive (clockAmp B i), ← hMode, mate_pair, g.property, map_zero]⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self z))
  exact closure_minimal hSpan hPClosed hv

private theorem dial_one_coherent (S : Sectors x.H) (T : Columns x.H (Clock r → ℕ))
    (B : Canonical.Timing.DialBank x r) (i : Preset × Frequency r) (reflected : Bool)
    (hQ : Stone (w.freeΦ (modeQ (clockAmp B (i, reflected))))
      (fun t => S.displacement (t • modeQ (clockAmp B (i, reflected)))))
    (hP : Stone (w.freeΦ (modeP (clockAmp B (i, reflected))))
      (fun t => S.displacement (t • modeP (clockAmp B (i, reflected)))))
    (hL : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B (i, reflected))))
      (w.freeΦ (modeP (clockAmp B (i, reflected)))) (i, reflected))
    {g : Amp} (hg : Amplitude g) (v : T.rem.E) :
    ⟪T.V (occupiedClock i reflected) v, S.expVec g⟫_ℂ =
      pairAmp (clockAmp B (i, reflected)) g * ⟪T.V 0 v, S.expVec g⟫_ℂ := by
  simpa [occupiedClock] using
    dialLadder_coherent_raise S T (clockAmp_valid B (i, reflected)).1 hg hQ hP hL 0 v

/-- Momentum reflection takes the one-quantum column into the reflected column
and applies the same physical mate to its zero-clock vector. -/
theorem dialLadder_mate (S : Sectors x.H) (T : Columns x.H (Clock r → ℕ))
    (B : Canonical.Timing.DialBank x r)
    (hQ : ∀ i, Stone (w.freeΦ (modeQ (clockAmp B i)))
      (fun t => S.displacement (t • modeQ (clockAmp B i))))
    (hP : ∀ i, Stone (w.freeΦ (modeP (clockAmp B i)))
      (fun t => S.displacement (t • modeP (clockAmp B i))))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (i : Preset × Frequency r) (v : T.rem.E) :
    ∃ u : T.rem.E, T.V 0 u = S.mate (T.V 0 v) ∧
      T.V (occupiedClock i true) u = S.mate (T.V (occupiedClock i false) v) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  have hr := dialLadder_zero_range S T (clockAmp B) (fun i => (clockAmp_valid B i).1)
    (fun i j => by
      have h := clockAmp_pair B i j
      by_cases hij : i = j <;> simpa [hij] using h) hQ hP hL
  have hv : S.mate (T.V 0 v) ∈ Set.range (T.V 0) := by
    rw [hr]
    apply dialRemainder_mate S B
    exact Eq.mp (congrArg (fun A : Set x.H.E => T.V 0 v ∈ A) hr) (Set.mem_range_self v)
  obtain ⟨u, hu⟩ := hv
  refine ⟨u, hu, ?_⟩
  have ht : Total (fun f : {f : Amp // Amplitude f} => S.expVec f.val) := by
    rw [totalSpan, show Set.range (fun f : {f : Amp // Amplitude f} => S.expVec f.val) =
      S.expVec '' {f | Amplitude f} from by
      ext v
      exact ⟨fun ⟨f, hv⟩ => ⟨f.val, f.property, hv⟩, fun ⟨f, hf, hv⟩ => ⟨⟨f, hf⟩, hv⟩⟩]
    exact S.expVec_total
  have hInner (y : x.H.E) {g : Amp} (hg : Amplitude g) :
      ⟪S.mate y, S.expVec g⟫_ℂ = conj ⟪y, S.expVec (realMate g)⟫_ℂ := by
    have h := S.anti y (S.mate (S.expVec g))
    rwa [S.mate_sq, S.onMate g hg] at h
  apply eqByTotal ht
  rintro ⟨g, hg⟩
  have hreflect : conj (pairAmp (clockAmp B (i, false)) (realMate g)) =
      pairAmp (clockAmp B (i, true)) g := by
    rw [← mate_pair, mate_involutive]
    rfl
  have h :
      ⟪T.V (occupiedClock i true) u, S.expVec g⟫_ℂ =
        ⟪S.mate (T.V (occupiedClock i false) v), S.expVec g⟫_ℂ := by
    rw [dial_one_coherent S T B i true (hQ _) (hP _) (hL _) hg,
      hu, hInner _ hg, hInner _ hg,
      dial_one_coherent S T B i false (hQ _) (hP _) (hL _) (mate_valid hg),
      map_mul, hreflect]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h

/-- The physical reflected column belongs to the range needed by the
finite stock slice. -/
theorem dialLadder_physical_mate (S : Sectors x.H) (a : Shear c) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (T : Columns x.H (Clock r → ℕ))
    (B : Canonical.Timing.DialBank x r)
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (i : Preset × Frequency r) (v : T.rem.E) :
    x.θ.boundary.symmetry.mate (T.V (occupiedClock i false) v) ∈
      Set.range (T.V (occupiedClock i true)) := by
  obtain ⟨u, _, h⟩ := dialLadder_mate S T B
    (fun i => Fields.field_ordinary x a S b hx w (amplitude_smul _ (clockAmp_valid B i).1))
    (fun i => Fields.field_ordinary x a S b hx w (amplitude_smul _ (clockAmp_valid B i).1)) hL i v
  rw [hx]
  exact ⟨u, h⟩

end QG.Scalar.Laboratory
