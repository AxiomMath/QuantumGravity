import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnExtension
import QG.Scalar.Laboratory.Communication.WorkingSpace.InstalledPulse
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulsePrice

/-! The two exact installed pulse presentations on one physical low
occupation decomposition with the given dilated axes. -/

noncomputable section
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Means Step Frequency)
open AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ} {U : StockBand A j ε}
  {F : Canonical.Spares.Frame U.D m}
  {M : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
  {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}

/-- The same physical low ladders give the pulse after the adjoint read
on the vacuum and inside the incoming packet. -/
theorem BandReader.exists_physicalBlock (hT : BandReader x S j T) (P : Frame U F order)
    (H : Circle U.D M ε y g t) (σ : Shear c) (β : WhiteBasis)
    (hx : x.θ.boundary = σ.boundary S β) (hJ : x.J S.vac = x.o)
    {q p : Low ι m U.r → Amp} {f : Amp}
    (hq : Sum.elim P.q (modeQ ∘ P.clock) = dilate (physicalS j) ∘ q)
    (hp : Sum.elim P.p (modeP ∘ P.clock) = dilate (physicalS j) ∘ p)
    (hf : (∑ l, (-y l (-1)) • P.p (.inl l)) = dilate (physicalS j) f) :
    ∃ D : Columns x.H (Low ι m U.r → ℕ),
      Shift (dilate (physicalS j) ∘ q) (dilate (physicalS j) ∘ p) ∧
      (∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.Φ (dilate (physicalS j) (q i))) (w.Φ (dilate (physicalS j) (p i))) i) ∧
      ∀ (e : ℕ ≃ Occupations ι m U.r) (hw : 0 < H.weight U.r) (s : Preset),
        let a (k : Frequency U.r) : Low ι m U.r → ℕ := Sum.elim 0 (QG.Scalar.Laboratory.occupiedClock (s, k) false)
        let z (k : Frequency U.r) := H.initial k / (H.weight U.r : ℂ)
        let W := w.W (dilate (physicalS j) f)
        (physicalState e P H hw s).vec = zeroExtendColumn e
          (pulseColumn D a z W (x.J (T.adjoint ((packet_vector_memLp U.E j S.vac).toLp _)))) ∧
        (physicalState e P H hw s).vec = zeroExtendColumn e
          (fun b => x.J (T.adjoint ((packet_vector_memLp U.E j
            (x.J.symm (pulseColumn D a z W x.o b))).toLp _))) := by
  obtain ⟨D, hD, _⟩ := installed_low_matrixUnits_exists σ S β hx P
  have hShift : Shift (dilate (physicalS j) ∘ q) (dilate (physicalS j) ∘ p) := by
    rw [← hq, ← hp]
    exact P.skew
  have hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (dilate (physicalS j) (q i))) (w.Φ (dilate (physicalS j) (p i))) i := by
    simpa only [hq, hp, Function.comp_apply] using hD
  refine ⟨D, hShift, hL, ?_⟩
  intro e hw s
  constructor
  · funext i
    simpa only [zeroExtendColumn, pulseColumn, hf] using
      hT.installed_physicalState_matrixUnits P σ β hx hJ D hD e H hw s i
  · funext i
    simpa only [zeroExtendColumn, pulseColumn, hf] using
      hT.installed_physicalState_insert P σ β hx hJ D hD e H hw s i

end QG.Scalar.Measurements.Laboratory
