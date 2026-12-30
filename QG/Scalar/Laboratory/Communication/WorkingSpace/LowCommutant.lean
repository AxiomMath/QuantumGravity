import QG.Scalar.Laboratory.Communication.Apertures.BandLocal
import QG.Scalar.Laboratory.Communication.WorkingSpace.BlockUnits
import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! Physical ladder matrix units commute with displacements supported outside
all of their low axes. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply OccupationSeries
open private labGraph_map from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
open private matrixUnit_on_column from QG.Scalar.Laboratory.Communication.WorkingSpace.BlockUnits

variable {c : Constants} {x : Realized c} (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
  (hx : x.θ.boundary = σ.boundary S β) (w : Field x)

include hx

private theorem low_line_commutes {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfHigh : Fields.HighFieldSupport x f)
    (hgLow : ∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0) (t : ℝ) :
    Commute (unitaryOp (w.W f)) (unitaryOp (w.W (t • g))) := by
  have hfg := band_pair_zero (V := lowRegion x) hfHigh hgLow
  have hgf : pairAmp g f = 0 := by rw [← pair_conj, hfg, map_zero]
  have hPair : pairAmp f (t • g) = pairAmp (t • g) f := by
    change pairAmp f ((t : ℂ) • g) = pairAmp ((t : ℂ) • g) f
    rw [pair_smul_right, pair_smul_left, hfg, hgf, mul_zero, mul_zero]
  have ht := Fields.line_valid hg t
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := x.J.surjective u
  change w.W f (w.W (t • g) (x.J v)) = w.W (t • g) (w.W f (x.J v))
  simp only [Fields.field_action x σ S β hx w hf, Fields.field_action x σ S β hx w ht,
    σ.W_mul S β hf ht, σ.W_mul S β ht hf, real_phase hPair, real_phase hPair.symm, one_smul]
  rw [add_comm f (t • g)]

/-- The ordinary-coordinate pullback of a physical matrix unit for low-supported
axes commutes with every exterior displacement. -/
theorem low_matrixUnit_bandCommutes {ι : Type} [Fintype ι] {q p : ι → Amp} (h : Shift q p)
    (hq : ∀ i, ∀ᵐ k ∂volume, k ∉ lowRegion x → q i k = 0)
    (hp : ∀ i, ∀ᵐ k ∂volume, k ∉ lowRegion x → p i k = 0)
    (D : Columns x.H (ι → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (q i)) (w.Φ (p i)) i)
    (b a : ι → ℕ) : BandCommutes S (lowRegion x) (pullOp x.J (matrixUnit D b a)) := by
  classical
  intro f hf hfHigh v
  have hLadders (i : ι) : ladderAt D (w.W f) (w.Φ (q i)) (w.Φ (p i)) i := by
    intro n u
    have hqi := (h.1 i).1
    have hpi := (h.1 i).2
    exact ⟨labGraph_map (w.physical (q i) hqi) (unitaryOp (w.W f))
        (low_line_commutes σ S β hx w hf hqi hfHigh (hq i)) (hD i n u).1,
      labGraph_map (w.physical (p i) hpi) (unitaryOp (w.W f))
        (low_line_commutes σ S β hx w hf hpi hfHigh (hp i)) (hD i n u).2⟩
  obtain ⟨R, hR⟩ := QG.Scalar.Laboratory.labColumns_intertwine_of_ladders D D (w.W f) hD hLadders
  have hComm : Commute (matrixUnit D b a) (unitaryOp (w.W f)) := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D)
    rintro ⟨n, u⟩
    change matrixUnit D b a (w.W f (D.V n u)) = w.W f (matrixUnit D b a (D.V n u))
    rw [hR, matrixUnit_on_column, matrixUnit_on_column]
    by_cases hn : a = n
    · rw [ite_eq_left hn, ite_eq_left hn, hR]
    · rw [ite_eq_right hn, ite_eq_right hn, map_zero]
  apply x.J.injective
  change x.J (x.J.symm (matrixUnit D b a (x.J (S.displacement f v)))) =
    x.J (S.displacement f (x.J.symm (matrixUnit D b a (x.J v))))
  simp only [x.J.apply_symm_apply, ← Fields.high_field_action σ S β hx w hf hfHigh]
  exact DFunLike.congr_fun hComm.eq (x.J v)

end QG.Scalar.Measurements.Laboratory
