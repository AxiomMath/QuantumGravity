import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightJointGuideOccupation
import QG.Canonical.BlackHoles.OldExchange
import Mathlib.MeasureTheory.Integral.Pi

/-! Occupied rows of the original old and fresh guide split. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.OldExchange

private theorem freshSectorPair_congr {I : Set ℕ} {n : ℕ}
    {f f' g g' : QG.Canonical.OldExchange.Sector n → ℂ}
    (hf : f =ᵐ[momenta I n] f') (hg : g =ᵐ[momenta I n] g') :
    sectorPair I f g = sectorPair I f' g' := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with p hp hq
  rw [hp, hq]

private theorem freshGuide_ext {H : Hilbert} {I : Set ℕ} (A : GuideFock H I) {v w : H.E}
    (hw : ∀ n, A.wave n v =ᵐ[momenta I n] A.wave n w) : v = w := by
  apply ext_inner_left ℂ
  intro z
  exact ((A.inner z v).congr_fun fun n => freshSectorPair_congr EventuallyEq.rfl (hw n).symm).unique
    (A.inner z w)

private def freshSingleSector {n : ℕ} (f : QG.Canonical.OldExchange.Sector n → ℂ) (m : ℕ) :
    QG.Canonical.OldExchange.Sector m → ℂ :=
  if h : n = m then h ▸ f else 0

private theorem exists_freshSingleSector {H : Hilbert} {I : Set ℕ} (A : GuideFock H I)
    {n : ℕ} {f : QG.Canonical.OldExchange.Sector n → ℂ}
    (hf : QG.Canonical.OldExchange.symmetric I f) :
    ∃ v, ∀ m, A.wave m v =ᵐ[momenta I m] freshSingleSector f m := by
  apply A.full
  · intro m
    by_cases hm : n = m
    · subst m
      simpa [freshSingleSector] using hf
    · rw [freshSingleSector, dite_eq_right hm]
      exact ⟨MemLp.zero', fun _ => ae_of_all _ fun _ => rfl⟩
  · apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    have h : n ≠ m := fun he => hm (Finset.mem_singleton.mpr he.symm)
    simp [freshSingleSector, h, sectorPair]

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

def freshGuideLineDegree (j : ℕ) {n : ℕ} (p : QG.Canonical.OldExchange.Sector n) : ℕ :=
  (Finset.univ.filter fun i => (p i).1 = j).card

def FlightGuideWord.degree (w : FlightGuideWord t) (u : t.Port) : ℕ :=
  (w u).1 + (w u).2

def FlightGuideWord.totalDegree (w : FlightGuideWord t) : ℕ :=
  ∑ u, w.degree u

/-- One finite-sector wave for a labelled joint occupation, with the
support and norm measured in the original fresh guide coordinates. -/
structure FlightFreshGuideWave (A : Guides U oldModes oldCount) (w : FlightGuideWord t) where
  wave : QG.Canonical.OldExchange.Sector w.totalDegree → ℂ
  symmetric : QG.Canonical.OldExchange.symmetric (range A.freshLine) wave
  lineSupport : ∀ u, ∀ᵐ p ∂momenta (range A.freshLine) w.totalDegree,
    freshGuideLineDegree (A.freshLine u) p ≠ w.degree u → wave p = 0

namespace FlightFreshGuideWave

variable {A : Guides U oldModes oldCount} {w : FlightGuideWord t}
variable (B : FlightFreshGuideWave A w)

/-- Reconstruct this sector in the original fresh Fock carrier. -/
def fresh : A.fresh.E :=
  (exists_freshSingleSector A.freshFock B.symmetric).choose

theorem fresh_wave :
    A.freshFock.wave w.totalDegree B.fresh =ᵐ[momenta (range A.freshLine) w.totalDegree] B.wave := by
  simpa [fresh, freshSingleSector] using
    (exists_freshSingleSector A.freshFock B.symmetric).choose_spec w.totalDegree

theorem fresh_wave_off (m : ℕ) (hm : m ≠ w.totalDegree) :
    A.freshFock.wave m B.fresh =ᵐ[momenta (range A.freshLine) m] 0 := by
  simpa only [fresh, freshSingleSector, dite_eq_right hm.symm] using
    (exists_freshSingleSector A.freshFock B.symmetric).choose_spec m

theorem fresh_norm_sq :
    ‖B.fresh‖ ^ 2 = (sectorPair (range A.freshLine) B.wave B.wave).re := by
  calc
    _ = Complex.re ⟪B.fresh,B.fresh⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := ?_
  rw [← (A.freshFock.inner B.fresh B.fresh).tsum_eq, tsum_eq_single w.totalDegree,
    freshSectorPair_congr B.fresh_wave B.fresh_wave]
  intro m hm
  rw [freshSectorPair_congr (B.fresh_wave_off m hm) (B.fresh_wave_off m hm)]
  simp [sectorPair]

theorem fresh_population (u : t.Port) (S : Set ℝ) (hS : MeasurableSet S) :
    (A.freshFock.lineNumber (A.freshLine u)).P S B.fresh =
      if (w.degree u : ℝ) ∈ S then B.fresh else 0 := by
  apply freshGuide_ext A.freshFock
  intro m
  have hc := A.freshFock.lineCount (A.freshLine u) S hS m B.fresh
  by_cases hm : m = w.totalDegree
  · subst m
    filter_upwards [hc, B.fresh_wave, B.lineSupport u] with p hp hw hcut
    rw [hp, hw]
    by_cases he : freshGuideLineDegree (A.freshLine u) p = w.degree u
    · change (if (freshGuideLineDegree (A.freshLine u) p : ℝ) ∈ S then B.wave p else 0) = _
      rw [he]
      split_ifs <;> simp only [hw, map_zero, Pi.zero_apply]
    · rw [hcut he]
      split_ifs <;> simp only [hw, hcut he, map_zero, Pi.zero_apply]
  · filter_upwards [hc, B.fresh_wave_off m hm] with p hp hw
    rw [hp, hw]
    split_ifs <;> simp only [hw, map_zero, Pi.zero_apply]

/-- An exact sector multiplier identifies the actual free retiming on the
fresh tensor factor. The scalar keeps the carrier phase in the comparison. -/
theorem fresh_retime (B' : FlightFreshGuideWave A w) (s : ℝ) (phase : ℂ)
    (hphase : B'.wave =ᵐ[momenta (range A.freshLine) w.totalDegree]
      fun p => phase * (forward 1 s (energy p) * B.wave p)) :
    B'.fresh = phase • A.freshFock.price.bounded (forward 1 s) B.fresh := by
  apply freshGuide_ext A.freshFock
  intro m
  rw [map_smul]
  have hf := A.freshFock.free s m B.fresh
  by_cases hm : m = w.totalDegree
  · subst m
    filter_upwards [B'.fresh_wave, B.fresh_wave, hphase, hf] with p hw' hw ht hp
    rw [Pi.smul_apply, hw', ht, hp, hw, smul_eq_mul]
  · filter_upwards [B'.fresh_wave_off m hm, B.fresh_wave_off m hm, hf] with p hw' hw hp
    rw [Pi.smul_apply, hw', hp, hw, Pi.zero_apply, mul_zero, smul_zero]

/-- Keep the very same supplied old guide vector on every occupied row. -/
def physical (old : A.old.E) : U.guides.E :=
  A.split.pair old B.fresh

theorem physical_population (old : A.old.E) (u : t.Port) (S : Set ℝ) (hS : MeasurableSet S) :
    (U.number u).P S (B.physical old) = if (w.degree u : ℝ) ∈ S then B.physical old else 0 := by
  rw [A.freshPopulation u S hS, physical, A.split.second, B.fresh_population u S hS]
  split_ifs
  · rfl
  · apply norm_eq_zero.mp
    rw [pairNorm, norm_zero, mul_zero]

/-- Every original port Weyl acts on the reconstructed fresh factor only. -/
theorem physical_displacement (old : A.old.E) (u : t.Port) (f : Wave) (hf : MemLp f 2 volume) :
    U.modes u f (B.physical old) =
      A.split.pair old (A.freshFock.displace (insertLine (A.freshLine u) f) B.fresh) := by
  change unitaryOp (U.modes u f) (B.physical old) = _
  rw [A.freshAction u f hf, physical, A.split.second]
  rfl

end FlightFreshGuideWave

end QG.Scalar.Records
