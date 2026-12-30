import QG.Scalar.Scattering.LateTime.Groups.LateLiftSum
import QG.Scalar.Scattering.LateTime.Groups.LateSlotEstimate

/-! Spin-summed quantitative estimates at the exact lower-clock cut. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass

open private LowerClockSlotBound lowerClock_slotBound_of_absolute
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotGenerator from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private lowerClock_bandSlotBounds from QG.Scalar.Scattering.LowerClock.LowerClockBandSlots

variable {c : Constants} {x : Realized c} {m l n : ℕ}

/-- A common angular bound for the ordered entries at one spectator count. -/
structure LateLift (p : Packets x) (K : KernelRS (2+m) (2+l)) (B : ℝ) (n : ℕ) where
  price : ℝ
  nonneg : 0 ≤ price
  slot : ∀ i j, LowerClockSlotBound p (lowerClock_cutKernel (gateActiveCap c B n) K)
    n i j price

/-- One upper energy threshold for all occupations, valences and bands,
with summable angular prices at each fixed count. -/
theorem late_lifts (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ m l n : ℕ,
      ∃ H : ∀ b, LateLift p (ActiveBands.block d A c b (2+m) (2+l)) B n,
        Summable (fun b => (H b).price) := by
  obtain ⟨E,hE,h⟩ := lowerClock_bandSlotBounds p A d hA hS hrows
  refine ⟨E,hE,fun B hB m l n => ?_⟩
  obtain ⟨C,hC,hpos,hK⟩ := h (gateActiveCap c B n)
    ⟨gateActiveCap_pos hB.1 n,(gateActiveCap_le n).trans hB.2⟩ m l n
  exact ⟨fun b => ⟨C b,hpos b,fun i j =>
    lowerClock_slotBound_of_absolute p _ n i j (hK b i j)⟩,hC⟩

namespace LateLift

variable {p : Packets x} {K : KernelRS (2+m) (2+l)} {B : ℝ}
  (H : LateLift p K B n) (ϑ : Cutoff) (w : ℝ) (L : ℕ)

def active : Op x.H :=
  lateLiftSum B L (fun a i j => lowerClock_slotGenerator p
    (lowerClock_cutKernel (gateActiveCap c B n) K) ϑ w a i j (H.slot i j))

def principal (t : ℝ) : Op x.H :=
  lateLiftSum B L (fun a i j => lateSlot p
    (lowerClock_cutKernel (gateActiveCap c B n) K) ϑ w a i j (H.slot i j) t)

/-- Jets for the incoming wave and the *actual* angular output.
They may have different bounds, in particular different band weights. -/
def Jets (u : x.H.E) (D F : ℝ) : Prop :=
  let U := LowerClock.cut x B L u
  (∀ a, LateRadialJets ϑ m n (activeSpectatorRestHalfDensity ϑ m n U a) D) ∧
  ∀ a i j, LateRadialJets ϑ l n (lateAngularColumn p
    (lowerClock_cutKernel (gateActiveCap c B n) K) ϑ a i j (H.slot i j) U) F

theorem compare (hw : WidthValid (some w)) {t N : ℝ} (hN : 1 ≤ N)
    (ht : N^3 ≤ |t/c.hbar|) (u : x.H.E) {D F : ℝ} (h : H.Jets ϑ L u D F) :
    ‖delayFreeConjugate x (H.active ϑ w L) t u - H.principal ϑ w L t u‖ ≤
      lateSpinCost (2+m) (2+l) n * ((F + H.price*D) / (4*N)) := by
  apply lateLiftSum_compare
  intro a i j
  exact lateSlot_compare p _ ϑ a i j (H.slot i j) H.nonneg hw hN ht _ (h.1 a) (h.2 a i j)

end LateLift

end QG.Scalar.Scattering
