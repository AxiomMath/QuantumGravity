import QG.Cosmology.Model.LaunchParity

/-! Volume VI · The full-plane phase uses a difference. The inverse uses the ordinary local
word. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {H : Hilbert} {F : Fock H 1} {e : Chart} {L s : ℝ}

def meshPoint (n : ℕ) (j : Axis → Fin (2*n^2)) : Space3 :=
  WithLp.toLp 2 fun i => ((j i).val : ℝ)/n - n

def phase (Y : Space3 → Spectral H Jet) (f : Space3 → Jet → ℝ) (c : ℝ) (A : Unitary H H) :=
  (∀ y z B D, MeasurableSet B → MeasurableSet D → Commute ((Y y).P B) ((Y z).P D)) ∧
  ∀ v : H.E, Tendsto (fun n : ℕ =>
    (Finset.univ : Finset (Axis → Fin (2*n^2))).toList.foldl (fun w j =>
      let y := meshPoint n j
      (Y y).bounded (fun z => cis (c * f y z / (n:ℝ)^3)) w) v) atTop (𝓝 (A v))

def Pulse.update (p : Pulse F e L s) (U V : Rep H) (c : ℝ) : Prop :=
  Weyl U ∧ Weyl V ∧ ∃ Y : Space3 → Spectral H Jet, (∀ y, axes U (p.point y) (Y y)) ∧
    ∀ f, Annular f → ∃ A : Unitary H H,
      phase Y (fun y z => p.center y (z + linear (p.point y) f) - p.center y z) (c/L) A ∧
      ∀ v, V f v = U f (A v)

structure Order (F : Fock H 1) (p : Plane) (L u : ℝ) (E : Early p L) where
  rule : Quadrature L u
  c : ℕ → ℝ
  weight : ∀ i < nodes L, c i = rule.wt i * E.factor (rule.node i) / (1-rule.node i)^2
  pulse : ∀ i, Pulse F p.e L (rule.node i)
  U : ℕ → Rep H
  first : U 0 = F.D
  evolve : ∀ i < nodes L, (pulse i).update (U i) (U (i+1)) (c i)
  window : ℝ → ℝ
  smooth : Step 1 2 (1 - window)
  localU : Finset Space3 → ℕ → Unitary H H
  whole : ∀ C i, i < nodes L →
    phase (pulse i).ordinary (fun y z => rho L window C y * (pulse i).center y z)
      (c i/L) (localU C i)

variable {p : Plane} {u : ℝ} {E : Early p L}

theorem Order.launch (R : Order F p L (date start) E) {i : ℕ} (h : i < nodes L) :
    R.c i = 0 := by
  rw [R.weight i h, (R.rule.launch i).2, zero_mul, zero_div]

def Order.reverse (R : Order F p L u E) (C : Finset Space3) (v : H.E) :=
  (List.range (nodes L)).foldl (fun w i => (R.localU C i).symm w) v

def noAction (U : Unitary H H) := ∀ v, U v = v

structure Mark (G : Generator F p L) (E : Early p L) (J : ReserveParity F G.loc) (t : ℝ) where
  π : Rep H
  highShear : Rep H
  inverse : Unitary H H
  ordered : a t ≤ p.e.f.early → ∃ R : Order F p L (date t) E,
    π = R.U (nodes L) ∧ (∀ v, HasSum
      (fun z => G.loc.flags.proj z (R.reverse (sites L z) v)) (inverse v))
  later : p.e.f.early < a t → π = F.D ∧ noAction inverse
  startMark : t = start → π = F.D ∧ noAction inverse
  V : Amp → Amp
  rotation : labelUnitary V ∧ ∀ f, Amplitude f →
    V f - f =ᵐ[volume] scalarBand (reserve L) (V f - f)
  late : Unitary H H
  guard : a t ≤ p.e.f.early → noAction late
  middle : Unitary H H
  fitted : Unitary H H
  high : 1/1024 ≤ |t| → noAction fitted

variable {G : Generator F p L} {J : ReserveParity F G.loc} {t : ℝ}

/-- The rightmost parity calibration acts first, before site registration. -/
def Mark.A (R : Mark G E J t) : Unitary H H :=
  (((((J.turn t).trans (G.loc.product t)).trans R.inverse).trans
    R.late.symm).trans R.middle).trans R.fitted

def Mark.W (R : Mark G E J t) (f : Amp) : Unitary H H :=
  ((R.A.symm.trans (R.highShear (R.V f))).trans (R.π (R.V f))).trans R.A

end DS

end QG.ScalarModel
