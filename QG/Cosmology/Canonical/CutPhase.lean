import QG.Cosmology.Model.OrderedField

/-! Volume VI · One radial filter on the three fields. The local and represented axes use
the same terminal date, the same jet and the same ordinary centering. -/

noncomputable section
open MeasureTheory
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Canonical.DS
open ScalarModel ScalarModel.DS

structure PhaseProfile where
  low : ℝ → ℝ
  high : ℝ → ℝ
  cap : ℝ → ℝ
  smooth : Step 1 2 (1 - low) ∧ Step 1 2 high ∧ Step 1 2 (1 - cap)

def floorRadius (L : ℝ) := Real.exp (-Real.sqrt (m L))

namespace PhaseProfile

variable (b : PhaseProfile) (L : ℝ)

def lowAt (r : ℝ) := b.low (r / m L ^ 11)

def band (r : ℝ) := b.lowAt L r * b.high (r / floorRadius L)

theorem plateau {r : ℝ} (hL : 0 < L) (h : 2 * floorRadius L ≤ r) (k : r ≤ m L ^ 11) :
    b.band L r = 1 := by
  have hm := Real.log_pos (lt_add_of_lt_of_pos (Real.one_lt_exp_iff.mpr one_pos) hL)
  have hp : 0 < m L ^ 11 := pow_pos hm _
  have low := b.smooth.1.2.2.1 _ ((div_le_one hp).mpr k)
  have high := b.smooth.2.1.2.2.2 _ ((le_div_iff₀ (Real.exp_pos _)).mpr h)
  simp only [Pi.sub_apply, Pi.one_apply, sub_eq_zero] at low
  exact (congrArg₂ (· * ·) low.symm high).trans (one_mul 1)

theorem stop {r : ℝ} (hL : 0 < L) (h : r ≤ floorRadius L ∨ 2 * m L ^ 11 ≤ r) :
    b.band L r = 0 := by
  rcases h with h | h
  · exact mul_eq_zero_of_right _ (b.smooth.2.1.2.2.1 _ ((div_le_one (Real.exp_pos _)).mpr h))
  · have hm := Real.log_pos (lt_add_of_lt_of_pos (Real.one_lt_exp_iff.mpr one_pos) hL)
    have hp : 0 < m L ^ 11 := pow_pos hm _
    have lo := b.smooth.1.2.2.2 _ ((le_div_iff₀ hp).mpr h)
    simp only [Pi.sub_apply, Pi.one_apply] at lo
    exact mul_eq_zero_of_left (by unfold lowAt; linarith) _

/-- Full index contraction on the tensor with both derivative slots.
The scalar enters this density only through its three first derivatives. -/
def square (z : ScalarModel.DS.Jet) :=
  (∑ i, z (sc, some (i,none)) ^ 2) +
    ∑ i, ∑ j, ∑ d : Option (Axis × Option Axis), z (tt i j,d) ^ 2

def flip (z : ScalarModel.DS.Jet) : ScalarModel.DS.Jet := fun a => if a.1 = sc then -z a else z a

theorem square_flip (z : ScalarModel.DS.Jet) : square (flip z) = square z := by
  simp [square, flip, sc, tt]

theorem density_flip (z : ScalarModel.DS.Jet) : density (flip z) = density z := by
  have tensor (i j : Axis) : polynomial (flip z) (tt i j) = polynomial z (tt i j) := by
    funext y
    simp [polynomial, flip, sc, tt]
  have scalar : polynomial (flip z) sc = -polynomial z sc := by
    funext y
    simp only [polynomial, flip, ite_true, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      neg_div, ← neg_add]
  have metric (t : ℝ) : g (t • polynomial (flip z)) = g (t • polynomial z) := by
    funext y
    simp only [g, matrix, Pi.smul_apply, tensor]
  simp only [density, metric, tensor, scalar, partialD, fderiv_neg, neg_apply,
    mul_neg, neg_mul, neg_neg]

def clipped (z : ScalarModel.DS.Jet) :=
  b.cap (square z / (L ^ (0.49 : ℝ))^2) * density z

theorem even (z : ScalarModel.DS.Jet) : b.clipped L (flip z) = b.clipped L z := by
  rw [clipped, square_flip, density_flip, clipped]

theorem interior (z : ScalarModel.DS.Jet) (hL : 0 < L) (h : square z ≤ (L ^ (0.49 : ℝ))^2) :
    b.clipped L z = density z := by
  have eq := b.smooth.2.2.2.2.1 _ ((div_le_one (by positivity)).mpr h)
  simp only [Pi.sub_apply, Pi.one_apply, sub_eq_zero] at eq
  rw [clipped, ← eq, one_mul]

theorem exterior (z : ScalarModel.DS.Jet) (hL : 0 < L) (h : 2 * (L ^ (0.49 : ℝ))^2 ≤ square z) :
    b.clipped L z = 0 := by
  have eq := b.smooth.2.2.2.2.2 _ ((le_div_iff₀ (by positivity)).mpr h)
  simp only [Pi.sub_apply, Pi.one_apply] at eq
  rw [clipped, show b.cap _ = 0 from sub_eq_self.mp eq, zero_mul]

end PhaseProfile

variable {H : Hilbert} {L u s : ℝ} {F : Fock H 1} {e : ScalarModel.DS.Chart} {b : PhaseProfile}

structure Pulse (F : Fock H 1) (e : ScalarModel.DS.Chart) (b : PhaseProfile) (L u s : ℝ) where
  point : Space3 → ScalarModel.DS.Slot → Amp
  smooth : ∀ y i, Annular (point y i)
  response : ∀ f, Annular f →
    let h := freeFlight (s-u) (weightedAmp f fun k => b.band L ‖k‖)
    dualPair (framed e.f s h).1 (Q e s h) false ∧
    ∀ y, linear (point y) f = jet (Q e s h) y
  regular : ∀ f, Annular f →
    let h := freeFlight (s-u) (weightedAmp f fun k => b.band L ‖k‖)
    ∀ i (n : ℕ), ContDiff ℝ n (Q e s h i)
  ordinary : Space3 → Spectral H ScalarModel.DS.Jet
  ordinaryAxes : ∀ y, axes F.D (point y) (ordinary y)

def Pulse.center (p : Pulse F e b L u s) (y : Space3) (z : ScalarModel.DS.Jet) :=
  b.clipped L z - ∫ v, fderiv ℝ (b.clipped L) v z ∂(p.ordinary y).law F.o

def Pulse.update (p : Pulse F e b L u s) (U V : Rep H) (c : ℝ) : Prop :=
  Weyl U ∧ Weyl V ∧ ∃ Y : Space3 → Spectral H ScalarModel.DS.Jet, (∀ y, axes U (p.point y) (Y y)) ∧
    ∀ f, Annular f → ∃ A : Unitary H H,
      ScalarModel.DS.phase Y (fun y z => p.center y (z + linear (p.point y) f) - p.center y z) (c/L) A ∧
      ∀ v, V f v = U f (A v)

end QG.Canonical.DS
