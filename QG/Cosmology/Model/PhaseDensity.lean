import QG.Cosmology.Model.PlanarGenerator

/-! Volume VI · Filtered configuration jets, vacuum-centred cubic density and ordered Gauss
nodes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

abbrev Slot := Component × Option (Axis × Option Axis)
abbrev Jet := Slot → ℝ

def jet (q : Row) (y : Space3) : Jet := fun i =>
  match i.2 with
  | none => q i.1 y
  | some (j,none) => partialD (q i.1) j y
  | some (j,some k) => partialD (partialD (q i.1) j) k y

def polynomial (v : Jet) : Row := fun b y =>
  v (b,none) + ∑ i, y i * (v (b,some (i,none)) +
    (∑ j, y j * v (b,some (i,some j))) / 2)

def density (v : Jet) : ℝ :=
  let q := polynomial v
  (-(∑ i, ∑ j, q (tt i j) 0 * partialD (q sc) i 0 * partialD (q sc) j 0)/2 -
    2 * iteratedDeriv 3 (fun t : ℝ => scalar3 (g (t • q)) 0) 0 / 6)

def nodes (L : ℝ) := ⌈K L⌉₊ * ⌈m L⌉₊
def nodeIndex (L : ℝ) (i j : ℕ) := i * ⌈m L⌉₊ + j
def edge (L u : ℝ) (i : ℕ) := date start + (u-date start)*i/⌈K L⌉₊

/-- Positive Gauss rule on [0,1]. The affine map carries the orientation. -/
structure Gauss (n : ℕ) where
  point : ℕ → ℝ
  weight : ℕ → ℝ
  path : StrictMonoOn point (Set.Iio n)
  inside : ∀ j < n, point j ∈ Set.Ioo 0 1
  positive : ∀ j < n, 0 < weight j
  exactness : ∀ d < 2*n, ∑ j ∈ Finset.range n, weight j * point j ^ d = 1 / ((d : ℝ)+1)

def panel (L u : ℝ) := (u - date start) / ⌈K L⌉₊

structure Quadrature (L u : ℝ) where
  base : Gauss ⌈m L⌉₊

variable {L u : ℝ}

def Quadrature.node (q : Quadrature L u) (k : ℕ) :=
  edge L u (k / ⌈m L⌉₊) + panel L u * q.base.point (k % ⌈m L⌉₊)

def Quadrature.wt (q : Quadrature L u) (k : ℕ) :=
  panel L u * q.base.weight (k % ⌈m L⌉₊)

def midpoint : Gauss 1 where
  point _ := 1/2
  weight _ := 1
  path := by
    intro i hi j hj hij
    change i < 1 at hi
    change j < 1 at hj
    omega
  inside := by intro i _; norm_num
  positive := by intro i _; norm_num
  exactness := by
    intro d hd
    interval_cases d <;> norm_num

theorem Quadrature.launch (q : Quadrature L (date start)) (k : ℕ) :
    q.node k = date start ∧ q.wt k = 0 := by
  simp [node, wt, edge, panel]

theorem orderPositive (hL : 0 < L) : 0 < ⌈m L⌉₊ := Nat.ceil_pos.mpr
  (Real.log_pos (lt_add_of_lt_of_pos (Real.one_lt_exp_iff.mpr one_pos) hL))

theorem Quadrature.oriented (q : Quadrature L u) (hL : 0 < L) (k : ℕ) :
    (u < date start → q.wt k < 0) ∧ (date start < u → 0 < q.wt k) := by
  have hK : 0 < (⌈K L⌉₊ : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL _))
  have hm := orderPositive hL
  have hp := q.base.positive _ (Nat.mod_lt k hm)
  exact ⟨fun h => mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr h) hK) hp,
    fun h => mul_pos (div_pos (sub_pos.mpr h) hK) hp⟩

theorem Quadrature.panelMass (q : Quadrature L u) (hL : 0 < L) (i : ℕ) :
    ∑ j ∈ Finset.range ⌈m L⌉₊, q.wt (nodeIndex L i j) = panel L u := by
  have hm := orderPositive hL
  have h := q.base.exactness 0 (by omega)
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, div_one] at h
  unfold wt
  rw [← Finset.mul_sum]
  have he : ∑ j ∈ Finset.range ⌈m L⌉₊, q.base.weight (nodeIndex L i j % ⌈m L⌉₊) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j hj
    rw [nodeIndex, Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  rw [he, mul_one]

variable {H : Hilbert}
abbrev Rep (H : Hilbert) := Amp → Unitary H H

def Weyl (U : Rep H) : Prop :=
  (∀ f g, Amplitude f → Amplitude g → ∀ v,
    U f (U g v) = cis (-(pairAmp f g).im) • U (f+g) v) ∧
  ∀ f g, L2Limit (atTop : Filter ℕ) f g → ∀ v, Tendsto (fun i => U (f i) v) atTop (𝓝 (U g v))

def axes (U : Rep H) (r : Slot → Amp) (Y : Spectral H Jet) :=
  ∀ i t v, U ((-t : ℝ) • r i) v = Y.bounded (fun z => cis (t * z i)) v

def linear (r : Slot → Amp) (f : Amp) : Jet := fun i => 2 * (pairAmp (r i) f).im

structure Pulse (F : Fock H 1) (e : Chart) (L s : ℝ) where
  band : ℝ → ℝ
  interiorBand : (∀ j : ℕ, ContDiff ℝ j band) ∧ IsCompact (tsupport band) ∧
    tsupport band ⊆ Set.Ioo 0 (K L ^ (0.5 : ℝ)/2) ∧ ∀ r ∈ Set.Icc 1 2, band r = 1
  point : Space3 → Slot → Amp
  smooth : ∀ y i, Annular (point y i)
  response : ∀ f, Annular f →
    let h := freeFlight (s - date start) (weightedAmp f fun k => band ‖k‖)
    dualPair (framed e.f s h).1 (Q e s h) false ∧
    ∀ y, linear (point y) f = jet (Q e s h) y
  ordinary : Space3 → Spectral H Jet
  ordinaryAxes : ∀ y, axes F.D (point y) (ordinary y)
  clip : Jet → ℝ
  cutoff : (∀ j : ℕ, ContDiff ℝ j clip) ∧ (∀ z, ‖z‖ ≤ L^(0.49:ℝ) → clip z = density z) ∧
    ∀ z, 2*L^(0.49:ℝ) ≤ ‖z‖ → clip z = 0

variable {s : ℝ} {F : Fock H 1} {e : Chart}

def Pulse.center (p : Pulse F e L s) (y : Space3) (z : Jet) :=
  p.clip z - ∫ v, fderiv ℝ p.clip v z ∂(p.ordinary y).law F.o

end DS

end QG.ScalarModel
