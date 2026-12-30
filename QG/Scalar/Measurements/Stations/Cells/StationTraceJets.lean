import QG.Scalar.Measurements.Stations.Cells.StationCellRadialJets
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJetGraph
import QG.Scalar.Measurements.Stations.Cells.StationCellTraceEnergy

/-! Recover the power of N in the joined null trace at all angular orders. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 750000

/-- The jets in a single mode, read at physical conformal radius X(s)
for every affine coordinate s in the closed layer. -/
structure StationCellFaceJets (I : Band) (X : ℝ → ℝ) (V : ℕ → ℝ → ℝ)
    (d : ℕ) (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ) : Prop where
  regular : ∀ j ≤ d, ContDiff ℝ ∞ (F j) ∧ tsupport (F j) ⊆ Ioo (X I.A) (X I.B)
  trace : ∀ s ∈ Icc I.A I.B, F 0 (X s) = f s
  wave : ∀ j < d, ∀ x, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
    stationCellForce V F j x

/-- The mass on the right is the squared angular read, summed over
both mates of every radial row. No angular truncation has been made. -/
structure StationTraceJets (I : Band) (X : ℝ → ℝ) (C : StationCellCore) (p : StationCellPoint)
    (d N : ℕ) (H : ℝ) (A : Fin (d+1) → ℕ → ℝ) (mass : ModeIndex → ℝ)
    (Y : Profile) (F : ℕ → Profile) : Prop where
  face : ∀ m, StationCellFaceJets I X (C.potential p (angular m)) d (Y m) (fun j => F j m)
  integral : ∀ m, ∀ j : Fin (d+1), ∀ l,
    Integrable (fun x => (iteratedDeriv l (F j.val m) x)^2) ∧
    (∫ x, (iteratedDeriv l (F j.val m) x)^2) ≤
      H/N * (A j l * (N:ℝ)^(j.val+l) * (1+(m.degree:ℝ)/N)^(2*j.val))^2 * mass m

variable {I : Band} {X : ℝ → ℝ} {C : StationCellCore} {p : StationCellPoint}
  {d N : ℕ} {H : ℝ} {A : Fin (d+1) → ℕ → ℝ} {Y : Profile} {F : ℕ → Profile}

theorem StationTraceJets.zero {mass : ModeIndex → ℝ}
    (h : StationTraceJets I X C p d N H A mass Y F) {m : ModeIndex}
    (hm : mass m = 0) (j : Fin (d+1)) : F j.val m = 0 := by
  obtain ⟨hi,hle⟩ := h.integral m j 0
  rw [iteratedDeriv_zero] at hi hle
  rw [hm,mul_zero] at hle
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp
    (le_antisymm hle (integral_nonneg fun _ => sq_nonneg _))
  have hz : F j.val m =ᵐ[volume] 0 := by
    filter_upwards [he] with x hx
    exact sq_eq_zero_iff.mp hx
  exact Measure.eq_of_ae_eq hz ((h.face m).regular j.val (Nat.le_of_lt_succ j.isLt)).1.continuous
    continuous_const

/-- Constants are fixed by the radial bounds and the angular moments. -/
def stationTraceConstant (H : ℝ) (A : Fin (d+1) → ℕ → ℝ) (W : ℕ → ℝ)
    (j : Fin (d+1)) (l q : ℕ) : ℝ :=
  H * (A j l)^2 * (2^(2*(2*j.val+q)) * (1+W (2*j.val+q)))

variable {O : Fin 5 → Disk} {a : ℕ} {Z : ∀ i, StationAngularCutoff (O i) a}
  {l L u D K ε : ℝ} {W : ℕ → ℝ} {k : Scale N}
  {M : StationAngularMenu Z l L u D K W ε k} {P : Layout k} {v : P.Ports → Bool → ℝ}

theorem StationTraceJets.graph
    (h : StationTraceJets I X C p d N H A (M.menu.modeMass P v) Y F)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region) (hH : 0 ≤ H)
    (j : Fin (d+1)) (n q : ℕ) :
    let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) *
      ∫ x, (iteratedDeriv n (F j.val m) x)^2
    Summable f ∧ (∑' m, f m) ≤ stationTraceConstant H A W j n q *
      ((N:ℝ)^(2*(j.val+n+q))/N) * ∑ i, ∑ s, (v i s)^2 :=
  M.jet_graph hO P v j.val n q hH (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun m => (h.integral m j n).2)

/-- The root of the differentiated trace energy has order
N^(j+q+1/2) on the unit coefficient sphere. -/
theorem StationTraceJets.energy
    (h : StationTraceJets I X C p d N H A (M.menu.modeMass P v) Y F)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region) (hH : 0 ≤ H)
    (j : Fin (d+1)) (q : ℕ) :
    let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * stationCellTraceEnergy (F j.val) m
    Summable f ∧ (∑' m, f m) ≤
      (stationTraceConstant H A W j 0 (q+1) + stationTraceConstant H A W j 1 q) *
        (N:ℝ)^(2*(j.val+q)+1) * ∑ i, ∑ s, (v i s)^2 :=
  stationCellTraceEnergy_bound (F j.val) j.val q (Nat.cast_pos.mpr M.grid.scale)
    (fun m n => (h.integral m j n).1) (h.graph hO hH j 0 (q+1)) (h.graph hO hH j 1 q)

end QG.Scalar.Measurements.Stations
