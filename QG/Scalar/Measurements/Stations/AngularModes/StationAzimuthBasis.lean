import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthMode
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpectrum
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthProject
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWindow

/-! Both signs of a fixed axial frequency in the given harmonic basis. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Rows of R give normalized real combinations of the original modes.
The frequencies are the nonnegative square roots of the spectrum of
the negative squared rotation generator. -/
structure StationAzimuthBasis (H : Harmonics) where
  R : ∀ l : ℕ, Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ
  w : ∀ l : ℕ, Fin (2*l+1) → ℝ
  rows : ∀ l, R l * (R l)ᵀ = 1
  cols : ∀ l, (R l)ᵀ * R l = 1
  nonneg : ∀ l i, 0 ≤ w l i
  square : ∀ l, R l * stationAzimuthGenerator H l * stationAzimuthGenerator H l =
    Matrix.diagonal (fun i => -(w l i)^2) * R l
  blocks : ∀ l i j, w l i ≠ w l j →
    (R l * stationAzimuthGenerator H l * (R l)ᵀ) i j = 0

theorem stationAzimuth_basis (H : Harmonics) : Nonempty (StationAzimuthBasis H) := by
  choose R w hR hR' hw hM hB using fun l =>
    stationAzimuth_spectrum (stationAzimuthGenerator H l) (stationAzimuth_generator H l).1
  exact ⟨⟨R,w,hR,hR',hw,hM,hB⟩⟩

/-- Frequency measured before division by the physical scale. -/
def stationAzimuthWindow {s : ℕ} (N : ℕ) (a : ℝ) (i : Fin s) : Set ℝ :=
  {w | w / N ∈ stationBandWindow a a i}

theorem stationAzimuthWindow_disjoint {s : ℕ} (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Pairwise fun i j : Fin s => Disjoint (stationAzimuthWindow N a i) (stationAzimuthWindow N a j) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (stationBandWindow_disjoint ha h) hx hy

namespace StationAzimuthBasis

variable {H : Harmonics} (B : StationAzimuthBasis H)

def project (S : Set ℝ) (l : ℕ) : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ :=
  stationAzimuthProject (B.R l) (B.w l) S

theorem orthogonal (S : Set ℝ) (l : ℕ) :
    let P := B.project S l
    Pᵀ = P ∧ P * P = P ∧ (∀ T, Disjoint S T → P * B.project T l = 0) ∧
      P * stationAzimuthGenerator H l = stationAzimuthGenerator H l * P := by
  obtain ⟨hS,hP,hT,_⟩ := stationAzimuth_project (B.R l) (B.w l) (B.rows l) (B.cols l) S
  exact ⟨hS,hP,hT,stationAzimuth_commute _ _ _ (B.cols l) (B.blocks l) S⟩

/-- A real coefficient list in the original physical mode indices. -/
def retain (S : Set ℝ) (f : ModeIndex → ℝ) (m : ModeIndex) : ℝ :=
  (B.project S m.degree).mulVec (fun j => f {m with component := j}) m.component

theorem retain_eq (S : Set ℝ) (f : ModeIndex → ℝ) :
    B.retain S (B.retain S f) = B.retain S f := by
  funext m
  let P := B.project S m.degree
  let z := fun j => f {m with component := j}
  change (P *ᵥ (P *ᵥ z)) m.component = (P *ᵥ z) m.component
  rw [mulVec_mulVec, show P * P = P from (B.orthogonal S m.degree).2.1]

theorem retain_disjoint {S T : Set ℝ} (h : Disjoint S T) (f : ModeIndex → ℝ) :
    B.retain S (B.retain T f) = 0 := by
  funext m
  let z := fun j => f {m with component := j}
  change (B.project S m.degree *ᵥ (B.project T m.degree *ᵥ z)) m.component = 0
  rw [mulVec_mulVec, (B.orthogonal S m.degree).2.2.1 T h, zero_mulVec]
  rfl

end StationAzimuthBasis
end QG.Scalar.Measurements.Stations
