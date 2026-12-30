import QG.Scalar.Measurements.Stations.Rays.StationCapForms
import QG.Scalar.Measurements.Stations.Rays.StationCutCurved
import QG.Scalar.Measurements.Stations.Rays.StationCapSkew
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

/-! The curved equatorial cut pairs with the derivative of its prescribed affine trace. -/

noncomputable section

open Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.cut_reading (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {W G : Profile} (Y : StationCapField C W) (T : StationCapField C G)
    (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 (C.P.realize hχ C.hz).B))
    (hs : Function.support G ⊆ ↑s) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    (hSplit : ∀ g : ModeIndex → ℝ, Function.support g ⊆ ↑s →
      ∑ j ∈ s, g j = (∑ j ∈ S, g j) +
        ∑ m ∈ P, ∑ i, g (seedMasterHighPair m.1.property m.2 i)) :
    (Y.cut S P).form (T.cut S P) =
      -2 * ∑ j ∈ s, ∫ t in (0:ℝ)..(C.P.realize hχ C.hz).B, G j t * deriv (W j) t := by
  let d := (C.P.realize hχ C.hz).B
  have hd : 0 < d := C.cone.length
  obtain ⟨F, hF, hRead, _, _⟩ := Y.trace
  let g (j : ModeIndex) := ∫ t in (0:ℝ)..d, G j t * deriv (W j) t
  have hg : Function.support g ⊆ ↑s := by
    intro j hj
    by_contra hjs
    have hZero : G j = 0 := Function.notMem_support.mp fun h => hjs (hs h)
    exact hj (by simp [g, hZero])
  have one (j : ModeIndex) :
      stationCapSkew (C.P.realize hχ C.hz).B (G j) (W j) = -2 * g j := by
    have hSupp := (flatCore_data hG j).2.2
    have hZero (t : ℝ) (ht : t ∉ Ioo 0 d) : G j t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht (hSupp h)
    exact stationCapSkew_parts hd (g := G j) (w := F j)
      (fun _ _ => (hG.2.1 j 1).contDiffAt) (hF j).1
      (hZero 0 (fun h => lt_irrefl _ h.1)) (hZero d (fun h => lt_irrefl _ h.2))
      (fun _ _ => rfl) (hRead j)
  change _ = -2 * ∑ j ∈ s, g j
  rw [R.cut_form hθ C Y T S P ho, Y.skew T S P ho, hSplit g hg]
  simp only [stationCapForm, one, mul_add, Finset.mul_sum]


end QG.Scalar.Measurements.Stations
