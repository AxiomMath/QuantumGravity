import QG.Scalar.Measurements.Stations.Pulses.StationPortAxes
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns
import QG.Scalar.Measurements.Stations.Readout.StationFieldStock

/-! The initial finite-slice port actions on product number stock. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags

open private stationFieldStock_axis from QG.Scalar.Measurements.Stations.Readout.StationFieldStock
open private stationPortAxes_bounded_apply stationPortAxes_ladder
  from QG.Scalar.Measurements.Stations.Pulses.StationPortAxes

set_option autoImplicit false

/-- The stock port stabilizes once its input occupation slice contains the stock vector. -/
theorem stationPortStock {H K I Y : Hilbert} {ι κ Key : Type} [Fintype ι]
    (J : Split H K Y) (C : Columns H (StationNumberLabel κ Key))
    (y : Key → Bool) (z : C.rem.E)
    (T : (ι → ℕ) → I.E → Y.E) (R : AxisIndex ι → Module.End ℂ Y.E)
    (hR : StationMomentLadder T R) (e : κ → ι) (he : Function.Injective e)
    (b : (ι → ℕ) → I.E → K.E) (hb : ∀ n j k, b (changeNumber n (e j) k) = b n)
    (hT : ∀ n a, T n a = J.pair (C.V (n ∘ e,y) z) (b n a)) (A : Finset κ) :
    StationPortAxes C J A (stationMomentCore T) R (LinearIsometryEquiv.refl ℂ _)
      (stationStockAxes (fun j : ↥A => e j.val)) := by
  intro v hv
  rintro ⟨j,s⟩
  let Q (cap : ℕ) := J.left.pull (stationColumnProjection C {l | l.1 j.val ≤ cap})
  let B (cap : ℕ) := J.left.pull (stationBoundedQuadrature C cap (j.val,s))
  change ∃ m, ∀ cap ≥ m, Q cap v = v ∧ B cap v =
    stationMomentAxis R ((stationStockAxes (fun k : ↥A => e k.val)).col (j,s)) v
  rw [stationFieldStock_axis]
  have hUpdate (n : ι → ℕ) (k : ℕ) :
      changeNumber n (e j.val) k ∘ e = changeNumber (n ∘ e) j.val k := by
    funext i
    by_cases hi : i = j.val
    · subst i
      simp [changeNumber]
    · have hij : e i ≠ e j.val := fun h => hi (he h)
      simp [changeNumber, hi, hij]
  have hColumn (n : ι → ℕ) (a : I.E) (cap : ℕ) (hcap : n (e j.val) ≤ cap) :
      Q cap (T n a) = T n a ∧ B cap (T n a) = R (e j.val,s) (T n a) := by
    constructor
    · dsimp only [Q]
      rw [hT n a, J.first, stationColumnProjection_apply]
      rw [ite_eq_left (show (n ∘ e,y) ∈ {l : StationNumberLabel κ Key | l.1 j.val ≤ cap}
        from hcap)]
    · calc
        _ = pairWith J (b n a) (stationBoundedQuadrature C cap (j.val,s) (C.V (n ∘ e,y) z)) := by
          dsimp only [B]
          rw [hT n a, J.first]
          rfl
        _ = _ := by
          rw [stationPortAxes_bounded_apply C j.val s (n ∘ e) y z hcap, stationPortAxes_ladder,
            hR (e j.val) s n a]
          simp only [map_add, map_smul, hT, hb, hUpdate, Function.comp_apply]
          rfl
  change v ∈ Submodule.span ℂ (Set.range (fun p : (ι → ℕ) × I.E => T p.1 p.2)) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨n,a⟩,rfl⟩ := hv
    exact ⟨n (e j.val), fun cap hcap => hColumn n a cap hcap⟩
  | zero =>
    exact ⟨0, fun _ _ => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨m,hm⟩ := hv
    obtain ⟨n,hn⟩ := hw
    refine ⟨max m n, fun cap hcap => ?_⟩
    obtain ⟨hv₁,hv₂⟩ := hm cap ((le_max_left _ _).trans hcap)
    obtain ⟨hw₁,hw₂⟩ := hn cap ((le_max_right _ _).trans hcap)
    simp only [map_add, hv₁, hv₂, hw₁, hw₂, and_self]
  | smul t v _ hv =>
    obtain ⟨m,hm⟩ := hv
    refine ⟨m, fun cap hcap => ?_⟩
    obtain ⟨hv₁,hv₂⟩ := hm cap hcap
    simp only [map_smul, hv₁, hv₂, and_self]

end QG.Scalar.Measurements.Stations
