import QG.Scalar.Measurements.Stations.Pulses.StationMomentColumns

/-! The common occupation pattern and arbitrary entangled bare inputs. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares
open scoped InnerProductSpace Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {ι σ : Type} [Fintype ι] [Fintype σ] {H K : Hilbert}
    {V : (ι → ℕ) → K.E → H.E} {R : ι × Bool → Module.End ℂ H.E} {a : ℕ}

/-- A word selects either the vacuum or one of the two letters at
each site. The idle vectors need not be orthogonal. -/
def stationMomentBare (V : (ι → ℕ) → K.E → H.E) (a : ℕ)
    (b : σ → ι → Option Bit) (v : σ → K.E) : H.E :=
  ∑ t, stationMomentColumn V a (b t) (v t)

def stationMomentBase (a : ℕ) (q : ι → Option Bit) (i : ι) : List Bool → ℂ :=
  stationMomentEntry a (q i) (q i)

omit [Fintype ι] in
theorem stationMomentBase_two (ha : 14 ≤ a) (q b : ι → Option Bit)
    (hq : ∀ i, (q i).isSome = (b i).isSome) (i : ι) (s t : Bool) :
    stationMomentBase a q i [s,t] = stationMomentBase a b i [s,t] := by
  simp only [stationMomentBase, (stationMomentEntry_low ha _).2.2,
    stationMomentCov, hq]

theorem stationMomentColumnInner
    (hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (hR : StationMomentLadder V R) (ha : 14 ≤ a)
    (q b : ι → Option Bit) (hq : ∀ i, (q i).isSome = (b i).isSome) (v z : K.E) :
    ⟪stationMomentColumn V a q v, stationMomentColumn V a b z⟫_ℂ =
      if q = b then ⟪v,z⟫_ℂ else 0 := by
  have he := stationMomentColumns V hV R hR a q b v z []
  simp only [List.map_nil, List.reverse_nil, List.prod_nil, Module.End.one_apply,
    stationMomentAt, List.filterMap_nil] at he
  rw [he]
  by_cases h : q = b
  · subst b
    simp [fun i => (stationMomentEntry_low ha (q i)).1]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hz := stationMomentEntry_off ha (hq i) hi (l := []) (by simp)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul, ite_eq_right h]

theorem stationMomentBare_norm
    (hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (hR : StationMomentLadder V R) (ha : 14 ≤ a)
    (q : ι → Option Bit) (b : σ → ι → Option Bit)
    (hb : Function.Injective b) (hq : ∀ t i, (q i).isSome = (b t i).isSome)
    (v : σ → K.E) :
    ‖stationMomentBare V a b v‖^2 = ∑ t, ‖v t‖^2 := by
  have h (i j : σ) := stationMomentColumnInner hV hR ha (b i) (b j)
    (fun k => (hq i k).symm.trans (hq j k)) (v i) (v j)
  have he : ⟪stationMomentBare V a b v, stationMomentBare V a b v⟫_ℂ =
      ∑ t, ⟪v t,v t⟫_ℂ := by
    simp only [stationMomentBare, sum_inner, inner_sum, h, hb.eq_iff]
    simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), he, RCLike.re_to_complex, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm

end QG.Scalar.Measurements.Stations
