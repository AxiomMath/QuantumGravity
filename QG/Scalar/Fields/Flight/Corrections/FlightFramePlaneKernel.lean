import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMultiplier
import QG.Scalar.Geometry.Dirichlet.PerturbJet

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

def flightFramePlaneAux (n : Axis → ℝ) (a : AuxiliarySlot → ℝ) : DensityRates :=
  ratesOfJet (Sum.elim (fun _ => 0) (fun p => n p.2 * a p.1))

theorem flight_frame_plane_kernel (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3))
    (n : Axis → ℝ) (hn : n ≠ 0) (a : AuxiliarySlot → ℝ)
    (ha : ∀ b : AuxiliarySlot → ℝ,
      densityRatePair c H (flightFramePlaneAux n a) (flightFramePlaneAux n b) +
      densityRatePair c H (flightFramePlaneAux n b) (flightFramePlaneAux n a) = 0) :
    a = 0 := by
  let N := ∑ i, n i ^ 2
  have hN : 0 < N := by
    have hex : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun k _ => sq_nonneg (n k))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let form (u : ℝ) (v : Axis → ℝ) (s : ℝ) (w : Axis → ℝ) :=
    -2 * N * u * s / (c.gamma * ψ ^ 2) +
      2 * ψ ^ 4 * (N * (∑ j, v j * w j) +
        (∑ i, n i * v i) * (∑ j, n j * w j) / 3)
  have hFormSymm (u : ℝ) (v : Axis → ℝ) (s : ℝ) (w : Axis → ℝ) :
      form u v s w = form s w u v := by
    dsimp only [form]
    rw [show (∑ j, v j * w j) = ∑ j, w j * v j from
      Finset.sum_congr rfl (fun j _ => mul_comm (v j) (w j))]
    ring
  have hSeparate (u : ℝ) (v : Axis → ℝ) (h : ∀ s w, form u v s w = 0) :
      u = 0 ∧ v = 0 := by
    have hLapse : -2 * N * u / (c.gamma * ψ ^ 2) = 0 := by
      simpa [form] using h 1 0
    have hDenom : c.gamma * ψ ^ 2 ≠ 0 :=
      mul_ne_zero (gamma_pos c).ne' (pow_ne_zero _ hψ.ne')
    have hNum : -2 * N * u = 0 := by
      simpa only [zero_mul] using (div_eq_iff hDenom).mp hLapse
    have hu : u = 0 := (mul_eq_zero.mp hNum).resolve_left
      (mul_ne_zero (by norm_num) hN.ne')
    have hShift : 2 * ψ ^ 4 * (N * (∑ j, v j ^ 2) +
        (∑ j, n j * v j) ^ 2 / 3) = 0 := by
      simpa [form, pow_two] using h 0 v
    have hSum : N * (∑ j, v j ^ 2) + (∑ j, n j * v j) ^ 2 / 3 = 0 :=
      (mul_eq_zero.mp hShift).resolve_left (by positivity)
    have hSquare : 0 ≤ (∑ j, n j * v j) ^ 2 / 3 := by positivity
    have hNonneg : 0 ≤ N * (∑ j, v j ^ 2) :=
      mul_nonneg hN.le (Finset.sum_nonneg (fun j _ => sq_nonneg (v j)))
    have hProd : N * (∑ j, v j ^ 2) = 0 := by linarith
    have hZero := (mul_eq_zero.mp hProd).resolve_left hN.ne'
    refine ⟨hu, funext fun j => ?_⟩
    exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ Finset.univ) => sq_nonneg (v k))).mp hZero j (Finset.mem_univ j))
  let pureMult (s : ℝ) (w : Axis → ℝ) : AuxiliarySlot → ℝ
    | (false, _) => 0
    | (true, none) => s
    | (true, some i) => w i
  have hPure (s : ℝ) (w : Axis → ℝ) :
      flightFramePlaneAux n (pureMult s w) =
        ⟨0, 0, 0, 0, fun i => n i * s, fun i j => n i * w j⟩ := by
    simp [flightFramePlaneAux, ratesOfJet, pureMult]
    exact ⟨rfl, rfl, rfl⟩
  have hPair (b : AuxiliarySlot → ℝ) (s : ℝ) (w : Axis → ℝ) :
      densityRatePair c H (flightFramePlaneAux n b) (flightFramePlaneAux n (pureMult s w)) +
      densityRatePair c H (flightFramePlaneAux n (pureMult s w)) (flightFramePlaneAux n b) =
        form (b (false, none)) (fun i => b (false, some i)) s w := by
    rw [hPure]
    exact flight_frame_plane_multiplier c H hψ hH n
      (D := flightFramePlaneAux n b) (u := b (false, none)) (v := fun i => b (false, some i))
      (fun k i j => by simp [flightFramePlaneAux, ratesOfJet, mul_assoc])
      (fun _ _ => rfl) s w
  obtain ⟨hu, hv⟩ := hSeparate (a (false, none)) (fun i => a (false, some i))
    (fun s w => (hPair a s w).symm.trans (ha (pureMult s w)))
  have haPure : a = pureMult (a (true, none)) (fun i => a (true, some i)) := by
    funext b
    rcases b with ⟨(_ | _), (_ | i)⟩
    · exact hu
    · exact congrFun hv i
    · rfl
    · rfl
  let purePotential (u : ℝ) (v : Axis → ℝ) : AuxiliarySlot → ℝ
    | (false, none) => u
    | (false, some i) => v i
    | (true, _) => 0
  have hMult : ∀ u v, form (a (true, none)) (fun i => a (true, some i)) u v = 0 := by
    intro u v
    have he := hPair (purePotential u v) (a (true, none)) (fun i => a (true, some i))
    rw [← haPure] at he
    change _ = form u v (a (true, none)) (fun i => a (true, some i)) at he
    rw [hFormSymm] at he
    exact he.symm.trans ((add_comm _ _).trans (ha (purePotential u v)))
  obtain ⟨hs, hw⟩ := hSeparate (a (true, none)) (fun i => a (true, some i)) hMult
  rw [haPure]
  funext b
  rcases b with ⟨(_ | _), (_ | i)⟩
  · rfl
  · rfl
  · exact hs
  · exact congrFun hw i

end QG.Scalar.Fields
