import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMatrix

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

def flightFrameOffInverse (c : Constants) (ψ : ℝ) (n : Axis → ℝ)
    (g : Option Axis → ℝ) : Option Axis → ℝ :=
  let N := ∑ i, n i ^ 2
  fun j => match j with
    | none => -(c.gamma * ψ^2 * g none) / (2*N)
    | some i => (g (some i) - n i * (∑ k, n k * g (some k)) / (4*N)) / (2*ψ^4*N)

def flightFramePlaneSolve (c : Constants) (H : DensityValues) (ψ : ℝ) (n : Axis → ℝ)
    (g : AuxiliarySlot → ℝ) : AuxiliarySlot → ℝ :=
  let M := flightFramePlaneMatrix c H n
  let u := flightFrameOffInverse c ψ n (fun j => g (true,j))
  let a := fun j : AuxiliarySlot => if j.1 then (0:ℝ) else u j.2
  let v := flightFrameOffInverse c ψ n (fun j => g (false,j) - (M.mulVec a) (false,j))
  fun j => if j.1 then v j.2 else u j.2

theorem flight_frame_plane_solve (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ) (hn : n ≠ 0)
    (g : AuxiliarySlot → ℝ) :
    (flightFramePlaneMatrix c H n)⁻¹.mulVec g = flightFramePlaneSolve c H ψ n g := by
  let M := flightFramePlaneMatrix c H n
  let N := ∑ i, n i ^ 2
  have hN : 0 < N := by
    have hex : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun k _ => sq_nonneg (n k))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let B (u : Option Axis → ℝ) (j : Option Axis) : ℝ :=
    match j with
    | none => -2 * N * u none / (c.gamma * ψ ^ 2)
    | some i => 2 * ψ ^ 4 * (N * u (some i) + (∑ k, n k * u (some k)) * n i / 3)
  have hOff (q : Option Axis → ℝ) (j : Option Axis) :
      B (flightFrameOffInverse c ψ n q) j = q j := by
    let u := flightFrameOffInverse c ψ n q
    let S := ∑ k, n k * q (some k)
    let D := 2 * ψ ^ 4 * N
    have hD : D ≠ 0 := by dsimp only [D]; positivity
    have hU (i : Axis) : u (some i) = (q (some i) - n i * S / (4 * N)) / D := rfl
    have hTerm (i : Axis) :
        n i * u (some i) = (n i * q (some i) - n i ^ 2 * (S / (4 * N))) / D := by
      rw [hU]
      ring
    have hSum : (∑ k, n k * u (some k)) = 3 * S / (4 * D) := by
      simp only [hTerm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change (S - N * (S / (4 * N))) / D = _
      field_simp [hN.ne', hD]
      ring
    cases j with
    | none =>
      change -2 * N * (-(c.gamma * ψ ^ 2 * q none) / (2 * N)) / (c.gamma * ψ ^ 2) = _
      field_simp [hN.ne', hψ.ne', (gamma_pos c).ne']
    | some i =>
      change 2 * ψ ^ 4 * (N * u (some i) + (∑ k, n k * u (some k)) * n i / 3) = _
      rw [hU, hSum]
      dsimp only [D]
      field_simp [hN.ne', hψ.ne']
      ring
  let mult (z : Option Axis → ℝ) (j : AuxiliarySlot) : ℝ :=
    if j.1 then z j.2 else 0
  let pair (a b : AuxiliarySlot → ℝ) :=
    densityRatePair c H (flightFramePlaneAux n a) (flightFramePlaneAux n b) +
      densityRatePair c H (flightFramePlaneAux n b) (flightFramePlaneAux n a)
  let form (u z : Option Axis → ℝ) :=
    -2 * N * u none * z none / (c.gamma * ψ ^ 2) +
      2 * ψ ^ 4 * (N * (∑ k, u (some k) * z (some k)) +
        (∑ k, n k * u (some k)) * (∑ k, n k * z (some k)) / 3)
  have hSymm (a b : AuxiliarySlot → ℝ) : pair a b = pair b a := add_comm _ _
  have hFormSymm (u z : Option Axis → ℝ) : form u z = form z u := by
    dsimp only [form]
    rw [show (∑ k, u (some k) * z (some k)) = ∑ k, z (some k) * u (some k) from
      Finset.sum_congr rfl (fun k _ => mul_comm _ _)]
    ring
  have hPure (z : Option Axis → ℝ) :
      flightFramePlaneAux n (mult z) =
        ⟨0, 0, 0, 0, fun i => n i * z none, fun i j => n i * z (some j)⟩ := by
    simp [flightFramePlaneAux, ratesOfJet, mult]
    exact ⟨rfl, rfl, rfl⟩
  have hMixed (a : AuxiliarySlot → ℝ) (z : Option Axis → ℝ) :
      pair a (mult z) = form (fun j => a (false, j)) z := by
    dsimp only [pair]
    rw [hPure]
    exact flight_frame_plane_multiplier c H hψ hH n
      (D := flightFramePlaneAux n a) (u := a (false, none)) (v := fun i => a (false, some i))
      (fun k i j => by simp [flightFramePlaneAux, ratesOfJet, mul_assoc])
      (fun _ _ => rfl) (z none) (fun i => z (some i))
  have hFormBasis (u : Option Axis → ℝ) (j : Option Axis) :
      form u (Pi.single j 1) = B u j := by
    cases j with
    | none => simp [form, B]
    | some i => simp [form, B, Pi.single_apply, mul_ite]
  have hTest (a : AuxiliarySlot → ℝ) (i : AuxiliarySlot) :
      pair a (Pi.single i 1) = (M.mulVec a) i := by
    have h := (flight_frame_plane_matrix c H n a (Pi.single i 1)).symm
    change pair a (Pi.single i 1) =
      ∑ j, (M.mulVec a) j * (Pi.single i 1 : AuxiliarySlot → ℝ) j at h
    simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h
  have hTrueBasis (j : Option Axis) : mult (Pi.single j 1) = Pi.single (true, j) 1 := by
    funext i
    rcases i with ⟨(_ | _), k⟩ <;> simp [mult, Pi.single_apply]
  have hFalseBasis (j : Option Axis) :
      (fun k => (Pi.single (false, j) 1 : AuxiliarySlot → ℝ) (false, k)) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply]
  have hTrue (a : AuxiliarySlot → ℝ) (j : Option Axis) :
      (M.mulVec a) (true, j) = B (fun k => a (false, k)) j := by
    calc
      _ = pair a (Pi.single (true, j) 1) := (hTest a (true, j)).symm
      _ = pair a (mult (Pi.single j 1)) := congrArg (pair a) (hTrueBasis j).symm
      _ = form (fun k => a (false, k)) (Pi.single j 1) := hMixed a _
      _ = _ := hFormBasis (fun k => a (false, k)) j
  have hFalse (z : Option Axis → ℝ) (j : Option Axis) :
      (M.mulVec (mult z)) (false, j) = B z j := by
    rw [← hTest, hSymm, hMixed, hFalseBasis, hFormSymm, hFormBasis]
  let u := flightFrameOffInverse c ψ n (fun j => g (true, j))
  let a (j : AuxiliarySlot) : ℝ := if j.1 then 0 else u j.2
  let r (j : Option Axis) := g (false, j) - (M.mulVec a) (false, j)
  let v := flightFrameOffInverse c ψ n r
  let b := mult v
  have hPot : (fun j => (a + b) (false, j)) = u := by
    funext j
    simp [a, b, mult]
  have hVec : M.mulVec (a + b) = g := by
    funext i
    rcases i with ⟨(_ | _), j⟩
    · change (M.mulVec (a + mult v)) (false, j) = _
      rw [Matrix.mulVec_add, Pi.add_apply, hFalse]
      change (M.mulVec a) (false, j) + B (flightFrameOffInverse c ψ n r) j = _
      rw [hOff]
      dsimp only [r]
      ring
    · rw [hTrue, hPot]
      exact hOff _ _
  have hSolve : a + b = flightFramePlaneSolve c H ψ n g := by
    funext i
    rcases i with ⟨(_ | _), j⟩ <;> simp [flightFramePlaneSolve, M, a, b, r, u, v, mult]
  have hDet : IsUnit M.det := flight_frame_plane_nonsingular c H hψ hH n hn
  have h := congrArg (M⁻¹.mulVec) hVec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec] at h
  exact h.symm.trans hSolve

end QG.Scalar.Fields
