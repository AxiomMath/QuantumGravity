import QG.Scalar.Laboratory.Resets.PathResetSandwichPowers
import QG.Scalar.Laboratory.Resets.PathResetNestedOrdinaryCarrier
import QG.Scalar.Laboratory.Resets.PathResetDyadicMass
import QG.Scalar.Laboratory.Resets.PathResetDyadicModes

/-! A uniform joint moment bound through the physical reset on every larger white prefix. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Witness Recognition
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical read is uniform in the cap, the enlarged field prefix
and the scale. Only the head, the shear, the packet and the moment order
are fixed. Both phases act on the same field. -/
theorem pathResetSandwichFinite_uniformPowers {c : Constants} {l : Layout} {r : ℝ}
    {H K Y : Hilbert} (S : Sectors H) (R : Reset l r c)
    (b₀ : WhiteBasis) (band : ℕ → ℤ)
    (hb : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i))
    (V : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (M : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ M] (hV : ∀ x, V x - x ∈ M)
    (hM : ∀ j : ℕ, M ≤ whiteWeightedDomain (fun p => (1 + ‖p‖)^j))
    (m : ℕ) (hhead : ∀ i < m, ∀ j : ℕ,
      Amplitude (weightAmp (labelWeight j) (Boson.frame (whiteBasisMove b₀ V) i)))
    (F : Split (oscillatorSpace m) K H) (v : K.E)
    (hv : F.pair (coordinateVacuum m) v = S.vac)
    (hF : ∀ z : PhaseSpace m, F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude (whiteBasisMove b₀ V) z)))
    (J : Split H pathMemory Y)
    (D : Split (oscillatorSpace m) pathMemory (oscillatorSpace (m+4)))
    (hDv : D.pair (coordinateVacuum m) (coordinateVacuum 4) = coordinateVacuum (m+4))
    (hDw : ∀ (q p : Coord m) (u v : Coord 4),
      D.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) *
        D.right.pull (unitaryOp (H := pathMemory) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (Q : Split (oscillatorSpace (m+4)) K Y)
    (hQ : ∀ a s u, Q.pair (D.pair a u) s = J.pair (F.pair a s) u)
    (t : ℝ) (U : Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4)))
    (hU : ∀ q : ℕ, ∃ G ≥ (0 : ℝ), ∀ {x y},
      Graph (numberOp one_pos (coordinateId (m+4)) q) x y →
        ∃ z, Graph (numberOp one_pos (coordinateId (m+4)) q) (U x) z ∧ ‖z‖ ≤ G * ‖y‖)
    (d : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L →
      ∀ k : ℕ, ∀ᶠ n in atTop,
        let y := pathResetSandwichFinite S A hL (whiteBasisMove b₀ V) m t J
          (pathLiftRotation Q U) (J.pair S.vac (pathPacketVector R)) n
        let E := S.jointEnergy c.hbar 1
        (ev y (J.left.pull (E.bounded (cost (k : ℝ) ∘
          fun a => (1 + max a 0) ^ (2 * (d : ℝ)))))).re ≤ B := by
  let b := whiteBasisMove b₀ V
  let w := oneDateDyadicAdditiveWeight band
  have hw (i : ℕ) : 1 ≤ w i := le_add_of_nonneg_right (by positivity)
  have mass := pathReset_comovingDyadicTensorMass (c := c) b₀ band hb V M hV hM m hhead
  obtain ⟨G, hG, hRotate⟩ := hU (3*(2*d+1)+1)
  obtain ⟨N, hN, hColumn⟩ := pathResetPowerColumn_bound R b m w hw t
    (show 0 < 2*d+1 by omega) mass U hG hRotate
  obtain ⟨C, hC, hSynthesis⟩ := pathReset_movedDyadicModeSynthesis b₀ band hb V M hV hM c.quantum.le d
  refine ⟨(1+C) * N^2, by positivity, ?_⟩
  intro A L hL hL₁ k
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨K', F', v', _, hv', hF'⟩ := resetOrdinary_split S b (m+j)
  obtain ⟨P, hPv, hPw⟩ := joinWeyl_split_dims (m+j) 4
  obtain ⟨T, hTv, hTw⟩ := joinWeyl_split_dims (m+4) j
  obtain ⟨_, _, _, _, Q', _, _, hQ', _, hRotation⟩ :=
    pathReset_nestedOrdinaryCarrier S b F F' v v' hv hv' hF hF' J D hDv hDw
      P hPv hPw T hTv hTw Q hQ
  have hRot : pathLiftRotation Q U = pathLiftRotation Q' (resetReindexedRotation T U) := hRotation U
  rw [hRot]
  obtain ⟨z, hz, hzNorm⟩ := hColumn A hL hL₁ j P hPv hPw T hTv hTw
  exact (pathResetSandwichFinite_powerRead S b F' hF' v' hv' J P Q' hQ' hPv hPw
    R A hL m t (resetReindexedRotation T U) w hw d hC (hSynthesis _) hz k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzNorm _) (by positivity))

end QG.Scalar.Laboratory
