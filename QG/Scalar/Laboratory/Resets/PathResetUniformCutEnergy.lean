import QG.Scalar.Laboratory.Resets.PathResetFixedHeadEnergy
import QG.Scalar.Laboratory.Resets.PathResetNestedOrdinaryCarrier
import QG.Scalar.Laboratory.Resets.PathResetReindexedRows

/-! One physical cutoff bound for all enlarged prefixes and reset angles. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Boson Recognition
open scoped InnerProductSpace
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

/-- A cut bound uniform in the scale whenever both kernel masses and the
head number bound have been fixed before the scale. -/
def pathResetUniformCutBound {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) (b : WhiteBasis) (m : ℕ) (p : Osc 4)
    (t G M N : ℝ) : ℝ :=
  let trace := ∑ i : Fin m, (cylinderEnergyGram b c.hbar i i).re
  let q := 1 + 36 * |t| * Real.sqrt N + 972 * t ^ 2 * N + ‖p - pathPacketVector R‖
  let d := G + 1
  144 * M * ‖p‖ ^ 2 + 4 * trace * ((m : ℝ) * ((d+1) * q) ^ 2) +
    36 * M * (d * q) ^ 2

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Keep the original field/memory head and change only the cutoff. The
two masses control the cubic phases, and the fixed angular graph bound
controls only the finitely many changed lowering rows. -/
theorem pathResetSandwichFinite_uniformCutEnergy {c : Constants} {l : Layout} {r L : ℝ}
    {H K Y : Hilbert} {m : ℕ} (S : Sectors H) (b : WhiteBasis)
    (F : Split (oscillatorSpace m) K H) (v : K.E)
    (hv : F.pair (coordinateVacuum m) v = S.vac)
    (hF : ∀ z : PhaseSpace m, F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (J : Split H pathMemory Y)
    (D : Split (oscillatorSpace m) pathMemory (oscillatorSpace (m+4)))
    (hDv : D.pair (coordinateVacuum m) (coordinateVacuum 4) = coordinateVacuum (m+4))
    (hDw : ∀ (q p : Coord m) (u v : Coord 4),
      D.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) *
        D.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (Q : Split (oscillatorSpace (m+4)) K Y)
    (hQ : ∀ a s u, Q.pair (D.pair a u) s = J.pair (F.pair a s) u)
    (ha : (S.fock c.hbar).energy.nonnegative)
    (he : ∀ j : ℕ, b j ∈ whiteWeightedDomain (whiteGraphWeight c.hbar))
    (A : Shear c) (hL : 0 < L) (t : ℝ) (R : Reset l r c)
    (p : Osc 4)
    (hp : Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) p)
    (U : (Paths.Slot → ℝ) → Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4)))
    {G M N : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hU : ∀ θ {x w}, Graph (numberOp one_pos (coordinateId (m+4)) 1) x w →
      ∃ z, Graph (numberOp one_pos (coordinateId (m+4)) 1) (U θ x) z ∧ ‖z‖ ≤ G * ‖w‖)
    (hMass : ∀ n : ℕ,
      let B (i a d : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
      (∑ i, ∑ j, cylinderEnergyGram b c.hbar i j *
        ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ)).re ≤ M ∧
          cubicCoefficientSq B ≤ N) :
    let C₀ := pathResetUniformCutBound R b m p t G M N
    0 ≤ C₀ ∧ ∀ (θ : Paths.Slot → ℝ) (e : ℝ), 0 ≤ e →
      ∀ᶠ n in atTop, (ev (pathResetSandwichFinite S A hL b m t J (pathLiftRotation Q (U θ))
        (J.pair S.vac (pathPacketVector R)) n)
        (J.left.pull ((S.fock c.hbar).energy.bounded (cost e)))).re ≤ C₀ := by
  intro C₀
  let trace := ∑ i : Fin m, (cylinderEnergyGram b c.hbar i i).re
  let q := 1 + 36 * |t| * Real.sqrt N + 972 * t ^ 2 * N + ‖p - pathPacketVector R‖
  let d := G + 1
  have hTrace : 0 ≤ trace := by
    apply Finset.sum_nonneg
    intro i _
    rw [cylinderEnergyGram_eq_whiteEnergy b c.quantum.le i i (he i.val) (he i.val)]
    let u := whiteEnergyMap c.hbar ⟨b i.val, he i.val⟩
    exact (sq_nonneg ‖u‖).trans_eq (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u)
  have hC₀ : 0 ≤ C₀ := by
    change 0 ≤ 144 * M * ‖p‖ ^ 2 + 4 * trace * ((m : ℝ) * ((d+1) * q) ^ 2) +
      36 * M * (d * q) ^ 2
    positivity
  refine ⟨hC₀, fun θ e he₀ => ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨L₀,F',v',hvNorm',hv',hF'⟩ := resetOrdinary_split S b (m+k)
  obtain ⟨P,hPv,hPw⟩ := joinWeyl_split_dims (m+k) 4
  obtain ⟨C,hCv,hCw⟩ := joinWeyl_split_dims (m+4) k
  obtain ⟨_,_,_,_,Q',_,_,hQ',_,hRotation⟩ :=
    pathReset_nestedOrdinaryCarrier S b F F' v v' hv hv' hF hF' J D hDv hDw P hPv hPw C hCv hCw Q hQ
  let U' := resetReindexedRotation C (U θ)
  have hRot : pathLiftRotation Q (U θ) = pathLiftRotation Q' U' := hRotation _
  rw [hRot]
  have hBounds := hMass (m+k)
  have hNumber :
      let B (i a d₀ : Fin (m+k)) := resetMask (comovingResetCoeff A hL b) m i.val a.val d₀.val
      1 + 36 * |t| * Real.sqrt (cubicCoefficientSq B) + 972 * t ^ 2 * cubicCoefficientSq B +
        ‖p - pathPacketVector R‖ ≤ q := by
    intro B
    have hsqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBounds.2) (show 0 ≤ 36 * |t| by positivity)
    have hcoeff := mul_le_mul_of_nonneg_left hBounds.2 (show 0 ≤ 972 * t ^ 2 by positivity)
    exact add_le_add (add_le_add (add_le_add (le_refl 1) hsqrt) hcoeff) (le_refl _)
  exact pathResetSandwichFinite_fixedHeadEnergy S b F' hF' v' hv' hvNorm' J P Q'
    hQ' hPv hPw ha (fun i => he i.val) A hL t R p hp U' (D := G+1) (show 0 ≤ G+1 by positivity)
    (fun {_ _} h => resetReindexedRotation_graph C hCv hCw (U θ) hG (hU θ) h)
    hM he₀ hBounds.1 hNumber

end QG.Scalar.Laboratory
