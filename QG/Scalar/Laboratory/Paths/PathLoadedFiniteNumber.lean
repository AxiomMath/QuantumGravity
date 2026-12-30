
import QG.Scalar.Laboratory.Paths.PathLoadedPhaseNumber
import QG.Scalar.Laboratory.Paths.PathLoadedNumberCap
import QG.Scalar.Laboratory.Resets.PathResetGraphBudget
import QG.Scalar.Laboratory.Resets.ResetOrdinaryNesting

/-! The exact path load in the finite comoving oscillator prefix. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness
open private resetP resetP_shift from QG.Scalar.Laboratory.Resets.PathResetFrame
open private resetPlane_join_left from QG.Scalar.Laboratory.Resets.ResetOrdinaryNesting
open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

private theorem momentumCubic_commute {n : ℕ} (p : Coord n)
    (B : CoordinateCubic n) (t : ℝ) (u : Osc n) :
    coordinateCubicMultiplier B t (weylCoord 1 0 p u) =
      weylCoord 1 0 p (coordinateCubicMultiplier B t u) := by
  apply Lp.ext
  filter_upwards [coordinateCubicMultiplier_apply_ae B t (weylCoord 1 0 p u),
    coordinateCubicMultiplier_apply_ae B t u,
    weylCoord_apply 1 (0 : Coord n) p u,
    weylCoord_apply 1 (0 : Coord n) p (coordinateCubicMultiplier B t u)] with x h₁ h₂ h₃ h₄
  simp only [smul_zero, sub_zero, div_one] at h₃ h₄
  rw [h₁, h₄, h₃, h₂]
  ring

variable {c : Constants} {l : Layout} {r L : ℝ}

private def pathOrdinaryMomentum (b : WhiteBasis) (m : ℕ) (i : Path) : Coord m :=
  (resetPlanePoint b m (amplitude c.hbar (jointLoad l r i))).snd

private theorem pathLoadAmplitude_momentum (b : WhiteBasis) (m : ℕ)
    (hp : ∀ j : Paths.Slot, resetMomentum (amplitude c.hbar (legLoad l r j)) ∈
      Submodule.span ℝ (b '' Set.Iio m)) (i : Path) :
    resetPlaneAmplitude b (WithLp.toLp 2 ((0 : Coord m),
      L • pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i)) =ᵐ[volume]
      amplitude c.hbar (L • jointLoad l r i) := by
  let a := amplitude c.hbar (jointLoad l r i)
  have hlegs : a = resetP (c := c) (l := l) (r := r) (false, i.1) + resetP (c := c) (l := l) (r := r) (true, i.2) := by
    have h : jointLoad l r i = legLoad l r (false, i.1) + legLoad l r (true, i.2) := by
      simp [jointLoad, legLoad, momentumPulse]
    exact (congrArg (amplitude c.hbar) h).trans (amplitude_add_label _ _ _)
  have hValid (j : Paths.Slot) : Amplitude (resetP (c := c) (l := l) (r := r) j) :=
    amplitude_valid c.quantum _
  have ha : Amplitude a := amplitude_valid c.quantum _
  have hq : shift a = 0 := by rw [hlegs, shift_add (hValid _) (hValid _), resetP_shift, resetP_shift, add_zero]
  have hMom : resetMomentum a ∈ Submodule.span ℝ (b '' Set.Iio m) := by
    rw [hlegs]
    have hAdd : resetMomentum (resetP (c := c) (l := l) (r := r) (false, i.1) +
        resetP (c := c) (l := l) (r := r) (true, i.2)) =
        resetMomentum (resetP (c := c) (l := l) (r := r) (false, i.1)) +
        resetMomentum (resetP (c := c) (l := l) (r := r) (true, i.2)) := by
      simp only [resetMomentum, smul_add, shift_add (amplitude_smul _ (hValid _)) (amplitude_smul _ (hValid _))]
    rw [hAdd]
    exact Submodule.add_mem _ (hp _) (hp _)
  have hLin : resetMomentum (L • a) = L • resetMomentum a := by
    unfold resetMomentum
    rw [smul_comm Complex.I L a]
    have hs : shift (L • (Complex.I • a)) = L • shift (Complex.I • a) :=
      shift_smul L (amplitude_smul _ ha)
    rw [hs, smul_comm (1 / 2 : ℝ) L]
  rw [amplitude_smul_label]
  have hq' : shift (L • a) = 0 :=
    (show shift (L • a) = L • shift a from shift_smul L ha).trans (by rw [hq, smul_zero])
  have hpoint : resetPlanePoint b m (L • a) =
      WithLp.toLp 2 ((0 : Coord m), L • pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i) := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · have hz : readout b m 0 = 0 := by funext j; simp [readout]
      simp [resetPlanePoint, hq', hz]
    · change (-Real.sqrt 2) • (WithLp.toLp 2 (readout b m (resetMomentum (L • a))) : Coord m) =
        L • ((-Real.sqrt 2) • (WithLp.toLp 2 (readout b m (resetMomentum a)) : Coord m))
      rw [hLin, smul_comm L (-Real.sqrt 2)]
      congr 1
      apply PiLp.ext
      intro j
      change ⟪b j.val, L • resetMomentum a⟫_ℝ = L * ⟪b j.val, resetMomentum a⟫_ℝ
      exact real_inner_smul_right (b j.val) (resetMomentum a) L
  rw [← hpoint]
  exact resetPlaneAmplitude_recovers b m (show Amplitude (L • a) from amplitude_smul (L : ℂ) ha)
    (hq' ▸ Submodule.zero_mem _) (hLin ▸ Submodule.smul_mem _ L hMom)

private theorem pathLoadedMomentum_prefix {H K : Hilbert} {m k : ℕ}
    (S : Sectors H) (b : WhiteBasis) (F : Split (oscillatorSpace (m+k)) K H)
    (hF : ∀ z : PhaseSpace (m+k), F.left.pull
      (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (hp : ∀ j : Paths.Slot, resetMomentum (amplitude c.hbar (legLoad l r j)) ∈
      Submodule.span ℝ (b '' Set.Iio m)) (i : Path) :
    let p := joinCoord (L • pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i) (0 : Coord k)
    F.left.pull (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 0 p)) =
      unitaryOp (S.displacement (amplitude c.hbar (L • jointLoad l r i))) := by
  intro p
  rw [← show joinCoord (0 : Coord m) (0 : Coord k) = 0 from joinCoord_zero]
  have h := hF (WithLp.toLp 2 (joinCoord (0 : Coord m) (0 : Coord k), p))
  change F.left.pull (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 (joinCoord (0 : Coord m) (0 : Coord k)) p)) =
    _ at h
  rw [h]
  dsimp only [p]
  rw [resetPlane_join_left]
  exact congrArg unitaryOp (S.displacement_congr (resetPlaneAmplitude_valid b _)
    (amplitude_valid c.quantum _) (pathLoadAmplitude_momentum b m hp i))

/-- The exact finite loaded circuit's cut-number cap is bounded by the rotated
precursor's maximal shifted-number graph and the squared coordinate momentum. -/
theorem pathResetLoadedSandwichFinite_numberGraph {H K Y : Hilbert} {m k : ℕ}
    (S : Sectors H) (b : WhiteBasis) (F : Split (oscillatorSpace (m+k)) K H)
    (hF : ∀ z : PhaseSpace (m+k), F.left.pull
      (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (v : K.E) (hv : F.pair (coordinateVacuum (m+k)) v = S.vac)
    (J : Split H pathMemory Y)
    (C : Split (oscillatorSpace (m+k)) pathMemory (oscillatorSpace (m+k+4)))
    (Q : Split (oscillatorSpace (m+k+4)) K Y)
    (hQ : ∀ a u s, Q.pair (C.pair a s) u = J.pair (F.pair a u) s)
    (hV : C.pair (coordinateVacuum (m+k)) (coordinateVacuum 4) = coordinateVacuum (m+k+4))
    (hW : ∀ q p : Coord (m+k), ∀ u v : Coord 4,
      C.left.pull (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+k+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hp : ∀ j : Paths.Slot, resetMomentum (amplitude c.hbar (legLoad l r j)) ∈
      Submodule.span ℝ (b '' Set.Iio m))
    (A : Shear c) (R : Reset l r c) (hL : 0 < L)
    (U : Unitary (oscillatorSpace (m+k+4)) (oscillatorSpace (m+k+4)))
    (i : Path) {d : ℝ} (hd : 0 ≤ d) {w : (oscillatorSpace (m+k+4)).E} :
    let B (i a d : Fin (m+k)) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
    let t := -1 / c.hbar
    let x := U (C.pair (coordinateCubicPhase B (-t)) (pathPacketVector R))
    Graph (numberOp one_pos (coordinateId (m+k+4)) 1) x w →
    (ev (pathResetLoadedSandwichFinite l r S A hL b m J (pathLiftRotation Q U)
      (J.pair S.vac (pathPacketVector R)) i (m+k))
      (J.left.pull ((S.fock c.hbar).number.bounded (cost d)))).re ≤
      (4 + 1296 * t ^ 2 * cubicCoefficientSq B) * ‖w‖ ^ 2 +
      L ^ 2 * (∑ j : Fin m, (pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i j) ^ 2) * ‖x‖ ^ 2 := by
  intro B t x hw
  let p₀ := pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i
  let p := joinCoord (L • p₀) (0 : Coord k)
  let p' := joinCoord p (0 : Coord 4)
  let Uload : Unitary H H := S.displacement (amplitude c.hbar (L • jointLoad l r i))
  let Vload : Unitary (oscillatorSpace (m+k+4)) (oscillatorSpace (m+k+4)) := weylCoord 1 0 p'
  have hLift : pathResetFieldUnitary J Uload = pathLiftRotation Q Vload := by
    apply unitaryOnTotal (pairTotal Q)
    rintro ⟨a, u⟩
    have hLon (a₀ : (oscillatorSpace (m+k)).E) (u₀ : pathMemory.E) :
        Vload (C.pair a₀ u₀) = C.pair (weylCoord 1 0 p a₀) u₀ := by
      let W₀ : Unitary (oscillatorSpace (m+k)) (oscillatorSpace (m+k)) := weylCoord 1 0 p
      let W₁ : Unitary pathMemory pathMemory := weylCoord 1 0 0
      have hzero : unitaryOp W₁ = 1 := ContinuousLinearMap.ext (weylCoord_zero 1)
      have h : C.left.pull (unitaryOp W₀) * C.right.pull (unitaryOp W₁) = unitaryOp Vload := by
        have he := hW 0 p 0 0
        erw [joinCoord_zero] at he
        exact he
      rw [hzero, C.right.total, mul_one] at h
      have hh := DFunLike.congr_fun h (C.pair a₀ u₀)
      rw [C.first] at hh
      exact hh.symm
    have hEq : (pathResetFieldUnitary J Uload).toLinearIsometry.toContinuousLinearMap.comp (pairWith Q u) =
        (pathLiftRotation Q Vload).toLinearIsometry.toContinuousLinearMap.comp (pairWith Q u) := by
      apply onTotal (pairTotal C)
      rintro ⟨a₀,u₀⟩
      change pathResetFieldUnitary J Uload (Q.pair (C.pair a₀ u₀) u) =
        pathLiftRotation Q Vload (Q.pair (C.pair a₀ u₀) u)
      rw [pathLiftRotation_pair, hLon]
      erw [hQ a₀ u u₀, hQ (weylCoord 1 0 p a₀) u u₀]
      rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
      have h := DFunLike.congr_fun (pathLoadedMomentum_prefix (L := L) S b F hF hp i) (F.pair a₀ u)
      erw [F.first] at h
      exact congrArg (fun a => J.pair a u₀) h.symm
    exact DFunLike.congr_fun hEq a
  let P := coordinateCubicMultiplier (padCoordinateCubic 4 B) t
  have hcol : pathResetLoadedSandwichFinite l r S A hL b m J (pathLiftRotation Q U)
      (J.pair S.vac (pathPacketVector R)) i (m+k) = Q.pair (Vload (P x)) v := by
    have hin : J.pair S.vac (pathPacketVector R) = Q.pair (C.pair (coordinateVacuum (m+k)) (pathPacketVector R)) v :=
      (congrArg (fun z => J.pair z (pathPacketVector R)) hv.symm).trans (hQ _ _ _).symm
    change pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t)
      (pathResetFieldUnitary J Uload (pathLiftRotation Q U
        (pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) (-t))
          (J.pair S.vac (pathPacketVector R))))) = _
    rw [hin, pathResetFieldUnitary_eq_prefix S b F hF J C Q hQ hV hW B t,
      pathResetFieldUnitary_eq_prefix S b F hF J C Q hQ hV hW B (-t), hLift]
    erw [pathLiftRotation_pair, pathLiftRotation_pair, pathLiftRotation_pair, pathLiftRotation_pair]
    have hfirst := pathResetFirstPhase_column C hV hW R B (-t)
    have hc := (cubicPhaseSchwartz_toLp (padCoordinateCubic 4 B) (-t) (pathResetPrefixSchwartz (m+k) R)).symm.trans hfirst
    have hstart := pathResetPrefixInput_schwartz R C hV hW
    rw [← hstart] at hc
    erw [hc]
    exact congrArg (fun a : (oscillatorSpace (m+k+4)).E => Q.pair a v)
      (momentumCubic_commute p' (padCoordinateCubic 4 B) t x)
  rw [hcol]
  have hBound := resetOrdinary_loadedNumberCap_of_graph S b F hF v hv J C Q hQ
    hV hW c.hbar B (pathReset_mask_symmetric A hL b m (m+k)) t p' hw hd
  dsimp only at hBound
  simp only [p', p, joinCoord_left, Fin.sum_univ_add, joinCoord_right, PiLp.smul_apply,
    smul_eq_mul, PiLp.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    add_zero, mul_pow, ← Finset.mul_sum] at hBound
  exact hBound

end QG.Scalar.Laboratory
