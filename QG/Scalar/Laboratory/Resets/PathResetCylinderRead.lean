import QG.Scalar.Laboratory.Resets.PathResetCylinderPowerRows
import QG.Scalar.Laboratory.Resets.PathResetLowerPower

/-! Capped physical joint reads and their compression to the original
finite field and memory factors. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Oscillator Approximation Recognition Spectral Witness

open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private occupation_norm_sq from QG.Scalar.Laboratory.Resets.PathResetLowerPower
open private resetOrdinary_vacuumEmbedding from QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy

private theorem resetAdditivePower_normSq_le {n d : ℕ} (W : Fin n → ℝ) (hw : ∀ i, 1 ≤ W i)
    {u y : (oscillatorSpace n).E}
    (hy : Graph (basisSpectrum (occupationGrid n)
      (fun v => (1 + ∑ i, W i * (v i : ℝ))^(2*d+1))).operator u y) :
    ENNReal.ofReal (‖u‖^2) ≤ ENNReal.ofReal (‖y‖^2) := by
  rw [← occupation_norm_sq u, ← occupation_norm_sq y]
  apply ENNReal.tsum_le_tsum
  intro a
  let e := (1 + ∑ i, W i * (a i : ℝ))^(2*d+1)
  have he : 1 ≤ e :=
    one_le_pow₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (zero_le_one.trans (hw i)) (Nat.cast_nonneg _)))
  have hc := (basisOperator (occupationGrid n) _ _ _).mp hy a
  change (occupationGrid n).repr y a = (e : ℂ) * (occupationGrid n).repr u a at hc
  rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans he)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) he) 2)

private theorem cylinderCappedRead_le_lintegral {H : Hilbert} (E : Spectrum H) (x : H.E)
    {q : ℝ → ℝ} (hq : Measurable q) (hq₀ : ∀ a, 0 ≤ q a) (k : ℕ) :
    ENNReal.ofReal (ev x (E.bounded (Recognition.cost (k : ℝ) ∘ q))).re ≤
      ∫⁻ a, ENNReal.ofReal (q a) ∂E.law x := by
  let μ := E.law x
  let := E.finite x
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hi : Integrable (Recognition.clip (k : ℝ) ∘ q) μ := by
    apply Integrable.of_bound (C := (k : ℝ))
    · exact ((show Measurable (Recognition.clip (k : ℝ)) by
        unfold Recognition.clip
        fun_prop).comp hq).aestronglyMeasurable
    · exact ae_of_all _ fun a => by
        rw [Function.comp_apply, Real.norm_of_nonneg (clipNonneg _ _)]
        exact clipLe hk _
  change ENNReal.ofReal (⟪x, E.bounded (Recognition.cost (k : ℝ) ∘ q) x⟫_ℂ).re ≤ _
  rw [boundedDiag E (Boson.bb_comp (costBB hk) hq)]
  simp only [Recognition.cost, Function.comp_def, integral_complex_ofReal, Complex.ofReal_re]
  change ENNReal.ofReal (∫ a, (Recognition.clip (k : ℝ) ∘ q) a ∂μ) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => clipNonneg _ _)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (clipLtId (hq₀ a) _)

set_option maxHeartbeats 1000000 in
/-- The additive occupation graph controls every capped ordinary joint
moment on the physical vacuum cylinder with the same constant. -/
theorem pathReset_cylinderCappedRead_le_additivePower {H : Hilbert} (S : Sectors H)
    {n : ℕ} (d : ℕ) (b : WhiteBasis) (W : Fin n → ℝ) {hbar C : ℝ} (hh : 0 < hbar)
    (hC : 0 ≤ C)
    (hSynthesis : ∀ z : Fin n → ℂ,
      (∫⁻ p : Modes 1, ENNReal.ofReal (((1 + hbar * ‖p.1 0‖)^d)^2) *
        ENNReal.ofReal (‖∑ i : Fin n, modeProd (configuration (b i.val)) p * z i‖^2) ∂dm 1) ≤
        ENNReal.ofReal C * ∑ i : Fin n, ENNReal.ofReal ((W i^d)^2) * ENNReal.ofReal (‖z i‖^2))
    (hw : ∀ i, 1 ≤ W i) {u y : (oscillatorSpace n).E}
    (hy : Graph (basisSpectrum (occupationGrid n)
      (fun v => (1 + ∑ i, W i * (v i : ℝ))^(2*d+1))).operator u y) (k : ℕ) :
    let V := cylinderVacuumEmbedding S b n
    let E := S.jointEnergy hbar 1
    (ev (V u) (E.bounded (Recognition.cost (k : ℝ) ∘ fun a => (1 + max a 0)^(2 * (d : ℝ))))).re ≤
      (1 + C) * ‖y‖^2 := by
  intro V E
  let q (a : ℝ) := (1 + max a 0)^(2 * (d : ℝ))
  have hq : Measurable q := by dsimp [q]; fun_prop
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine (cylinderCappedRead_le_lintegral E (V u) hq (fun _ => Real.rpow_nonneg (by positivity) _) k).trans ?_
  refine (pathReset_cylinderJointPower_le_lowerRows S d b W hh hC hSynthesis u).trans ?_
  have hrows := lowerSector_weightedPower_le (d := d) W hw hy
  have hnorm := resetAdditivePower_normSq_le (d := d) W hw hy
  refine (add_le_add hnorm (mul_le_mul' le_rfl hrows)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
/-- Rebracketing a cylinder vector with the exact vacuum spectator
compresses any bounded field read, preserving the original memory leg. -/
theorem pathResetJoined_cylinderRead_eq {H K M Z Y : Hilbert} {n : ℕ}
    (S : Sectors H) (b : WhiteBasis) (F : Split (oscillatorSpace n) K H)
    (hF : ∀ z : PhaseSpace n, F.left.pull
      (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac)
    (J : Split H M Y) (C : Split (oscillatorSpace n) M Z)
    (Q : Split Z K Y) (hQ : ∀ x k y, Q.pair (C.pair x y) k = J.pair (F.pair x k) y)
    (A : Op H) (u : Z.E) :
    let V := cylinderVacuumEmbedding S b n
    ev (Q.pair u v) (J.left.pull A) =
      ev u (C.left.pull (V.toContinuousLinearMap.adjoint.comp (A.comp V.toContinuousLinearMap))) := by
  intro V
  let P := pairWith Q v
  let D : Op (oscillatorSpace n) :=
    V.toContinuousLinearMap.adjoint.comp (A.comp V.toContinuousLinearMap)
  have hP (x : (oscillatorSpace n).E) (m : M.E) : P (C.pair x m) = J.pair (V x) m := by
    change Q.pair (C.pair x m) v = _
    rw [hQ, resetOrdinary_vacuumEmbedding S b F hF v hv x]
  have hComp : P.adjoint.comp ((J.left.pull A).comp P) = C.left.pull D := by
    apply onTotal (pairTotal C)
    rintro ⟨x,m⟩
    apply eqByTotal (pairTotal C)
    rintro ⟨x',m'⟩
    change ⟪C.pair x' m', P.adjoint (J.left.pull A (P (C.pair x m)))⟫_ℂ =
      ⟪C.pair x' m', C.left.pull D (C.pair x m)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, hP, hP, J.first, C.first, J.inner, C.inner]
    congr 1
    change ⟪V x', A (V x)⟫_ℂ = ⟪x', V.toContinuousLinearMap.adjoint (A (V x))⟫_ℂ
    exact (ContinuousLinearMap.adjoint_inner_right V.toContinuousLinearMap x' (A (V x))).symm
  change ⟪P u, J.left.pull A (P u)⟫_ℂ = ⟪u, C.left.pull D u⟫_ℂ
  rw [← hComp]
  exact (ContinuousLinearMap.adjoint_inner_right P u (J.left.pull A (P u))).symm

end QG.Scalar.Laboratory
