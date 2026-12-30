import QG.Scalar.Laboratory.Resets.PathResetCutSandwich
import QG.Scalar.Laboratory.Resets.PathResetUniformMass
import QG.Scalar.Laboratory.Resets.PathResetPhysicalHead

/-! Norm compactness of the exact reached reset residual in the comoving cut. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness Records
open private resetPhysicalCoeff_eq from QG.Scalar.Laboratory.Paths.PathComovingGauge
open private resetGaussianCoeff resetGaussianCoeff_symm from QG.Scalar.Laboratory.Resets.FiniteResetPhase
open private resetScaling_vacuum from QG.Scalar.Laboratory.Resets.PathResetCutSandwich
open private pathResetComovingPhase_inverse resetAmplify_tendsto resetFieldUnitary_trans
  from QG.Scalar.Laboratory.Resets.PathResetSandwich

/-- The squared vacuum error of the exact comoving phase is bounded by
the common finite coefficient mass, without any input number graph. -/
theorem pathReset_comovingPhase_vacuum_bound {c : Constants} {H : Hilbert}
    (S : Sectors H) (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (m : ℕ) (t B : ℝ)
    (hB : ∀ n, cubicCoefficientSq (fun i j k : Fin n =>
      resetMask (comovingResetCoeff A hL b) m i.val j.val k.val) ≤ B) :
    ‖pathResetComovingPhase S A hL b m t S.vac - S.vac‖ ^ 2 ≤ t ^ 2 * (6 * B) := by
  let Z (n : ℕ) (i j k : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val j.val k.val
  have hSym : ∀ n, CubicSymmetric (Z n) := by
    intro n
    let e := resetPhysicalBasis hL b
    have h := resetGaussianCoeff_symm A e m
    have he : Z n = fun i j k : Fin n => resetGaussianCoeff A e m i.val j.val k.val := by
      funext i j k
      exact (resetPhysicalCoeff_eq A hL b m i.val j.val k.val).symm
    rw [he]
    exact ⟨fun i j k => h.1 i.val j.val k.val, fun i j k => h.2 i.val j.val k.val⟩
  have h := (pathSelectedGauge_comoving S A hL b m t S.vac).sub
    (tendsto_const_nhds (x := S.vac))
  apply le_of_tendsto (h.norm.pow 2)
  refine Eventually.of_forall fun n => ?_
  have hn := S.cylinder_small b (wickCubic_measurable (Z n)) (wickCubic_memLp (Z n)) t
  rw [wickCubic_sq (Z n) (hSym n), ← cubicCoefficientSq_eq] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hB n) (by norm_num)) (sq_nonneg _))

private theorem pathReset_comovingPhase_M {c : Constants} {H : Hilbert}
    (S : Sectors H) (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (m : ℕ) (t : ℝ) (u : realFrameSpace) (v : H.E) :
    pathResetComovingPhase S A hL b m t (S.M u v) =
      S.M u (pathResetComovingPhase S A hL b m t v) := by
  apply tendsto_nhds_unique (pathSelectedGauge_comoving S A hL b m t (S.M u v))
  exact (((S.M u).continuous.tendsto _).comp (pathSelectedGauge_comoving S A hL b m t v)).congr
    fun n => (S.cylinder_M b (wickCubic_measurable _) t u v).symm

/-- A vanishing coefficient mass makes both signs of the selected
comoving phase converge strongly to the identity on the whole field. -/
theorem pathReset_comovingPhase_tendsto_self {c : Constants} {H : Hilbert}
    (S : Sectors H) (A : Shear c) (b : WhiteBasis) (m : ℕ) (t : ℝ)
    {L : ℕ → ℝ} (hL : ∀ j, 0 < L j) (hGrow : Tendsto L atTop atTop)
    {B : ℝ} (hB : ∀ᶠ j in atTop, ∀ n, cubicCoefficientSq (fun i k d : Fin n =>
      resetMask (comovingResetCoeff A (hL j) b) m i.val k.val d.val) ≤ B / L j) (v : H.E) :
    Tendsto (fun j => pathResetComovingPhase S A (hL j) b m t v) atTop (𝓝 v) := by
  let G (j : ℕ) := pathResetComovingPhase S A (hL j) b m t
  have hVac : Tendsto (fun j => G j S.vac) atTop (𝓝 S.vac) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hRate : Tendsto (fun j => t ^ 2 * (6 * (B / L j))) atTop (𝓝 0) := by
      have hInv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hGrow
      simpa only [div_eq_mul_inv, mul_zero] using
        ((hInv.const_mul B).const_mul 6).const_mul (t ^ 2)
    have hRateRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hRate
    rw [Real.sqrt_zero] at hRateRoot
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hRateRoot
    filter_upwards [hB] with j hj
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (G j S.vac - S.vac))]
    exact Real.sqrt_le_sqrt (pathReset_comovingPhase_vacuum_bound S A (hL j) b m t _ hj)
  refine unitary_tendsto_of_total S.M_total G (LinearIsometryEquiv.refl ℂ H.E) (fun u => ?_) v
  exact (((S.M u).continuous.tendsto _).comp hVac).congr
    fun j => (pathReset_comovingPhase_M S A (hL j) b m t u S.vac).symm

/-- The two-sided exact circuit with one fixed ordinary rotation
converges on the whole original joint carrier. -/
theorem pathReset_comovingSandwich_tendsto_ordinary {c : Constants} {H Y : Hilbert}
    (S : Sectors H) (A : Shear c) (b : WhiteBasis) (m : ℕ) (t : ℝ)
    {L : ℕ → ℝ} (hL : ∀ j, 0 < L j) (hGrow : Tendsto L atTop atTop)
    {B : ℝ} (hB : ∀ᶠ j in atTop, ∀ n, cubicCoefficientSq (fun i k d : Fin n =>
      resetMask (comovingResetCoeff A (hL j) b) m i.val k.val d.val) ≤ B / L j)
    (J : Split H pathMemory Y) (U : Unitary Y Y) (v : Y.E) :
    let G (j : ℕ) := pathResetComovingPhase S A (hL j) b m t
    Tendsto (fun j => pathResetFieldUnitary J (G j)
      (U (pathResetFieldUnitary J (G j).symm v))) atTop (𝓝 (U v)) := by
  intro G
  have hAmp (s : ℝ) (y : Y.E) :
      Tendsto (fun j => pathResetFieldUnitary J (pathResetComovingPhase S A (hL j) b m s) y)
        atTop (𝓝 y) := by
    have h (z : H.E) := pathReset_comovingPhase_tendsto_self S A b m s hL hGrow hB z
    have h' := resetAmplify_tendsto J (B := (LinearIsometryEquiv.refl ℂ H.E)) h y
    change Tendsto _ atTop (𝓝 (pathLiftRotation J (LinearIsometryEquiv.refl ℂ H.E) y)) at h'
    rw [pathLiftRotation_one] at h'
    exact h'
  have hn : Tendsto (fun j => pathResetFieldUnitary J (G j).symm v) atTop (𝓝 v) :=
    (hAmp (-t) v).congr fun j => by rw [show (G j).symm =
      pathResetComovingPhase S A (hL j) b m (-t) from pathResetComovingPhase_inverse S A (hL j) b m t]
  have hp (y : Y.E) : Tendsto (fun j => pathResetFieldUnitary J (G j) y) atTop
      (𝓝 ((LinearIsometryEquiv.refl ℂ Y.E) y)) := hAmp t y
  exact unitary_tendsto_apply (V := LinearIsometryEquiv.refl ℂ Y.E) hp ((U.continuous.tendsto _).comp hn)

/-- The original reached endpoint has a norm-compact residual family
when its comoving rotation is the selected fixed ordinary rotation.
This is in the field cut chart before any physical load is removed. -/
theorem pathReset_comovingBlank_tendsto {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ}
    (R : Reset l r c) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (b : WhiteBasis) (m : ℕ)
    {L : ℕ → ℝ} (hL : ∀ j, 0 < L j) (hGrow : Tendsto L atTop atTop)
    {B : ℝ} (hB : ∀ᶠ j in atTop, ∀ n, cubicCoefficientSq (fun i k d : Fin n =>
      resetMask (comovingResetCoeff A (hL j) b) m i.val k.val d.val) ≤ B / L j)
    {K Y : Hilbert} (F : ℕ → Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (U : Unitary Y Y)
    (hRot : ∀ j,
      let T := (S.scaling (L j)).trans ((pathSelectedGauge S A (hL j) b m (-1 / c.hbar)).trans x.J)
      pathPhysicalRotation (transportSplit (F j) T) J D Canonical.Gate.resetEndpoint = U) :
    let z (j : ℕ) :=
      let P := (S.scaling (L j)).trans x.J
      pathResetFieldUnitary J P.symm
        (pathPhysicalRotation (F j) J D Canonical.Gate.resetEndpoint
          (J.pair x.o (pathPacketVector R)))
    let y := U (J.pair S.vac (pathPacketVector R))
    Tendsto z atTop (𝓝 y) ∧ IsCompact (insert y (Set.range z)) := by
  intro z y
  let G (j : ℕ) := pathResetComovingPhase S A (hL j) b m (-1 / c.hbar)
  let v := J.pair S.vac (pathPacketVector R)
  have hground : x.J.symm x.o = S.vac := by
    rw [Canonical.BH.assignedCutGround hf, hS]
    rfl
  have he (j : ℕ) : pathResetFieldUnitary J (G j)
      (U (pathResetFieldUnitary J (G j).symm v)) = z j := by
    let P := (S.scaling (L j)).trans x.J
    let T := (S.scaling (L j)).trans ((pathSelectedGauge S A (hL j) b m (-1 / c.hbar)).trans x.J)
    let W := pathPhysicalRotation (F j) J D Canonical.Gate.resetEndpoint
    let B := pathResetFieldUnitary J
    have hPT : (G j).trans P = T := by
      ext a
      change x.J (S.scaling (L j) ((S.scaling (L j)).symm
        (pathSelectedGauge S A (hL j) b m (-1 / c.hbar) (S.scaling (L j) a)))) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hcancel (a : Y.E) : B P (B P.symm a) = a := by
      calc
        _ = B (P.symm.trans P) a := by
          simp only [B, resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
        _ = _ := by
          rw [LinearIsometryEquiv.symm_trans_self]
          change pathLiftRotation J (LinearIsometryEquiv.refl ℂ x.H.E) a = a
          rw [pathLiftRotation_one]
          rfl
    have hv : B (G j).symm v = J.pair (T.symm x.o) (pathPacketVector R) := by
      change pathResetFieldUnitary J (G j).symm (J.pair S.vac (pathPacketVector R)) = _
      rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
      congr 1
      change (S.scaling (L j)).symm ((pathSelectedGauge S A (hL j) b m (-1 / c.hbar)).symm
        (S.scaling (L j) S.vac)) =
        (S.scaling (L j)).symm ((pathSelectedGauge S A (hL j) b m (-1 / c.hbar)).symm (x.J.symm x.o))
      rw [hground, resetScaling_vacuum S (hL j)]
    have hx : B T (J.pair (T.symm x.o) (pathPacketVector R)) = J.pair x.o (pathPacketVector R) := by
      change pathResetFieldUnitary J T _ = _
      rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair, T.apply_symm_apply]
      rfl
    apply (B P).injective
    change B P (B (G j) (U (B (G j).symm v))) = B P (B P.symm (W (J.pair x.o (pathPacketVector R))))
    rw [hcancel, hv, ← hx]
    calc
      _ = B T (U (J.pair (T.symm x.o) (pathPacketVector R))) := by
        rw [← hPT]
        simp only [B, resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
      _ = _ := by
        have h := pathResetTransport_rotation (F j) J D T Canonical.Gate.resetEndpoint
          (J.pair (T.symm x.o) (pathPacketVector R))
        rw [hRot j] at h
        exact h.symm
  have hz : Tendsto z atTop (𝓝 y) :=
    (pathReset_comovingSandwich_tendsto_ordinary S A b m (-1 / c.hbar) hL hGrow hB J U v).congr he
  exact ⟨hz, hz.isCompact_insert_range⟩

end QG.Scalar.Laboratory
