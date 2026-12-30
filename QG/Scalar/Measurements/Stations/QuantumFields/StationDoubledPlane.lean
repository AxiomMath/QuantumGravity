import QG.Scalar.Fields.Operators.PlaneAxes
import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The ordinary Weyl action of a finite plane in two Fock factors. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Records
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors fock_expVec_eq)
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open private screenAmp screenAmp_valid screenAmp_pair fockWeyl_eq from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector

set_option autoImplicit false

variable {H R : Hilbert} {hbar : ℝ} {n : ℕ}

private theorem stationScreen_displacement (F : Fock H hbar) (a : dialScreen) :
    screenWeyl F a = (sectors F).displacement (screenAmp a) :=
  fockWeyl_eq F (screenAmp_valid a)

private theorem stationScreen_phase (s : ℝ) :
    phase 1 (2 * s) = Complex.exp (-Complex.I * (s : ℂ)) := by
  unfold phase
  push_cast
  congr 1
  ring

private theorem stationScreen_zero (F : Fock H hbar) :
    unitaryOp (screenWeyl F 0) = 1 := by
  have hZero : screenAmp (0 : dialScreen) =ᵐ[MeasureTheory.volume] (0 : Amp) := by
    change frameRep (0 : RealFrameAmbient) =ᵐ[MeasureTheory.volume] (0 : Amp)
    rw [← ampLp_zero]
    exact frameRep_ampLp zero_amplitude
  have hWeyl := (sectors F).displacement_congr (screenAmp_valid 0) zero_amplitude hZero
  apply ContinuousLinearMap.ext
  intro v
  change screenWeyl F 0 v = v
  rw [stationScreen_displacement, hWeyl, (sectors F).displacement_zero]

/-- Ordinary screen displacement is strongly continuous in the screen norm. -/
theorem stationScreenContinuous (F : Fock H hbar) (v : H.E) :
    Continuous fun a : dialScreen => screenWeyl F a v := by
  have hRep (a : dialScreen) : ampLp (screenAmp a) = (a : RealFrameAmbient) := dialScreen_rep a
  have hCont : Continuous (fun a : dialScreen => ampLp (screenAmp a)) := by
    simp_rw [hRep]
    exact continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro a
  simpa only [stationScreen_displacement, ContinuousAt] using
    (sectors F).displacement_tendsto screenAmp_valid (screenAmp_valid a) (hCont.tendsto a) v

/-- The ordinary screen Weyl multiplier is the imaginary screen pairing. -/
theorem stationScreenMul (F : Fock H hbar) (u v : dialScreen) :
    unitaryOp (screenWeyl F u) * unitaryOp (screenWeyl F v) =
      phase 1 (2 * (⟪u, v⟫_ℂ).im) • unitaryOp (screenWeyl F (u + v)) := by
  have hAdd : screenAmp u + screenAmp v =ᵐ[MeasureTheory.volume] screenAmp (u + v) :=
    (frameRep_add (u : RealFrameAmbient) (v : RealFrameAmbient)).symm
  have hWeyl := (sectors F).displacement_congr
    (amplitude_add (screenAmp_valid u) (screenAmp_valid v)) (screenAmp_valid (u + v)) hAdd
  apply ContinuousLinearMap.ext
  intro x
  change screenWeyl F u (screenWeyl F v x) =
    phase 1 (2 * (⟪u, v⟫_ℂ).im) • screenWeyl F (u + v) x
  simp only [stationScreen_displacement]
  rw [(sectors F).displacement_mul (screenAmp_valid u) (screenAmp_valid v), hWeyl,
    ordinaryPhase, screenAmp_pair, stationScreen_phase]

/-- The original Fock vacuum coefficient is the normalized screen Gaussian. -/
theorem stationScreenVacuum (F : Fock H hbar) (u : dialScreen) :
    ⟪F.o, screenWeyl F u F.o⟫_ℂ = (Real.exp (-(‖u‖ ^ 2) / 2) : ℂ) := by
  change ⟪F.expVec 0, screenWeyl F u (F.expVec 0)⟫_ℂ = _
  have hNorm : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [stationScreen_displacement, fock_expVec_eq F zero_amplitude,
    (sectors F).displacement_expect (screenAmp_valid u), screenAmp_pair, hNorm, Complex.ofReal_exp]
  push_cast
  rfl

private theorem stationDoubledPlane_pairContinuous (J : Split H H R) :
    Continuous (fun p : H.E × H.E => J.pair p.1 p.2) := by
  let T : H.E →ₗ[ℂ] H.E →L[ℂ] R.E :=
    { toFun := fun u => pairWith (swapLegs J) u
      map_add' := fun u v => ContinuousLinearMap.ext fun w => map_add (pairWith J w) u v
      map_smul' := fun c u => ContinuousLinearMap.ext fun w => map_smul (pairWith J w) c u }
  have hNorm (u : H.E) : ‖T u‖ ≤ 1 * ‖u‖ := by
    refine (T u).opNorm_le_bound (mul_nonneg zero_le_one (norm_nonneg u)) ?_
    intro v
    change ‖J.pair u v‖ ≤ _
    rw [pairNorm, one_mul]
  exact ((T.mkContinuous 1 hNorm).continuous.comp continuous_fst).clm_apply continuous_snd

private theorem stationDoubledPlane_pair_smul (J : Split H H R) (α β : ℂ) (u v : H.E) :
    J.pair (α • u) (β • v) = (α * β) • J.pair u v := by
  calc
    _ = α • J.pair u (β • v) := map_smul (pairWith J (β • v)) α u
    _ = α • (β • J.pair u v) :=
      congrArg (α • ·) (map_smul (pairWith (swapLegs J) u) β v)
    _ = _ := smul_smul α β _

private theorem stationDoubledPlane_coordinateContinuous (p : PhaseSpace n →ₗ[ℝ] dialScreen) :
    Continuous p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Coord n) (Coord n)
  let L : (Coord n × Coord n) →ₗ[ℝ] dialScreen := p.comp e.symm.toLinearEquiv.toLinearMap
  let : ContinuousSMul ℝ dialScreen := ⟨by
    change Continuous (fun x : ℝ × dialScreen => (x.1 : ℂ) • x.2)
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  have hL : Continuous L := L.continuous_of_finiteDimensional
  refine (hL.comp e.continuous).congr ?_
  intro a
  change p (e.symm (e a)) = p a
  rw [e.symm_apply_apply]

set_option maxHeartbeats 400000 in
/-- The two physical Fock legs realize the specified finite plane on the
original split carrier. -/
theorem stationDoubledPlane (F : Fock H hbar) (J : Split H H R)
    (f g : PhaseSpace n →ₗ[ℝ] dialScreen)
    (hSkew : ∀ a b, 2 * ((⟪f a, f b⟫_ℂ).im + (⟪g a, g b⟫_ℂ).im) = ⟪quarter a, b⟫_ℝ) :
    ∃ A : PlaneAction R n, ∀ a, unitaryOp (A.W a) =
      J.left.pull (unitaryOp (screenWeyl F (f a))) *
        J.right.pull (unitaryOp (screenWeyl F (g a))) := by
  let W (a : PhaseSpace n) := splitUnitary J (screenWeyl F (f a)) (screenWeyl F (g a))
  have hPair (a : PhaseSpace n) (u v : H.E) :
      W a (J.pair u v) = J.pair (screenWeyl F (f a) u) (screenWeyl F (g a) v) :=
    splitUnitary_pair J (screenWeyl F (f a)) (screenWeyl F (g a)) u v
  have hOp (a : PhaseSpace n) : unitaryOp (W a) =
      J.left.pull (unitaryOp (screenWeyl F (f a))) * J.right.pull (unitaryOp (screenWeyl F (g a))) := by
    apply onTotal (pairTotal J)
    rintro ⟨u, v⟩
    change W a (J.pair u v) = _
    rw [hPair, mul_apply_eq_comp, J.second, J.first]
    rfl
  refine ⟨{ W := W, zero := ?_, cont := ?_, mul := ?_ }, hOp⟩
  · intro u
    change unitaryOp (W 0) u = u
    rw [hOp, map_zero, map_zero, stationScreen_zero, J.left.total, J.right.total, mul_one,
      one_apply_eq_self]
  · intro u
    rw [continuous_iff_continuousAt]
    intro a
    apply unitary_tendsto_of_total (pairTotal J) W (W a) _ u
    rintro ⟨v, w⟩
    change Tendsto (fun b => W b (J.pair v w)) (𝓝 a) (𝓝 (W a (J.pair v w)))
    simp only [hPair]
    have hf := (stationScreenContinuous F v).comp (stationDoubledPlane_coordinateContinuous f)
    have hg := (stationScreenContinuous F w).comp (stationDoubledPlane_coordinateContinuous g)
    exact ((stationDoubledPlane_pairContinuous J).comp (hf.prodMk hg)).tendsto a
  · intro a b u
    have hMul : unitaryOp (W a) * unitaryOp (W b) =
        phase 1 ⟪quarter a, b⟫_ℝ • unitaryOp (W (a + b)) := by
      apply onTotal (pairTotal J)
      rintro ⟨v, w⟩
      change W a (W b (J.pair v w)) = phase 1 ⟪quarter a, b⟫_ℝ • W (a + b) (J.pair v w)
      simp only [hPair, map_add]
      have hf := DFunLike.congr_fun (stationScreenMul F (f a) (f b)) v
      have hg := DFunLike.congr_fun (stationScreenMul F (g a) (g b)) w
      change screenWeyl F (f a) (screenWeyl F (f b) v) = _ at hf
      change screenWeyl F (g a) (screenWeyl F (g b) w) = _ at hg
      rw [hf, hg]
      change J.pair (phase 1 (2 * (⟪f a, f b⟫_ℂ).im) • screenWeyl F (f a + f b) v)
        (phase 1 (2 * (⟪g a, g b⟫_ℂ).im) • screenWeyl F (g a + g b) w) = _
      rw [stationDoubledPlane_pair_smul, ← hSkew a b]
      simp only [stationScreen_phase, ← Complex.exp_add, Complex.ofReal_add]
      rw [mul_add]
    exact DFunLike.congr_fun hMul u


end QG.Scalar.Measurements.Stations
