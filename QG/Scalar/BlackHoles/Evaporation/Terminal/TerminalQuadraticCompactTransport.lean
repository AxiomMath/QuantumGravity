import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticBlockRates

/-!
The compact endpoint of the differentiated affine frame and its lift to the
original Fock space. The input Δ is the actual signed difference from A to
the proposed compact frame A + Δ. The physical application must supply that
frame and its omission estimate, the dimension-dependent rate, and the
amplitude identities for the physical labels.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical Matrix.Norms.L2Operator NNReal

namespace QG.Scalar.Evaporation.TerminalQuadraticCompactTransport

open ScalarModel Boson Oscillator Recognition Approximation Witness QG.Scalar.Microscopic
open QG.Canonical.CompactModes
open QG.Scalar.Geometry.PriorGaussian
open TerminalQuadraticBlockRates TerminalQuadraticGraph TerminalSymplecticPath
open Matrix

open private gronwallBound_exp_le generator_le_of_bounds
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAmbientFlow
open private near_of_half from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticBlockRates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private abbrev Frame (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] TerminalQuadraticGraph.Phase n

private abbrev PhaseMap (n : ℕ) := Frame n (TerminalQuadraticGraph.Phase n)

/-- The explicit ambient generator majorant for the differentiated
affine frame, in the original operator norms. -/
def transportMajorant (J : (PhaseMap n)ˣ) (J₀ : (E →L[ℝ] E)ˣ) (A Δ : Frame n E) : ℝ≥0 :=
  let k := ‖(↑J : PhaseMap n)‖
  let N := ‖A‖ + ‖Δ‖
  let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * k * N * ‖Δ‖)
  let ℓ := N * Real.exp c
  let v := (‖Δ‖ + N * c) * Real.exp c
  let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (ℓ * k)
  ⟨‖(↑J⁻¹ : PhaseMap n)‖ * (k * v * (2 * q + q ^ 2 * ℓ)), by positivity⟩

/-- One affine correction, its differentiated frame and the classical
path for its actual transport generator. -/
structure CompactTransport (J : (PhaseMap n)ˣ) (J₀ : (E →L[ℝ] E)ˣ) (A Δ : Frame n E) where
  correction : ℝ → E →L[ℝ] E
  frame : ℝ → Frame n E
  velocity : ℝ → Frame n E
  initial : frame 0 = A
  affine : ∀ t ∈ Set.Icc (0 : ℝ) 1, frame t = (A + t • Δ).comp (correction t)
  preservesForm : ∀ t ∈ Set.Icc (0 : ℝ) 1, frameForm ↑J (frame t) = J₀
  differentiate : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt frame (velocity t) t
  continuousVelocity : ContinuousOn velocity (Set.Icc 0 1)
  generatorBound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ‖transportGenerator J (frame t) (velocity t) (frameLeftInverse ↑J J₀ (frame t))‖ ≤
      transportMajorant J J₀ A Δ
  classical : ClassicalPath J J₀ frame velocity (transportMajorant J J₀ A Δ)

/-- Choose the corrected affine transport from the original frame and the
actual omission difference. All input states and Weyl labels use this choice. -/
def compactTransport (J : (PhaseMap n)ˣ)
    (hJ : (↑J : PhaseMap n) = phaseMap n positionMomentumJ)
    (J₀ : (E →L[ℝ] E)ˣ) (A Δ : Frame n E) (hStart : frameForm ↑J A = J₀)
    (hDefect : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖(↑J : PhaseMap n)‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤
      1 / 2) : CompactTransport J J₀ A Δ := Classical.choice (by
  have hSkew : (↑J : PhaseMap n).adjoint = -↑J := by
    rw [hJ, ← show star (phaseMap n positionMomentumJ) =
      (phaseMap n positionMomentumJ).adjoint from rfl, ← map_star]
    rw [show star (positionMomentumJ : PhaseMatrix n) = positionMomentumJᵀ from
      conjTranspose_eq_transpose_of_trivial _, positionMomentumJ_transpose, map_neg]
  have hFrame := exists_differentiated_affine_frame (↑J : PhaseMap n) hSkew A Δ J₀ hStart hDefect
  dsimp only at hFrame
  obtain ⟨D, L, V, hL0, hVc, hData⟩ := hFrame
  let k := ‖(↑J : PhaseMap n)‖
  let N := ‖A‖ + ‖Δ‖
  let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * k * N * ‖Δ‖)
  let ℓ := N * Real.exp c
  let v := (‖Δ‖ + N * c) * Real.exp c
  have hBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤
        transportMajorant J J₀ A Δ := by
    obtain ⟨_, _, _, hL, hV⟩ := hData t ht
    have hg := gronwallBound_exp_le (show 0 ≤ c by positivity) ht.2
    have hℓ : ‖L t‖ ≤ ℓ := by
      calc
        ‖L t‖ = ‖A + (L t - A)‖ := congrArg norm (by abel)
        _ ≤ ‖A‖ + ‖L t - A‖ := norm_add_le _ _
        _ ≤ ‖A‖ + (N * gronwallBound 0 c c t + ‖Δ‖) := add_le_add (le_refl ‖A‖) hL
        _ = N * (1 + gronwallBound 0 c c t) := by dsimp only [N]; ring
        _ ≤ ℓ := mul_le_mul_of_nonneg_left hg (by positivity)
    change ‖V t‖ ≤ (‖Δ‖ + N * c) * (1 + gronwallBound 0 c c t) at hV
    have hv : ‖V t‖ ≤ v := hV.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    exact generator_le_of_bounds J J₀ (L t) (V t) hℓ hv
  have hF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : frameForm ↑J (L t) = J₀ :=
    (hData t ht).2.2.1
  have hV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt L (V t) t :=
    (hData t ht).2.1
  obtain ⟨P⟩ := exists_classicalPath J hJ J₀ L V (transportMajorant J J₀ A Δ) hF hV hVc hBound
  exact ⟨⟨D, L, V, hL0, fun t ht => (hData t ht).1, hF, hV, hVc, hBound, P⟩⟩)

namespace CompactTransport

variable {J : (PhaseMap n)ˣ} {J₀ : (E →L[ℝ] E)ˣ} {A Δ : Frame n E}
  (T : CompactTransport J J₀ A Δ)

private theorem one_mem_interval : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩

/-- The endpoint uses the actual compact frame followed by the same affine correction. -/
def correctedFrame : Frame n E := (A + Δ).comp (T.correction 1)

theorem frame_one : T.frame 1 = T.correctedFrame := by
  simpa only [correctedFrame, one_smul] using T.affine 1 one_mem_interval

theorem correctedFrame_form : frameForm ↑J T.correctedFrame = J₀ := by
  rw [← T.frame_one]
  exact T.preservesForm 1 one_mem_interval

theorem moves_to_correctedFrame : (phaseMap n (T.classical.matrix 1)).comp A = T.correctedFrame := by
  calc
    (phaseMap n (T.classical.matrix 1)).comp A =
        (phaseMap n (T.classical.matrix 1)).comp (T.frame 0) :=
      congrArg (fun B : Frame n E => (phaseMap n (T.classical.matrix 1)).comp B) T.initial.symm
    _ = T.frame 1 := T.classical.move 1 one_mem_interval
    _ = T.correctedFrame := T.frame_one

private theorem near_of_log {b : ℝ≥0} (hSmall : (b : ℝ) ≤ Real.log (3 / 2)) :
    gronwallBound 0 b b 1 < 1 :=
  near_of_half ((gronwallBound_le_half_iff b).mpr hSmall)

variable {c : Constants} (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (hSmall : (transportMajorant J J₀ A Δ : ℝ) ≤ Real.log (3 / 2))

/-- The literal endpoint of the ordered oscillator lift on the original physical Fock space. -/
def endpoint : Unitary x.H x.H := pathLift x e he ho T.classical (near_of_log hSmall) 1

/-- Both norm estimates for the same endpoint and the original physical number graph. -/
theorem endpoint_graph {δ : ℝ} (hRate : blockRate n (transportMajorant J J₀ A Δ) ≤ δ)
    (v : x.H.E) (G : ℝ) (hv : numberGraph x v G) :
    ‖T.endpoint x e he ho hSmall v - v‖ ≤ δ * G ∧
      ‖(T.endpoint x e he ho hSmall).symm v - v‖ ≤ δ * G :=
  graphComparison_of_blockRate T.classical x e he ho
    ((gronwallBound_le_half_iff _).mpr hSmall) T.generatorBound hRate v G hv

/-- The same endpoint carries every literal initial finite Weyl label
to the label of the corrected compact frame. -/
theorem endpoint_weyl (a : E) (v : x.H.E) :
    T.endpoint x e he ho hSmall (x.F.D (finiteLabel e (oscillatorLabel ((A a).ofLp))) v) =
      x.F.D (finiteLabel e (oscillatorLabel ((T.correctedFrame a).ofLp)))
        (T.endpoint x e he ho hSmall v) := by
  simpa only [endpoint, T.initial, T.frame_one] using
    pathLift_frame x e he ho T.classical (near_of_log hSmall) 1 one_mem_interval a v

/-- The physical Weyl label push holds when the supplied amplitudes
represent those same finite labels in the realization's convention. -/
theorem endpoint_physical (a : E) (z w : Label)
    (hz : ampLp (amplitude c.hbar z) = ampLp (finiteLabel e (oscillatorLabel ((A a).ofLp))))
    (hw : ampLp (amplitude c.hbar w) =
      ampLp (finiteLabel e (oscillatorLabel ((T.correctedFrame a).ofLp)))) (v : x.H.E) :
    T.endpoint x e he ho hSmall (x.F.D (amplitude c.hbar z) v) =
      x.F.D (amplitude c.hbar w) (T.endpoint x e he ho hSmall v) :=
  pathLift_physical x e he ho T.classical (near_of_log hSmall) 1 one_mem_interval a z w
    (by simpa only [T.initial] using hz) (by simpa only [T.frame_one] using hw) v

end CompactTransport

end QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
