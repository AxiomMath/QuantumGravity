import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining
import QG.Scalar.Fields.Returns.Closing.RareReturnWickKernel
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear
import QG.Scalar.Laboratory.Resets.CubicPhaseDerivative

/-! The receipt Wick increment, its infinitesimal quadratic and ordinary-energy graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Binding.ReceiptWickGradient

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson QG.Scalar.Laboratory QG.Spectral
open QG.Recognition (wave waveNorm graphMem)
open ReceiptWhiteProjection (whiteSpan)
open ReceiptCubicSquare (difference difference_swap₁ difference_swap₂)
open Boson.Removal (MomentumPair costPlane)
open private affinePart affine_action from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private integral_firstLeg from QG.Boson.Removal.Spin
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct

set_option maxHeartbeats 900000

variable {c : Constants} (A : Shear c) (b : WhiteBasis)

/-- The derivative of the actual contracted cubic on one original Gaussian cylinder. -/
theorem finite_directional_derivative (P : realFrameSpace →L[ℝ] realFrameSpace) {n : ℕ}
    (x : Fin n → ℝ) (d : realFrameSpace) :
    let C (i j k : Fin n) := difference A P (b i.val) (b j.val) (b k.val)
    HasDerivAt (fun t : ℝ => wickCubic C (x + t • readout b n d))
      (3 * ∑ i, readout b n d i * wickQuad (C i) x) 0 := by
  exact wickCubic_hasDerivAt _ ⟨fun i j k => difference_swap₁ A P (b i.val) (b j.val) (b k.val),
    fun i j k => difference_swap₂ A P (b i.val) (b j.val) (b k.val)⟩ x (readout b n d)

/-- The full gradient on each original cylinder has the exact variance-one
Gaussian square mass. -/
theorem finite_gradient_mass (P : realFrameSpace →L[ℝ] realFrameSpace) (n : ℕ) :
    let C (i j k : Fin n) := difference A P (b i.val) (b j.val) (b k.val)
    (∑ i, ∫ x, (3 * wickQuad (C i) x)^2 ∂gaussLaw 0) =
      18 * ∑ i, ∑ j, ∑ k, C i j k ^ 2 :=
  wickCubic_gradient_sq _ ⟨fun i j k => difference_swap₁ A P (b i.val) (b j.val) (b k.val),
    fun i j k => difference_swap₂ A P (b i.val) (b j.val) (b k.val)⟩

/-- The finite Wick increment has a centered quadratic, a linear coefficient,
and a scalar coefficient. This expansion is in the original white coordinates. -/
theorem increment_poly (d : realFrameSpace) {n : ℕ} (x : Fin n → ℝ) :
    (A.form d).poly b n x =
      (A.form d).quadraticPart.poly b n x + 3 * A.A d d (assemble b x) + A.A d d d := by
  simp only [WickForm.poly_eq, WickForm.quadraticPart, A.form_L, A.form_r, zero_apply, add_zero]
  ring

/-- The linear and scalar terms are quadratic and cubic in a real displacement
strength, while the centered quadratic is linear in that strength. -/
theorem increment_poly_smul (t : ℝ) (d : realFrameSpace) {n : ℕ} (x : Fin n → ℝ) :
    (A.form (t • d)).poly b n x = t * (A.form d).quadraticPart.poly b n x +
      t ^ 2 * (3 * A.A d d (assemble b x)) + t ^ 3 * A.A d d d := by
  obtain ⟨hB, hL, hr⟩ := A.moment_coeff t d (assemble b x) (assemble b x)
  have hdiag (i : Fin n) : (A.form (t • d)).B (b i.val) (b i.val) =
      t * (A.form d).B (b i.val) (b i.val) := (A.moment_coeff t d _ _).1
  simp only [WickForm.poly_eq, WickForm.quadraticPart, hB, hL, hr, hdiag,
    zero_apply, add_zero, smul_apply, smul_eq_mul, A.form_L, A.form_r,
    ← Finset.mul_sum]
  ring

variable {x : Realized c} {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}

/-- The strong increment group is the exact correction to ordinary displacement
under the canonical receipt phase, with time `-1 / ħ`. -/
theorem swap_phase_increment (S : Sectors x.H)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    {L : Catch s R T a₀ a₁} {H : Harmonics} (hR : 0 < R) (W : Swap x H L)
    (hP : W.P = ReceiptWhiteProjection.project L c H hR)
    {f : Amp} (hf : Amplitude f) (hs : shift f ∈ whiteSpan L c H hR) (v : x.H.E) :
    W.phase (x.J (S.displacement f (ordinary x (W.phase.symm v)))) =
      x.J (S.displacement f ((A.form (shift f)).action S b (-1 / c.hbar) (ordinary x v))) := by
  rw [ReceiptWickIntertwining.swap_phase_conjugates A b S hCut hBasis hJoint hR W hP hf hs,
    A.W_apply, Shear.twist]

/-- Along any retained ray the displayed phase is exact, including its signed
coherent drift and scalar. The quadratic is a fixed strongly continuous group. -/
theorem swap_phase_increment_ray (S : Sectors x.H)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    {L : Catch s R T a₀ a₁} {H : Harmonics} (hR : 0 < R) (W : Swap x H L)
    (hP : W.P = ReceiptWhiteProjection.project L c H hR)
    {f : Amp} (hf : Amplitude f) (hs : shift f ∈ whiteSpan L c H hR) (t : ℝ) (v : x.H.E) :
    let g := (t : ℂ) • f
    let P := A.form (shift f)
    let τ := -1 / c.hbar
    W.phase (x.J (S.displacement g (ordinary x (W.phase.symm v)))) =
      x.J (S.displacement g (wave τ (t ^ 3 * P.r) •
        S.M (t ^ 2 • P.drift τ) (P.quadraticPart.action S b (τ * t) (ordinary x v)))) := by
  dsimp only
  have hspan : shift ((t : ℂ) • f) ∈ whiteSpan L c H hR := by
    rw [shift_smul t hf]
    exact (whiteSpan L c H hR).smul_mem t hs
  rw [swap_phase_increment A b S hCut hBasis hJoint hR W hP (amplitude_smul _ hf) hspan,
    WickForm.action_split, A.wick_drift_smul hf, A.wick_quadratic_smul S b hf]
  congr 3
  rw [shift_smul t hf]
  rw [(A.moment_coeff t (shift f) (shift f) (shift f)).2.2]

/-- The unscaled pair kernel obtained from the cubic shear by contracting its
first leg against the deterministic white shift. -/
def contractedPair (K : Shell 3 → Spins 3 → ℂ) (d : realFrameSpace) (i : Spins 3) :
    MomentumPair → ℂ := firstLeg (i 0) (fun k => K k i) (frameRep d)

/-- The actual shear supplies one common Cartesian kernel for all shifts.
The weighted integrability and size of its contractions enter the graph bounds separately. -/
theorem exists_cartesian_kernel :
    ∃ K : Shell 3 → Spins 3 → ℂ, (∀ i, Measurable fun k => K k i) ∧
      (∀ k i, A.cut.weight k = 0 → K k i = 0) ∧
      ∀ d u v : realFrameSpace, A.A d u v = ∑ i : Spins 3,
        (∫ p, contractedPair K d i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
  obtain ⟨_, K, _, hK, _, _, _, hCut, hEval⟩ := QG.Scalar.Fields.rareReturn_supported_shear A
  refine ⟨K, hK, hCut, fun d u v => ?_⟩
  rw [hEval, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.re (integral_firstLeg (i 0) (i 1) (i 2) (fun k => K k i)
    (frameRep d) (frameRep u) (frameRep v)).symm

private theorem costPlane_triple (m : ℕ) (K : MomentumPair → ℂ) :
    costPlane m (fun p => 3 * K p) = fun p => 3 * costPlane m K p := by
  funext p
  simp only [costPlane, mul_assoc]

/-- Ordinary-energy graph control of the actual centered increment, from
Cartesian kernels representing the shear contraction. Constants depend on the
energy scale and order, uniformly over the shift and supplied kernels. -/
theorem centered_graphControl {H : Hilbert} (S : Sectors H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (b : WhiteBasis) (d : realFrameSpace)
      (K : Spins 3 → MomentumPair → ℂ) (D : ℕ → ℝ), (∀ m, 0 ≤ D m) →
      (∀ u v, A.A d u v = ∑ i : Spins 3,
        (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) →
      (∀ i, MemLp (K i) 2 volume) → (∀ m i, MemLp (costPlane (m+1) (K i)) 2 volume) →
      (∀ m i, (∫ p, ‖costPlane (m+1) (K i) p‖ ^ 2) ≤ (D m)^2) →
      (A.form d).quadraticPart.GraphControl S b (S.fock c.hbar).energy (fun m => C m * D m) := by
  obtain ⟨C, hC, hWorld⟩ := WickForm.graphControl_of_weighted_planes c.quantum S
  refine ⟨fun m => 3 * C m, fun m => mul_pos (by norm_num) (hC m), ?_⟩
  intro b d K D hD hEval hK hCost hNorm
  let P := (A.form d).quadraticPart
  let K₃ (i : Spins 3) (p : MomentumPair) := (3 : ℂ) * K i p
  have hEval₃ (u v : realFrameSpace) : P.B u v = ∑ i : Spins 3,
      (∫ p, K₃ i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
    change (A.form d).B u v = _
    rw [A.form_B, hEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [K₃, mul_assoc, integral_const_mul, Complex.mul_re]
    norm_num
  have hCost₃ (m : ℕ) (i : Spins 3) : MemLp (costPlane (m+1) (K₃ i)) 2 volume := by
    change MemLp (costPlane (m+1) (fun p => 3 * K i p)) 2 volume
    rw [costPlane_triple]
    exact (hCost m i).const_mul 3
  have hNorm₃ (m : ℕ) (i : Spins 3) :
      (∫ p, ‖costPlane (m+1) (K₃ i) p‖ ^ 2) ≤ (3 * D m)^2 := by
    change (∫ p, ‖costPlane (m+1) (fun p => 3 * K i p) p‖ ^ 2) ≤ _
    rw [costPlane_triple]
    simp only [norm_mul, Complex.norm_ofNat, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hNorm m i) (sq_nonneg 3)
  have h := hWorld b P K₃ (fun m => 3 * D m) rfl rfl (fun m => by positivity [hD m])
    hEval₃ (fun i => (hK i).const_mul 3) hCost₃ hNorm₃
  rw [show (fun m => 3 * C m * D m) = (fun m => C m * (3 * D m)) from
    funext (fun m => by ring)]
  exact h

/-- The linear part of the increment with no constant term. -/
def linearPart (P : WickForm) : WickForm := affinePart P.L 0

private theorem linearPart_action {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (P : WickForm) (t : ℝ) (v : H.E) : (linearPart P).action S b t v = S.M (P.drift t) v := by
  rw [linearPart, affine_action]
  simp only [wave, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul, WickForm.drift]

/-- The exact finite-strength Wick group splits into a centered quadratic at
linear time, the coherent drift at quadratic time, and the cubic scalar phase. -/
theorem ray_increment_action {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f)
    (t τ : ℝ) (v : H.E) :
    let P := A.form (shift f)
    (A.form (shift ((t : ℂ) • f))).action S b τ v = wave τ (t ^ 3 * P.r) •
      (linearPart P).action S b (τ * t ^ 2) (P.quadraticPart.action S b (τ * t) v) := by
  dsimp only
  rw [WickForm.action_split, A.wick_drift_smul hf, A.wick_quadratic_smul S b hf, linearPart_action]
  have hr : (A.form (shift ((t : ℂ) • f))).r = t ^ 3 * (A.form (shift f)).r := by
    rw [shift_smul t hf, (A.moment_coeff t (shift f) (shift f) (shift f)).2.2]
  rw [hr]
  have hd : t ^ 2 • (A.form (shift f)).drift τ = (A.form (shift f)).drift (τ * t ^ 2) := by
    simp only [WickForm.drift, smul_smul]
    congr 1
    ring
  rw [hd]

/-- Weighted Riesz labels give the affine part the same maximal ordinary-energy
graph interface as the centered quadratic. -/
theorem linear_graphControl {H : Hilbert} (S : Sectors H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (b : WhiteBasis) (d : realFrameSpace),
      let P := A.form d
      (∀ m, Amplitude (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))) →
      (linearPart P).GraphControl S b (S.fock c.hbar).energy
        (fun m => C m * normAmp (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))) := by
  obtain ⟨C, hC, hWorld⟩ := WickForm.linear_graphControl S c.quantum
  exact ⟨C, hC, fun b d h => hWorld b (linearPart (A.form d)) rfl rfl h⟩

/-- Full increment propagation in the ordinary shifted energy graph. The
quadratic and linear graph costs enter with their exact times. -/
theorem ray_increment_graph_bound {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f)
    (Kq Kl : ℕ → ℝ) (t τ : ℝ) (m : ℕ) {v y : H.E}
    (hq : (A.form (shift f)).quadraticPart.GraphControl S b (S.fock c.hbar).energy Kq)
    (hl : (linearPart (A.form (shift f))).GraphControl S b (S.fock c.hbar).energy Kl)
    (hy : Graph ((S.fock c.hbar).energy.power m) v y) :
    (S.fock c.hbar).energy.graphBound m ((A.form (shift ((t : ℂ) • f))).action S b τ v)
      (Real.exp (Kq m * |τ * t| + Kl m * |τ * t ^ 2|) * ‖y‖) := by
  let E := (S.fock c.hbar).energy
  let P := A.form (shift f)
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨z, hz, hzB⟩ := hq.action_bound hE m (τ * t) hy
  obtain ⟨w, hw, hwB⟩ := hl.action_bound hE m (τ * t ^ 2) hz
  rw [ray_increment_action A b S hf]
  refine ⟨wave τ (t ^ 3 * P.r) • w, graphMem.mpr
    ((E.power m).graph.smul_mem _ (graphMem.mp hw)), ?_⟩
  rw [norm_smul, waveNorm, one_mul, Real.exp_add, mul_comm (Real.exp (Kq m * |τ*t|)), mul_assoc]
  exact hwB.trans (mul_le_mul_of_nonneg_left hzB (Real.exp_nonneg _))

/-- On the common Stone domain the infinitesimal increment is exactly the
centered quadratic. The signed drift and scalar make no first-order contribution. -/
theorem ray_increment_hasDerivAt {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f)
    (τ : ℝ) {v y z : H.E}
    (hq : Graph ((A.form (shift f)).quadraticPart.stoneSpectrum S b).operator v y)
    (hl : Graph ((linearPart (A.form (shift f))).stoneSpectrum S b).operator v z) :
    HasDerivAt (fun t : ℝ => (A.form (shift ((t : ℂ) • f))).action S b τ v)
      (τ • (Complex.I • y)) 0 := by
  let P := A.form (shift f)
  let U (t : ℝ) := (linearPart P).action S b (τ * t ^ 2)
  let V (t : ℝ) := P.quadraticPart.action S b (τ * t) v
  have htQ : HasDerivAt (fun t : ℝ => τ * t) τ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul τ
  have htL : HasDerivAt (fun t : ℝ => τ * t ^ 2) 0 0 := by
    simpa only [Pi.pow_apply, Nat.reduceSub, pow_one, mul_zero, zero_mul] using
      ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul τ
  have hV : HasDerivAt V (τ • (Complex.I • y)) 0 := by
    have h := ((stoneAlong (P.quadraticPart.stone_action S b) hq (τ * 0)).2).scomp 0 htQ
    simpa only [V, mul_zero, WickForm.action_zero, Function.comp_def, smul_eq_mul] using h
  have hU : HasDerivAt (fun t => U t (V 0)) 0 0 := by
    have h := ((stoneAlong ((linearPart P).stone_action S b) hl (τ * (0 : ℝ)^2)).2).scomp 0 htL
    simpa only [U, V, mul_zero, WickForm.action_zero, Function.comp_def, zero_smul] using h
  have hUc (w : H.E) : ContinuousAt (fun t => U t w) 0 :=
    (((linearPart P).continuous_action S b w).comp (by fun_prop)).continuousAt
  have hProd : HasDerivAt (fun t => U t (V t)) (τ • (Complex.I • y)) 0 := by
    simpa only [U, zero_pow (by decide : 2 ≠ 0), mul_zero, WickForm.action_zero, zero_add] using
      moving_action_derivative U hUc hV hU
  have hPhase : HasDerivAt (fun t : ℝ => wave τ (t ^ 3 * P.r)) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => τ * (t ^ 3 * P.r)) 0 0 := by
      simpa only [Pi.pow_apply, Nat.reduceSub, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
        (((hasDerivAt_id' (0 : ℝ)).pow 3).mul_const P.r).const_mul τ
    simpa only [wave, Complex.ofReal_zero, mul_zero, zero_mul] using
      (h.ofReal_comp.const_mul Complex.I).cexp
  have h := hPhase.smul hProd
  simp only [wave, zero_pow (by decide : 3 ≠ 0), zero_mul, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, zero_smul, one_smul, add_zero] at h
  convert h using 1
  funext t
  exact ray_increment_action A b S hf t τ v

/-- The ordinary first-energy graph is a common domain for the increment
derivative whenever the two weighted graph controls are supplied. -/
theorem ray_increment_hasDerivAt_on_energy {H : Hilbert} (S : Sectors H) {f : Amp}
    (hf : Amplitude f) (Kq Kl : ℕ → ℝ) (τ : ℝ) {v u : H.E}
    (hq : (A.form (shift f)).quadraticPart.GraphControl S b (S.fock c.hbar).energy Kq)
    (hl : (linearPart (A.form (shift f))).GraphControl S b (S.fock c.hbar).energy Kl)
    (hu : Graph ((S.fock c.hbar).energy.power 1) v u) :
    ∃ y, Graph ((A.form (shift f)).quadraticPart.stoneSpectrum S b).operator v y ∧
      HasDerivAt (fun t : ℝ => (A.form (shift ((t : ℂ) • f))).action S b τ v)
        (τ • (Complex.I • y)) 0 := by
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hv := (Boson.Removal.graphInverse_iff hE 1 v u).mp (by simpa only [Nat.cast_one] using hu)
  obtain ⟨Q, _, _, _, _, _, hQ, _, _⟩ := hq 0
  obtain ⟨J, _, _, _, _, _, hJ, _, _⟩ := hl 0
  have hqv := hv.symm ▸ hQ u
  have hlv := hv.symm ▸ hJ u
  exact ⟨Q u, hqv, ray_increment_hasDerivAt A b S hf τ hqv hlv⟩

/-- In the actual receipt conjugation, removing the ordinary Weyl action
leaves the centered Wick generator at the physical sign on the first-energy graph. -/
theorem swap_corrected_phase_hasDerivAt (S : Sectors x.H)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    {L : Catch s R T a₀ a₁} {H : Harmonics} (hR : 0 < R) (W : Swap x H L)
    (hP : W.P = ReceiptWhiteProjection.project L c H hR)
    {f : Amp} (hf : Amplitude f) (hs : shift f ∈ whiteSpan L c H hR)
    (Kq Kl : ℕ → ℝ) {v u : x.H.E}
    (hq : (A.form (shift f)).quadraticPart.GraphControl S b (S.fock c.hbar).energy Kq)
    (hl : (linearPart (A.form (shift f))).GraphControl S b (S.fock c.hbar).energy Kl)
    (hu : Graph ((S.fock c.hbar).energy.power 1) (ordinary x v) u) :
    ∃ y, Graph ((A.form (shift f)).quadraticPart.stoneSpectrum S b).operator (ordinary x v) y ∧
      HasDerivAt (fun t : ℝ =>
        let g := (t : ℂ) • f
        (S.displacement g).symm (ordinary x
          (W.phase (x.J (S.displacement g (ordinary x (W.phase.symm v)))))))
        ((-1 / c.hbar : ℝ) • (Complex.I • y)) 0 := by
  obtain ⟨y, hy, h⟩ := ray_increment_hasDerivAt_on_energy A b S hf Kq Kl (-1 / c.hbar) hq hl hu
  refine ⟨y, hy, ?_⟩
  convert h using 1
  funext t
  dsimp only
  have hspan : shift ((t : ℂ) • f) ∈ whiteSpan L c H hR := by
    rw [shift_smul t hf]
    exact (whiteSpan L c H hR).smul_mem t hs
  rw [swap_phase_increment A b S hCut hBasis hJoint hR W hP (amplitude_smul _ hf) hspan]
  simp only [ordinary, LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Binding.ReceiptWickGradient
