import QG.Scalar.Laboratory.Paths.PathComparison
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Fields.Reconstruction.ReadingTransfer
import QG.Recognition.Generators

/-! The reached signed wait error on the fixed reset stock. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology ENNReal

namespace QG.Scalar.Laboratory.PathResidual
open QG.ScalarModel QG.ScalarModel.Paths QG.Boson QG.Recognition QG.Witness
open QG.Scalar.Laboratory.PathComparison

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L} {H : Hilbert}

private theorem left_mul (s : Canonical.Paths.Stored w R L) (A B : Op x.H) :
    s.J.left.pull (A * B) = s.J.left.pull A * s.J.left.pull B := by
  apply ContinuousLinearMap.ext_on s.J.full
  rintro _ ⟨u, v, rfl⟩
  simp only [mul_apply_eq_comp, s.J.first]

private def densityVector (ρ : State H) : Idle H ℕ :=
  ⟨ρ.vec, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    (by simpa using ρ.trace_one.summable)⟩

private def opRms (ρ : State H) (A : Op H) : ℝ := ‖amplify ℕ A (densityVector ρ)‖

private theorem opRms_sq (ρ : State H) (A : Op H) :
    (∑' n, ‖A (ρ.vec n)‖ ^ 2) = opRms ρ A ^ 2 :=
  (idleSquare (amplify ℕ A (densityVector ρ))).tsum_eq

private theorem opRms_add (ρ : State H) (A B : Op H) :
    opRms ρ (A + B) ≤ opRms ρ A + opRms ρ B := by
  have he : amplify ℕ (A + B) (densityVector ρ) =
      amplify ℕ A (densityVector ρ) + amplify ℕ B (densityVector ρ) :=
    lp.ext (funext fun _ => rfl)
  rw [opRms, he]
  exact norm_add_le _ _

private theorem opRms_unitary_left (ρ : State H) (U : Unitary H H) (T : Op H) :
    opRms ρ (unitaryOp U * T) = opRms ρ T := by
  have he : amplify ℕ (unitaryOp U * T) (densityVector ρ) =
      amplify ℕ (unitaryOp U) (amplify ℕ T (densityVector ρ)) := lp.ext (funext fun _ => rfl)
  rw [opRms, he]
  exact amplifyUnit U _

private theorem opRms_smul_unitary (ρ : State H) (a : ℂ) (U : Unitary H H) :
    opRms ρ (a • unitaryOp U) = ‖a‖ := by
  have he : amplify ℕ (a • unitaryOp U) (densityVector ρ) =
      a • amplify ℕ (unitaryOp U) (densityVector ρ) := lp.ext (funext fun _ => rfl)
  have hv : ‖densityVector ρ‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    exact (idleSquare (densityVector ρ)).unique ρ.trace_one
  rw [opRms, he, norm_smul]
  rw [show ‖amplify ℕ (unitaryOp U) (densityVector ρ)‖ = ‖densityVector ρ‖ from
    amplifyUnit U _, hv, mul_one]

private theorem opRms_read (ρ : State H) (T : Op H) :
    ρ.read (T.adjoint * T) = ((opRms ρ T ^ 2 : ℝ) : ℂ) := by
  have h := Complex.hasSum_ofReal.mpr (idleSquare (amplify ℕ T (densityVector ρ)))
  apply (readSum ρ (T.adjoint * T)).unique
  apply h.congr_fun
  intro n
  change ⟪ρ.vec n, (T.adjoint * T) (ρ.vec n)⟫_ℂ = ((‖T (ρ.vec n)‖ ^ 2 : ℝ) : ℂ)
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private theorem opRms_reduced (s : Canonical.Paths.Stored w R L) {ρ : State x.H}
    (hρ : Reduced s.J.left.pull s.blank ρ) (T : Op x.H) :
    opRms s.blank (s.J.left.pull T) = opRms ρ T := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  calc
    _ = s.blank.read ((s.J.left.pull T).adjoint * s.J.left.pull T) := (opRms_read _ _).symm
    _ = ρ.read (T.adjoint * T) := by rw [← pullAdjoint s.J.left.toOperation, ← left_mul, hρ]
    _ = _ := opRms_read _ _

private theorem opRms_le_of_square (ρ : State H) (T : Op H) {B : ℝ} (hB : 0 ≤ B)
    (hq : (∑' n, ‖T (ρ.vec n)‖ ^ 2) ≤ B ^ 2) : opRms ρ T ≤ B := by
  rw [opRms_sq] at hq
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp hq

private theorem phase_graph_bound (A : Spectrum H) {u v : H.E}
    (hv : Graph A.operator u v) (a E : ℝ) :
    ‖A.bounded (wave a) u - cis (a * E) • u‖ ≤ |a| * ‖v - E • u‖ := by
  by_cases ha : a = 0
  · subst a
    simp [waveZero, boundedOne, cis]
  let q : ℝ → ℝ := fun e => a * e
  have hq : Measurable q := by fun_prop
  let B : Spectrum H := (marginal A hq).spectral
  have hg : Graph B.operator u ((a : ℂ) • v) := by
    apply (marginalGraph A hq freqMeas _ _).mpr
    exact (scaledGraph A ha u v).mpr hv
  have h := QG.Scalar.Fields.spectral_phase_error B hg (a * E)
  have hsymbol : wave 1 ∘ q = wave a := by
    funext e
    simp [q, wave]
  change ‖(marginal A hq).spectral.bounded (wave 1) u - cis (a * E) • u‖ ≤ _ at h
  rw [marginalBounded A hq (waveBB 1), hsymbol] at h
  have he : (a : ℂ) • v - (a * E) • u = a • (v - E • u) := by
    rw [Complex.coe_smul, smul_sub, smul_smul]
  rw [he, norm_smul, Real.norm_eq_abs] at h
  exact h

/-- The physical noiseless load, with the same density decomposition as the
reached marginal of the reset blank. -/
def loaded (w : Field x) (l : Paths.Layout) (r L : ℝ) (ρ : State x.H) (i : Path) : State x.H where
  vec n := load w l r L 0 i (ρ.vec n)
  trace_one := by simpa only [LinearIsometryEquiv.norm_map] using ρ.trace_one

/-- The reducing graph premise on the actual no-error loaded density.
The center is the target branch energy multiplied by the load scale. -/
def NoiselessGraph (w : Field x) (l : Paths.Layout) (r L : ℝ) (ρ : State x.H)
    (i : Path) (δ : ℝ) : Prop :=
  appliesRms (loaded w l r L ρ i) x.D.energy.operator (L * energy x l r i) (L * δ)

private theorem phase_wait (t E : ℝ) : forward c.hbar t E = cis ((-t / c.hbar) * E) := by
  rw [forwardWave]
  rfl

private theorem centered_op_rms (ρ : State x.H) (w : Field x) (l : Paths.Layout) (r L : ℝ)
    (i : Path) {δ : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (g : NoiselessGraph w l r L ρ i δ)
    (t : ℝ) :
    opRms ρ (unitaryOp (x.wait t) * unitaryOp (load w l r L 0 i) -
      forward c.hbar t (L * energy x l r i) • unitaryOp (load w l r L 0 i)) ≤
        (|t| / c.hbar) * (L * δ) := by
  obtain ⟨v, hv, hvs⟩ := g
  let a := -t / c.hbar
  let m := L * energy x l r i
  let u := (loaded w l r L ρ i).vec
  let A := unitaryOp (x.wait t) * unitaryOp (load w l r L 0 i) -
    forward c.hbar t m • unitaryOp (load w l r L 0 i)
  have hvs_finite : (∑' n, ENNReal.ofReal (‖v n - m • u n‖ ^ 2)) < ⊤ :=
    hvs.trans_lt ENNReal.ofReal_lt_top
  have hs : Summable (fun n => ‖v n - m • u n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal hvs_finite.ne
  have hs_le : (∑' n, ‖v n - m • u n‖ ^ 2) ≤ (L * δ) ^ 2 := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvs
    rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at he
  have ha : |a| = |t| / c.hbar := by simp [a, abs_div, abs_of_pos c.quantum]
  change opRms ρ A ≤ _
  apply opRms_le_of_square _ _
    (mul_nonneg (div_nonneg (abs_nonneg _) c.quantum.le) (mul_nonneg hL.le hδ))
  calc
    _ ≤ ∑' n, |a| ^ 2 * ‖v n - m • u n‖ ^ 2 := by
      apply (idleSquare (amplify ℕ A (densityVector ρ))).summable.tsum_le_tsum
        (fun n => ?_) (hs.mul_left (|a| ^ 2))
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      change ‖x.wait t (u n) - forward c.hbar t m • u n‖ ≤ _
      rw [phase_wait, Realized.wait, x.D.wait, forwardWave]
      exact phase_graph_bound _ (hv n) a m
    _ ≤ _ := by
      rw [tsum_mul_left, mul_pow, ← ha]
      exact mul_le_mul_of_nonneg_left hs_le (sq_nonneg _)

private theorem norm_timing_phase (hL : 0 < L) (b τ E : ℝ) :
    ‖forward c.hbar (τ / L + b) (L * E) - forward c.hbar τ E‖ ≤
      |L * b| * |E| / c.hbar := by
  let p := (-τ / c.hbar) * E
  let q := (-(L * b) / c.hbar) * E
  rw [phase_wait, phase_wait, show (-(τ / L + b) / c.hbar) * (L * E) = p + q by
    dsimp [p, q]
    field_simp [hL.ne', c.quantum.ne']
    ring]
  change ‖cis (p + q) - cis p‖ ≤ _
  rw [show cis (p + q) = cis p * cis q by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add],
    ← mul_sub_one, norm_mul, show ‖cis p‖ = 1 from Complex.norm_exp_I_mul_ofReal p, one_mul]
  have hq : ‖cis q - 1‖ ≤ ‖q‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs, show |q| = |L * b| * |E| / c.hbar by
    simp [q, abs_mul, abs_div, abs_of_pos c.quantum]
    ring] at hq
  exact hq

set_option maxHeartbeats 350000 in
/-- The reached comparison uses the physical energy graph on the noiseless
loaded marginal. Preparation and clock errors enter separately in norm. -/
theorem wait_residual_le (s : Canonical.Paths.Stored w R L) {ρ : State x.H}
    (hρ : Reduced s.J.left.pull s.blank ρ) (hL : 0 < L)
    (h : Path → Test) (b τ : ℝ) (i : Path) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (graph : NoiselessGraph w l r L ρ i δ)
    (prep : (∑' n, ‖(load w l r L h i) (ρ.vec n) -
        (load w l r L 0 i) (ρ.vec n)‖ ^ 2) ≤ ε ^ 2) :
    (∑' n, ‖waitResidual s h (τ / L + b) τ i (s.blank.vec n)‖ ^ 2) ≤
      (ε + (|τ + L * b| * δ + |L * b| * |energy x l r i|) / c.hbar) ^ 2 := by
  let t := τ / L + b
  let E := energy x l r i
  let U := unitaryOp (x.wait t)
  let A := unitaryOp (load w l r L h i)
  let B := unitaryOp (load w l r L 0 i)
  let a := forward c.hbar t (L * E)
  let θ := forward c.hbar τ E
  have pull : waitResidual s h t τ i = s.J.left.pull (U * A - θ • B) := by
    simp only [waitResidual, map_sub, map_smul, U, A, θ, E, B]
  have decompose : U * A - θ • B =
      U * (A - B) + (U * B - a • B) + (a - θ) • B := by
    rw [mul_sub, sub_smul]
    abel
  have ht : |t| * L = |τ + L * b| := by
    calc
      |t| * L = |t * L| := by rw [abs_mul, abs_of_pos hL]
      _ = |τ + L * b| := by
        congr 1
        dsimp [t]
        field_simp [hL.ne']
  have hmain : opRms ρ (U * B - a • B) ≤ |τ + L * b| * δ / c.hbar := by
    have h := centered_op_rms ρ w l r L i hδ hL graph t
    have he : |t| / c.hbar * (L * δ) = |τ + L * b| * δ / c.hbar := by
      rw [← ht]
      ring
    exact h.trans_eq he
  have hprep : opRms ρ (A - B) ≤ ε :=
    opRms_le_of_square ρ (A - B) hε prep
  have htiming : ‖a - θ‖ ≤ |L * b| * |E| / c.hbar :=
    norm_timing_phase hL b τ E
  let T := U * A - θ • B
  have hp : opRms ρ T ≤
      ε + (|τ + L * b| * δ + |L * b| * |E|) / c.hbar := calc
    opRms ρ T =
        opRms ρ (U * (A - B) + (U * B - a • B) + (a - θ) • B) :=
      congrArg (opRms ρ) decompose
    _ ≤ opRms ρ (U * (A - B) + (U * B - a • B)) + opRms ρ ((a - θ) • B) :=
      opRms_add ρ _ _
    _ ≤ (opRms ρ (A - B) + opRms ρ (U * B - a • B)) + ‖a - θ‖ := by
      rw [← opRms_unitary_left ρ (x.wait t) (A - B),
        ← opRms_smul_unitary ρ (a - θ) (load w l r L 0 i)]
      exact add_le_add (opRms_add ρ (U * (A - B)) (U * B - a • B)) le_rfl
    _ ≤ ε + |τ + L * b| * δ / c.hbar + |L * b| * |E| / c.hbar :=
      add_le_add (add_le_add hprep hmain) htiming
    _ = _ := by ring
  change (∑' n, ‖waitResidual s h t τ i (s.blank.vec n)‖ ^ 2) ≤ _
  rw [pull, opRms_sq s.blank (s.J.left.pull T), opRms_reduced s hρ T]
  exact pow_le_pow_left₀ (show 0 ≤ opRms ρ T from norm_nonneg _) hp 2

/-- The same bound compares the complete output channels once the normalized
flight and the exact unwaited export are supplied. -/
theorem comparison_of_graph (s : Canonical.Paths.Stored w R L) {ρ : State x.H}
    (hρ : Reduced s.J.left.pull s.blank ρ) (hL : 0 < L)
    {h : Path → Test} {b τ δ ε M : ℝ}
    (hn : QG.Scalar.Laboratory.PathChannels.Normalized s h (τ / L + b)) (ready : ExportOnLoads s)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (energyBound : ∀ i, |energy x l r i| ≤ M)
    (graph : ∀ i, NoiselessGraph w l r L ρ i δ)
    (prep : ∀ i, (∑' n, ‖(load w l r L h i) (ρ.vec n) -
        (load w l r L 0 i) (ρ.vec n)‖ ^ 2) ≤ ε ^ 2) :
    ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
      QG.Scalar.Laboratory.PathTrials.FlightLaw ports actual.pull h (τ / L + b) ∧
      QG.Scalar.Laboratory.PathTrials.TargetLaw ports ideal.pull τ ∧
      ErrorLE actual.pull ideal.pull (4 * (ε + (|τ + L * b| * δ + |L * b| * M) / c.hbar)) := by
  have hbar : 0 ≤ c.hbar := c.quantum.le
  apply exists_comparison_of_wait_residual s
    (ζ := ε + (|τ + L * b| * δ + |L * b| * M) / c.hbar) hn ready (by positivity)
  intro i
  apply (wait_residual_le s hρ hL h b τ i hδ hε (graph i) (prep i)).trans
  apply pow_le_pow_left₀ (by positivity) _ 2
  have hj := mul_le_mul_of_nonneg_left (energyBound i) (abs_nonneg (L * b))
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hj) c.quantum.le)

end QG.Scalar.Laboratory.PathResidual
