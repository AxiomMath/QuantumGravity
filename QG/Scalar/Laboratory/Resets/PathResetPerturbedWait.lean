import QG.Scalar.Laboratory.Paths.PathWaitLimit
import QG.Scalar.Laboratory.Resets.PathResetStoredWait

/-! The signed wait comparison on a stored family under `Paths.ErrorClass`. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Recognition Witness Records Oscillator Approximation
open PathComparison PathTrials

open private opRms opRms_sq opRms_reduced opRms_le_of_square opRms_add opRms_unitary_left
  opRms_smul_unitary phase_wait norm_timing_phase from QG.Scalar.Laboratory.Paths.PathResidual

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

/-- Add the preparation and clock errors to an exact noiseless comparison
at the shifted rescaled time. All three terms act on the same blank. -/
theorem waitResidual_le_of_noiseless (s : Canonical.Paths.Stored w R L) {ρ : State x.H}
    (hρ : Reduced s.J.left.pull s.blank ρ) (hL : 0 < L)
    (h : Path → Test) (b τ : ℝ) (i : Path) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (noiseless : (∑' n, ‖waitResidual s 0 ((τ + L * b) / L) (τ + L * b) i
      (s.blank.vec n)‖ ^ 2) ≤ η ^ 2)
    (prep : (∑' n, ‖load w l r L h i (ρ.vec n) - load w l r L 0 i (ρ.vec n)‖ ^ 2) ≤ ε ^ 2) :
    (∑' n, ‖waitResidual s h (τ / L + b) τ i (s.blank.vec n)‖ ^ 2) ≤
      (ε + η + |L * b| * |energy x l r i| / c.hbar) ^ 2 := by
  let t := τ / L + b
  let E := energy x l r i
  let U := unitaryOp (x.wait t)
  let A := unitaryOp (load w l r L h i)
  let B := unitaryOp (load w l r L 0 i)
  let a := forward c.hbar (τ + L * b) E
  let θ := forward c.hbar τ E
  have hTime : (τ + L * b) / L = t := by
    dsimp [t]
    rw [add_div, mul_comm L b, mul_div_cancel_right₀ _ hL.ne']
  have hPhase : forward c.hbar t (L * E) = a := by
    rw [phase_wait, show a = cis ((-(τ + L * b) / c.hbar) * E) from phase_wait _ _]
    congr 1
    dsimp [t]
    field_simp [hL.ne', c.quantum.ne']
  have hClock : ‖a - θ‖ ≤ |L * b| * |E| / c.hbar := by
    rw [← hPhase]
    exact norm_timing_phase hL b τ E
  have hExact : opRms ρ (U * B - a • B) ≤ η := by
    apply opRms_le_of_square ρ _ hη
    rw [opRms_sq, ← opRms_reduced s hρ, ← opRms_sq]
    simpa only [waitResidual, map_sub, map_smul, hTime, U, B, a, E] using noiseless
  have hPrep : opRms ρ (A - B) ≤ ε :=
    opRms_le_of_square ρ _ hε prep
  have hPull : waitResidual s h t τ i = s.J.left.pull (U * A - θ • B) := by
    simp only [waitResidual, map_sub, map_smul, U, A, θ, E, B]
  have hSum : U * A - θ • B = U * (A - B) + (U * B - a • B) + (a - θ) • B := by
    rw [mul_sub, sub_smul]
    abel
  have hBound : opRms ρ (U * A - θ • B) ≤ ε + η + |L * b| * |E| / c.hbar := calc
    _ = opRms ρ (U * (A - B) + (U * B - a • B) + (a - θ) • B) := congrArg (opRms ρ) hSum
    _ ≤ opRms ρ (U * (A - B) + (U * B - a • B)) + opRms ρ ((a - θ) • B) :=
      opRms_add ρ _ _
    _ ≤ (opRms ρ (A - B) + opRms ρ (U * B - a • B)) + ‖a - θ‖ := by
      rw [← opRms_unitary_left ρ (x.wait t) (A - B),
        ← opRms_smul_unitary ρ (a - θ) (load w l r L 0 i)]
      exact add_le_add (opRms_add ρ _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hPrep hExact) hClock
  change (∑' n, ‖waitResidual s h t τ i (s.blank.vec n)‖ ^ 2) ≤ _
  rw [hPull, opRms_sq s.blank, opRms_reduced s hρ]
  exact pow_le_pow_left₀ (norm_nonneg _) hBound 2

namespace PathWaitLimit

/-- An exact noiseless residual estimate on the `T+1` window suffices for
the actual prepared and clock-shifted comparison on the `T` window.
The resulting channels retain the actual flight law and the ideal law
on the same output split, including the erasure flags. -/
theorem eventually_comparison_on_waits_of_noiseless (w : Field x) (R : Reset l r c)
    (family : ∀ d > (8 : ℝ), Canonical.Paths.Stored w R d)
    {L : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ} (he : ErrorClass L h b)
    (stock : ∀ n, 8 < L n → State x.H)
    (hStock : ∀ᶠ n in atTop, ∀ p : 8 < L n,
      Reduced (family (L n) p).J.left.pull (family (L n) p).blank (stock n p))
    (T : ℝ)
    (hExact : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < L n) (i : Path) (σ : ℝ),
      |σ| ≤ T + 1 →
        let s := family (L n) p
        (∑' j, ‖waitResidual s 0 (σ / L n) σ i (s.blank.vec j)‖ ^ 2) ≤ ε ^ 2) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < L n) (τ : ℝ), |τ| ≤ T →
      let s := family (L n) p
      ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
        FlightLaw ports actual.pull (h n) (τ / L n + b n) ∧
        TargetLaw ports ideal.pull τ ∧ ErrorLE actual.pull ideal.pull ε := by
  intro ε hε
  let M := ∑ i : Path, |energy x l r i|
  have hE (i : Path) : |energy x l r i| ≤ M :=
    Finset.single_le_sum (fun j _ => abs_nonneg (energy x l r j)) (Finset.mem_univ i)
  have ht : Tendsto (fun n => |L n * b n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp he.2.1
  have hClock : Tendsto (fun n => |L n * b n| * M / c.hbar) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (ht.mul_const M).div_const c.hbar
  have hSmall : 0 < ε / 12 := by positivity
  filter_upwards [hStock, hExact (ε / 12) hSmall,
    PathPreparation.eventually_preparation_error w R he hSmall,
    PathOrthogonality.eventually_normalized w R he, ht.eventually_lt_const zero_lt_one,
    hClock.eventually_lt_const hSmall] with n hs hExact hPrep hNorm hb hClock p τ hτ
  let s := family (L n) p
  have hWindow : |τ + L n * b n| ≤ T + 1 := (abs_add_le ..).trans (add_le_add hτ hb.le)
  have hResidual (i : Path) :
      (∑' j, ‖waitResidual s (h n) (τ / L n + b n) τ i (s.blank.vec j)‖ ^ 2) ≤ (ε / 4) ^ 2 := by
    refine (waitResidual_le_of_noiseless s (hs p) (by linarith) (h n) (b n) τ i
      hSmall.le hSmall.le (hExact p i (τ + L n * b n) hWindow)
      (hPrep s (stock n p) (hs p) i)).trans ?_
    have hbar : 0 ≤ c.hbar := c.quantum.le
    apply pow_le_pow_left₀ (by positivity) _ 2
    have hPhase := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE i) (abs_nonneg (L n * b n))) c.quantum.le
    linarith
  obtain ⟨Y, ports, actual, ideal, hAct, hIdeal, V, W, hMap, hDist⟩ :=
    exists_comparison_of_wait_residual s (hNorm s _) (PathExport.export_on_loads s p)
      (by positivity) hResidual
  exact ⟨Y, ports, actual, ideal, hAct, hIdeal, V, W, hMap, hDist.trans_eq (by ring)⟩

end PathWaitLimit

set_option maxHeartbeats 800000 in
/-- The coherent comparison on a window enlarged by one gives the complete
perturbed flight comparison on the original supplied physical family.
A finite prefix of scales can be replaced to apply the positive-scale
compactness theorem. -/
theorem pathReset_eventually_comparison_of_core
    {f : Factors x} (hf : Assigned x f)
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    {L : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ} (hErr : ErrorClass L h b)
    {K Y : Hilbert} (F : ∀ d > (8 : ℝ), Split pathMemory K x.H)
    (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (he : ∀ d p a b, (F d p).left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R d a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4 + 4))
    (T : ℝ)
    (hCore : ∀ a : Label, BoundedLabel c.hbar a → ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ (i : Path) (σ : ℝ), |σ| ≤ T + 1 →
        ‖pathResetComovingWait S w l r (L n) i σ (S.expVec (amplitude c.hbar a)) -
          forward c.hbar σ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε) :
    let family (d : ℝ) (p : 8 < d) := pathStored_of_field_split w R (F d p) J (he d p)
    ∀ (stock : ∀ n, 8 < L n → State x.H),
    (∀ᶠ n in atTop, ∀ p : 8 < L n,
      Reduced (family (L n) p).J.left.pull (family (L n) p).blank (stock n p)) →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < L n) (τ : ℝ), |τ| ≤ T →
      let s := family (L n) p
      ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
        FlightLaw ports actual.pull (h n) (τ / L n + b n) ∧
        TargetLaw ports ideal.pull τ ∧ ErrorLE actual.pull ideal.pull ε := by
  intro family stock hStock
  apply PathWaitLimit.eventually_comparison_on_waits_of_noiseless w R family hErr stock hStock T
  let L' (n : ℕ) : ℝ := if 8 < L n then L n else 9
  have hLarge (n : ℕ) : 8 < L' n := by
    dsimp only [L']
    split
    · assumption
    · norm_num
  let F' (n : ℕ) := F (L' n) (hLarge n)
  have hEventually : L' =ᶠ[atTop] L :=
    (hErr.1.eventually_gt_atTop 8).mono (fun n hn => ite_eq_left hn)
  have hGrow : Tendsto L' atTop atTop := hErr.1.congr' hEventually.symm
  have hCore' (a : Label) (ha : BoundedLabel c.hbar a) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ (i : Path) (σ : ℝ), |σ| ≤ T + 1 →
        ‖pathResetComovingWait S w l r (L' n) i σ (S.expVec (amplitude c.hbar a)) -
          forward c.hbar σ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε := by
    filter_upwards [hCore a ha ε hε, hEventually] with n hn hEq
    rwa [hEq]
  have hExact := pathReset_storedWaitResidual_of_core hf w R S hS A e hc
    (fun n => (by norm_num : (0 : ℝ) < 8).trans (hLarge n)) hGrow F' J D
    (fun n => he (L' n) (hLarge n)) hD hDv (T + 1) hCore'
  intro ε hε
  filter_upwards [hExact ε hε] with n hn p i σ hσ
  let P (d : ℝ) (q : 8 < d) : Prop :=
    let s := family d q
    (∑' j, ‖waitResidual s 0 (σ / d) σ i (s.blank.vec j)‖ ^ 2) ≤ ε ^ 2
  have hn' : P (L' n) (hLarge n) := hn i σ hσ
  have hTransport (d : ℝ) (hd : L' n = d) (q : 8 < d) : P d q := by
    subst d
    exact hn'
  exact hTransport (L n) (ite_eq_left p) p

end QG.Scalar.Laboratory
