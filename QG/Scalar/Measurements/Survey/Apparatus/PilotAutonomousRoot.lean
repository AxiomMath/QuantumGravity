import QG.Scalar.BlackHoles.Records.Outgoing.AutonomousSpectrum
import QG.Oscillator.Dynamics
import QG.Spectral.Cuts

/-! Bare and perturbed root forms on the same carrier. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Recognition QG.Spectral

variable {H : Hilbert} {A B : Spectrum H}

private theorem operator_root_diag (hA : A.nonnegative) {v p w : H.E}
    (hp : Graph A.root v p) (hw : Graph A.operator v w) :
    ‖p‖ ^ 2 = (⟪v, w⟫_ℂ).re := by
  have h := (formOperatorPair hA hp.choose hw).mp ⟨p, p, hp, hp, rfl⟩
  have hn : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm
  rw [hn] at h
  simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm

private theorem root_closed_norm_sq {v : ℕ → H.E} {w : H.E} {p : ℕ → H.E} {m : ℝ}
    (hv : Tendsto v atTop (𝓝 w)) (hp : ∀ n, Graph A.root (v n) (p n))
    (hm : Tendsto (fun n => ‖p n‖ ^ 2) atTop (𝓝 m)) :
    ∃ q, Graph A.root w q ∧ ‖q‖ ^ 2 ≤ m := by
  have hm₀ : 0 ≤ m := le_of_tendsto_of_tendsto tendsto_const_nhds hm (Eventually.of_forall fun _ => sq_nonneg _)
  have hk (k : ℕ) : ‖A.bounded (cut rad k) w‖ ≤ Real.sqrt m := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hm₀]
    exact le_of_tendsto_of_tendsto ((((A.bounded (cut rad k)).continuous.tendsto _).comp hv).norm.pow 2)
      hm (Eventually.of_forall fun n => pow_le_pow_left₀ (norm_nonneg _)
        ((sharpCutBound A radMeas (v n) ‖p n‖).mp ⟨p n, hp n, le_rfl⟩ k) 2)
  obtain ⟨q, hq, hqN⟩ := (sharpCutBound A radMeas w (Real.sqrt m)).mpr hk
  exact ⟨q, hq, (pow_le_pow_left₀ (norm_nonneg _) hqN 2).trans_eq (Real.sq_sqrt hm₀)⟩

private theorem root_of_operator_shift_le (hA : A.nonnegative) (hB : B.nonnegative)
    (V : Op H) (hShift : ∀ v w, Graph A.operator v w → Graph B.operator v (w + V v))
    {v p : H.E} (hp : Graph A.root v p) :
    ∃ q, Graph B.root v q ∧ ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + (⟪v, V v⟫_ℂ).re := by
  have hc : IsGraphCore A.root (A.operator.domain : Set H.E) := domainCore A freqMeas radMeas
  obtain ⟨xs, ps, hs, hx, hy⟩ := hc.approximate hp
  let ws (n : ℕ) := A.operator ⟨xs n, (hs n).1⟩
  have hw (n : ℕ) : Graph A.operator (xs n) (ws n) := ⟨(hs n).1, rfl⟩
  have hBop (n : ℕ) := hShift _ _ (hw n)
  choose qs hqs using fun n => graphExists.mp (operatorToRoot hB (hBop n).choose)
  have hDiag (n : ℕ) : ‖qs n‖ ^ 2 = ‖ps n‖ ^ 2 + (⟪xs n, V (xs n)⟫_ℂ).re := by
    rw [operator_root_diag hA (hs n).2 (hw n), operator_root_diag hB (hqs n) (hBop n),
      inner_add_right, Complex.add_re]
  apply root_closed_norm_sq hx hqs
  have hInner := (Complex.continuous_re.tendsto _).comp
    (hx.inner (𝕜 := ℂ) ((V.continuous.tendsto _).comp hx))
  exact ((hy.norm.pow 2).add hInner).congr (fun n => (hDiag n).symm)

/-- A bounded perturbation of two nonnegative spectra preserves the
whole root domain and adds the bounded diagonal to the squared root norm. -/
theorem pilotRoot_operator_shift (hA : A.nonnegative) (hB : B.nonnegative)
    (V : Op H) (hShift : ∀ v w, Graph B.operator v w ↔ Graph A.operator v (w - V v))
    (v : H.E) :
    (∀ p, Graph A.root v p →
      ∃ q, Graph B.root v q ∧ ‖q‖ ^ 2 = ‖p‖ ^ 2 + (⟪v, V v⟫_ℂ).re) ∧
    (∀ q, Graph B.root v q →
      ∃ p, Graph A.root v p ∧ ‖p‖ ^ 2 = ‖q‖ ^ 2 - (⟪v, V v⟫_ℂ).re) := by
  have hf (v w : H.E) (hw : Graph A.operator v w) : Graph B.operator v (w + V v) :=
    (hShift v _).mpr (by rwa [add_sub_cancel_right])
  have hb (v w : H.E) (hw : Graph B.operator v w) : Graph A.operator v (w + (-V) v) := by
    simpa only [neg_apply, sub_eq_add_neg] using (hShift v w).mp hw
  constructor
  · intro p hp
    obtain ⟨q, hq, hqN⟩ := root_of_operator_shift_le hA hB V hf hp
    obtain ⟨r, hr, hrN⟩ := root_of_operator_shift_le hB hA (-V) hb hq
    rw [graphUnique hr hp, neg_apply, inner_neg_right, Complex.neg_re] at hrN
    exact ⟨q, hq, le_antisymm hqN (by linarith)⟩
  · intro q hq
    obtain ⟨p, hp, hpN⟩ := root_of_operator_shift_le hB hA (-V) hb hq
    obtain ⟨r, hr, hrN⟩ := root_of_operator_shift_le hA hB V hf hp
    rw [graphUnique hr hq] at hrN
    rw [neg_apply, inner_neg_right, Complex.neg_re] at hpN
    exact ⟨p, hp, le_antisymm (by linarith) (by linarith)⟩

/-- The exact autonomous step retains the perturbed root form and returns
to the bare root domain, with the Hamiltonian energy identity. -/
theorem pilotAutonomous_root_law (hA : A.nonnegative) (hB : B.nonnegative)
    (V : Op H) (hShift : ∀ v w, Graph B.operator v w ↔ Graph A.operator v (w - V v))
    (hbar t : ℝ) {v p : H.E} (hp : Graph A.root v p) :
    let U := QG.Oscillator.waitUnitary hbar B t
    ∃ q, Graph A.root (U v) q ∧
      ‖q‖ ^ 2 + (⟪U v, V (U v)⟫_ℂ).re = ‖p‖ ^ 2 + (⟪v, V v⟫_ℂ).re := by
  obtain ⟨r, hr, hrN⟩ := (pilotRoot_operator_shift hA hB V hShift v).1 p hp
  let U := QG.Oscillator.waitUnitary hbar B t
  have hUr : Graph B.root (U v) (U r) := boundedPreserves radMeas (forwardBB _ _) hr
  obtain ⟨q, hq, hqN⟩ := (pilotRoot_operator_shift hA hB V hShift (U v)).2 _ hUr
  rw [U.norm_map, hrN] at hqN
  exact ⟨q, hq, by linarith⟩

/-- Construct the same full-domain step by the positive autonomous
resolvent and retain the exact energy identity on the bare form. -/
theorem pilotAutonomous_root_step (A : Spectrum H) (hA : A.nonnegative)
    (V : Op H) (hV : 0 ≤ V) :
    ∃ B : Spectrum H, B.nonnegative ∧
      (∀ v w, Graph B.operator v w ↔ Graph A.operator v (w - V v)) ∧
      ∀ hbar t {v p : H.E}, Graph A.root v p →
        let U := QG.Oscillator.waitUnitary hbar B t
        ∃ q, Graph A.root (U v) q ∧
          ‖q‖ ^ 2 + (⟪U v, V (U v)⟫_ℂ).re = ‖p‖ ^ 2 + (⟪v, V v⟫_ℂ).re := by
  obtain ⟨B, hB, hShift⟩ := QG.Scalar.Records.autonomousSpectrum_of_nonnegative A hA V hV
  exact ⟨B, hB, hShift, pilotAutonomous_root_law hA hB V hShift⟩

end QG.Scalar.Laboratory.NativePilotAdmission
