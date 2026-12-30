import QG.Scalar.Fields.Transfers.MovingDistinguishedEndpointSum
import QG.Scalar.Fields.Transfers.MovingDistinguishedTransferDecay

/-! The one-leg midpoint dispersion on the full physical Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Canonical.LogMass
open private MovingDistinguishedGuard.prepare_commutes from QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy
open private movingDistinguished_sum_bound from QG.Scalar.Fields.Transfers.MovingDistinguishedPair
open private L2_norm_sq_integral from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow

variable {H : Hilbert}

private theorem movingDistinguished_free_phase {d n : ℕ} (S : Sectors H)
    {h : ℝ} (hh : h ≠ 0) (G : MovingDistinguishedGuard) (v : H.E) (t : ℝ) :
    ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      movingDistinguishedDividedWave G.hard G.soft
        (S.wave (1+(d+n)) (G.prepare S ((S.fock h).free t v))) p =
      cis (-(t * movingDistinguishedEndEnergy 1 p)) * movingDistinguishedDividedWave G.hard G.soft
        (S.wave (1+(d+n)) (G.prepare S v)) p := by
  change ∀ᵐ p ∂_, movingDistinguishedDividedWave G.hard G.soft
    (S.wave (1+(d+n)) (G.prepare S ((S.fock h).energy.bounded (forward h t) v))) p = _
  rw [MovingDistinguishedGuard.prepare_commutes G S h (forwardBB h t)]
  filter_upwards [movingDistinguished_end_energy_bounded (d := d) (n := n) S h
    (forwardBB h t) G.hard G.soft (G.prepare S v)] with p hp
  rw [hp]
  congr 1
  have hE : t * movingDistinguishedEndEnergy h p / h = t * movingDistinguishedEndEnergy 1 p := by
    unfold movingDistinguishedEndEnergy
    rw [one_mul, ← mul_assoc, mul_comm t h, mul_assoc, mul_div_cancel_left₀ _ hh]
  rw [show forward h t (movingDistinguishedEndEnergy h p) =
    cis (-(t * movingDistinguishedEndEnergy h p / h)) by simp [forward, cis], hE]

set_option maxHeartbeats 1500000 in
/-- The bounded physical row with at least one incoming soft particle
tends strongly to zero at both free ends. The same row majorant
controls all spectator occupations, including arbitrarily many
untouched particles. -/
theorem movingDistinguished_physical_freeDecay {d l : ℕ} (S : Sectors H)
    {h : ℝ} (hh : h ≠ 0) (G₁ G₂ : MovingDistinguishedGuard) (ϑ : Cutoff)
    {K : ∀ n, MovingDistinguishedKernel d (l+1) n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive (l+1) → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure (l+1))))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure (l+1))))
    (hMajor : ∀ n, ∀ᵐ z ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure (l+1)), ‖K n z‖ ≤ ‖D (z.1.1,z.2)‖)
    (T : Op H) (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S (G₁.prepare S u)
      (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft (movingDistinguishedPhysicalTransfer 1 1) K)
    (v : H.E) : Tendsto (fun t => T ((S.fock h).free t v)) (cocompact ℝ) (𝓝 0) := by
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure (l+1)
  let q := movingDistinguishedPhysicalTransfer (d := d) (e := l+1) 1 1
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable 1 1
  let C := Real.sqrt (∫ p, ‖D p‖^2 ∂μ.prod ν)
  choose A hA using fun n => movingDistinguished_endpoint_column S (G₁.prepare S) G₁.hard G₁.soft d n
    (fun u => G₁.endpoint_memLp S u d n)
  choose B hB using fun n => movingDistinguished_endpoint_column S (G₂.prepare S) G₂.hard G₂.soft (l+1) n
    (fun u => G₂.endpoint_memLp S u (l+1) n)
  choose R hR hRep using fun n => movingDistinguished_transfer_operator μ ν (dm n) hq (hK n) hD (hMajor n)
  let g (n : ℕ) (t : ℝ) := R n (B n ((S.fock h).free t v))
  let a (n : ℕ) := ‖B n v‖^2
  let b (t : ℝ) (n : ℕ) := ‖g n t‖^2
  have hPhase (n : ℕ) (t : ℝ) : ∀ᵐ p ∂ν.prod (volume.prod (dm n)),
      B n ((S.fock h).free t v) p = cis (-(t * movingDistinguishedEndEnergy 1 p)) * B n v p := by
    filter_upwards [hB n ((S.fock h).free t v), hB n v,
      movingDistinguished_free_phase S hh G₂ v t (d := l+1) (n := n)] with p h₁ h₂ hp
    rw [h₁,h₂,hp]
  have hG (n : ℕ) : Tendsto (g n) (cocompact ℝ) (𝓝 0) := by
    apply movingDistinguished_transfer_freeDecay ϑ (hK n) hD (Lp.memLp (B n v)) (hMajor n)
    intro t
    exact (hRep n _).trans (movingDistinguishedTransfer_congr μ ν (dm n) hq (K n) (hPhase n t))
  have hBnorm (n : ℕ) (t : ℝ) : ‖B n ((S.fock h).free t v)‖^2 = ‖B n v‖^2 := by
    rw [L2_norm_sq_integral, L2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hPhase n t] with p hp
    rw [hp]
    simp [cis, Complex.norm_exp]
  have hBound (t : ℝ) (n : ℕ) : b t n ≤ C^2 * a n := by
    unfold b g a
    rw [← hBnorm n t, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((R n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _))) 2
  have ha : Summable a :=
    (G₂.endpoint_squareSum S (l+1) B (fun u n => hB n u) v).1
  have hb (t : ℝ) : Summable (b t) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hBound t) (ha.mul_left _)
  have hLim : Tendsto (fun t => ∑' n, b t n) (cocompact ℝ) (𝓝 0) := by
    have hs (n : ℕ) : Tendsto (fun t => b t n) (cocompact ℝ) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hG n).norm.pow 2
    have he := tendsto_tsum_of_dominated_convergence (ha.mul_left (C^2)) hs
      (Eventually.of_forall fun t n => by
        change ‖‖g n t‖^2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hBound t n)
    rwa [tsum_zero] at he
  have hOp (t : ℝ) (u : H.E) : ‖⟪u,T ((S.fock h).free t v)⟫_ℂ‖ ≤
      G₁.price S d * ‖u‖ * Real.sqrt (∑' n, b t n) := by
    rw [hT]
    have he (n : ℕ) : movingDistinguishedDividedTerm S (G₁.prepare S u)
        (G₂.prepare S ((S.fock h).free t v)) G₁.hard G₂.hard G₁.soft G₂.soft q K n =
        ⟪A n u, g n t⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hA n u, hRep n (B n ((S.fock h).free t v)),
        movingDistinguishedTransfer_congr μ ν (dm n) hq (K n) (hB n ((S.fock h).free t v))] with p h₁ h₂ h₃
      have he₂ : g n t p = _ := h₂.trans h₃
      rw [RCLike.inner_apply,h₁,he₂]
      exact mul_comm _ _
    change ‖∑' n, movingDistinguishedDividedTerm S (G₁.prepare S u)
      (G₂.prepare S ((S.fock h).free t v)) G₁.hard G₂.hard G₁.soft G₂.soft q K n‖ ≤ _
    simp_rw [he]
    obtain ⟨hAu,hAu'⟩ := G₁.endpoint_squareSum S d A (fun u n => hA n u) u
    have hp : 0 ≤ G₁.price S d * ‖u‖ := by
      unfold MovingDistinguishedGuard.price
      positivity [G₁.hardNorm_nonneg]
    have h := (movingDistinguished_sum_bound zero_le_one
      (fun n => sq_nonneg ‖A n u‖) (fun n => sq_nonneg ‖g n t‖) hAu.hasSum (hb t).hasSum
      (t := fun n => ⟪A n u, g n t⟫_ℂ) fun n => by
        simpa only [one_mul,Real.sqrt_sq (norm_nonneg _)] using norm_inner_le_norm (A n u) (g n t)).2
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt hAu').trans_eq (Real.sqrt_sq hp)) (Real.sqrt_nonneg _))
  have hNorm (t : ℝ) : ‖T ((S.fock h).free t v)‖ ≤ G₁.price S d * Real.sqrt (∑' n, b t n) := by
    let w := T ((S.fock h).free t v)
    by_cases hw : w = 0
    · rw [show T ((S.fock h).free t v) = 0 from hw, norm_zero]
      unfold MovingDistinguishedGuard.price
      positivity [G₁.hardNorm_nonneg]
    have hW := hOp t w
    change ‖⟪w,w⟫_ℂ‖ ≤ G₁.price S d * ‖w‖ * _ at hW
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hW
    exact le_of_mul_le_mul_right hW (norm_pos_iff.mpr hw)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => norm_nonneg _) hNorm
  simpa only [Real.sqrt_zero, mul_zero] using (hLim.sqrt.const_mul (G₁.price S d))

end QG.Scalar.Fields
