import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPhysicalMemory

/-! Exact centered memory-price variance of a coherent receipt column. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptCoherentVariance

open QG.ScalarModel hiding raise
open QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Witness
open QG.Canonical.ExchangeAdmission (finishNorm finishIso_apply)
open ReceiptFreeCharge (coordinates_pair)
open ReceiptPhysicalMemory (physical_vectorInput_iff unitPrice_bounds upperEdge lowerEdge_pos)
open ReceiptMemoryRead (unitPrice coherentPrice column resolution resolution_law)
open private occupationWeight occupationWeight_eq raise raise_injective positive_in_range_raise
  weighted_raise occupation_firstMoment occupation_price_eq swapBasis_apply finish_coherent from
  QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge

variable {d : ℕ}

private theorem occupation_mixedMoment (z : Fin d → ℂ) {M : ℝ}
    (h : HasSum (occupationWeight z) M) (i j : Fin d) :
    HasSum (fun n : Fin d → ℕ => (n i : ℝ) * (n j : ℝ) * occupationWeight z n)
      ((‖z i‖ ^ 2 * ‖z j‖ ^ 2 + if i = j then ‖z i‖ ^ 2 else 0) * M) := by
  refine ((raise_injective i).hasSum_iff ?_).mp ?_
  · intro n hn
    have hz : n i = 0 := by by_contra hi; exact hn (positive_in_range_raise i n hi)
    simp [hz]
  · have h₁ := (occupation_firstMoment z h j).mul_left (‖z i‖ ^ 2)
    have h₂ := h.mul_left (if i = j then ‖z i‖ ^ 2 else 0)
    rw [add_mul, mul_assoc]
    refine (h₁.add h₂).congr_fun ?_
    intro n
    symm
    change ‖z i‖^2 * ((n j : ℝ) * occupationWeight z n) +
        (if i = j then ‖z i‖^2 else 0) * occupationWeight z n =
      (raise i n i : ℝ) * (raise i n j : ℝ) * occupationWeight z (raise i n)
    rw [mul_right_comm, weighted_raise]
    by_cases he : i = j
    · subst j
      simp only [ite_true, raise, Function.update_self, Nat.cast_add, Nat.cast_one]
      ring
    · rw [ite_eq_right he, show raise i n j = n j from Function.update_of_ne (Ne.symm he) _ _]
      ring

private theorem occupation_weighted_variance (z : Fin d → ℂ) (p : Fin d → ℝ) {M : ℝ}
    (h : HasSum (occupationWeight z) M) :
    HasSum (fun n : Fin d → ℕ =>
      ((∑ i, p i * (n i : ℝ)) - ∑ i, p i * ‖z i‖^2)^2 * occupationWeight z n)
      ((∑ i, (p i)^2 * ‖z i‖^2) * M) := by
  let a := fun n : Fin d → ℕ => ∑ i, p i * (n i : ℝ)
  let m : ℝ := ∑ i, p i * ‖z i‖^2
  let v : ℝ := ∑ i, (p i)^2 * ‖z i‖^2
  have hf : HasSum (fun n => a n * occupationWeight z n) (m * M) := by
    convert hasSum_sum (s := Finset.univ)
      (fun i _ => (occupation_firstMoment z h i).mul_left (p i)) using 1
    · funext n
      simp only [a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hsecond : HasSum (fun n => (a n)^2 * occupationWeight z n) ((m^2 + v) * M) := by
    have hsum := hasSum_sum (s := Finset.univ) (fun i _ =>
      hasSum_sum (s := Finset.univ) (fun j _ =>
        (occupation_mixedMoment z h i j).mul_left (p i * p j)))
    convert hsum using 1
    · funext n
      simp only [a]
      rw [pow_two, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    ·
      have hdiag (i : Fin d) :
          (∑ j, p i * p j * (if i = j then ‖z i‖^2 else 0) * M) =
            (p i)^2 * ‖z i‖^2 * M := by
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, pow_two]
        · intro j _ hji
          simp [hji.symm]
        · simp
      calc
        (m ^ 2 + v) * M = (∑ i, ∑ j, p i * p j * (‖z i‖^2 * ‖z j‖^2) * M) +
            (∑ i, (p i)^2 * ‖z i‖^2 * M) := by
          unfold m v
          rw [add_mul, pow_two, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hdiag i, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hs := (hsecond.sub (hf.mul_left (2*m))).add (h.mul_left (m^2))
  convert hs using 1
  · funext n
    change (a n - m)^2 * occupationWeight z n =
      (a n)^2 * occupationWeight z n -
        (2*m) * (a n * occupationWeight z n) + m^2 * occupationWeight z n
    ring
  · change v * M = (m ^ 2 + v) * M - 2 * m * (m * M) + m ^ 2 * M
    ring

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a b : ℝ} {L : Catch s R T a b} {H : Harmonics} (W : Swap x H L)

/-- The lower-edge variance of a normalized coherent memory column. -/
def coherentVariance (L : Catch s R T a b) (c : Constants) (z : Fin L.count → ℂ) : ℝ :=
  ∑ i, (unitPrice L c i)^2 * ‖z i‖^2

theorem coherentVariance_nonneg (z : Fin L.count → ℂ) : 0 ≤ coherentVariance L c z := by
  unfold coherentVariance
  positivity

/-- The variance is bounded by the maximal menu price times the mean,
uniformly over every choice of coherent amplitudes on the dated catch. -/
theorem coherentVariance_le_price (hR : 0 < R) (z : Fin L.count → ℂ) :
    coherentVariance L c z ≤ (c.mass * upperEdge s / R) * coherentPrice L c z := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  rw [coherentVariance, coherentPrice, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hlo, hupper, hmax, _⟩ := unitPrice_bounds (L := L) (c := c) hR i
  have h₀ : 0 ≤ unitPrice L c i :=
    (div_nonneg (mul_nonneg hm.le (lowerEdge_pos (s := s)).le) hR.le).trans hlo
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hupper.trans hmax) h₀) (sq_nonneg _)

/-- The whole occupation power series has the Poisson variance, with its
actual lower-edge price at every address and its total squared norm. -/
theorem coherent_occupationVariance (z : Fin L.count → ℂ) :
    HasSum (fun n : Fin L.count → ℕ =>
      (c.mass * L.charge n - coherentPrice L c z)^2 * ‖⟪W.basis n, W.mem z⟫_ℂ‖^2)
      (‖W.mem z‖^2 * coherentVariance L c z) := by
  have h : HasSum (occupationWeight z) (‖W.mem z‖ ^ 2) :=
    (basisSquares (swapBasis W) (W.mem z)).congr_fun (fun n => by
      rw [swapBasis_apply, W.coherent, occupationWeight_eq])
  simpa only [occupation_price_eq, coherentPrice, W.coherent, ← occupationWeight_eq,
    coherentVariance, mul_comm] using occupation_weighted_variance z (unitPrice L c) h


/-- The normal-state memory law agrees with the occupation resolution on
the actual joint vector, including repeated prices and entangled outputs. -/
theorem reducedLaw_eq_resolution {v : W.kit.H.E} {τ : State W.kit.equipment}
    (hτ : VectorInput W.kit.split.right.pull v τ) :
    stateLaw τ W.kit.A = (resolution W).law v := by
  let := (resolution W).finite v
  apply finiteMeasureExt
  intro D hD
  apply Complex.ofReal_injective
  rw [← readProjection τ W.kit.A hD, ← indIntegral _ hD, ← boundedDiag _ (indBB hD),
    boundedInd _ hD, ReceiptMemoryRead.resolution_pull W hD, hτ.2]
  rfl

/-- The centered second moment on a simple tensor includes the full norm
of both legs. The physical energy is the lower-edge occupation price. -/
theorem pair_coherent_secondMoment (u : x.H.E) (z : Fin L.count → ℂ) :
    (∫⁻ e, ENNReal.ofReal ((e - coherentPrice L c z)^2)
      ∂(resolution W).law (W.kit.split.pair u (W.mem z))) =
      ENNReal.ofReal (‖W.kit.split.pair u (W.mem z)‖^2 * coherentVariance L c z) := by
  have hs : HasSum (fun n : Fin L.count → ℕ =>
      (c.mass * L.charge n - coherentPrice L c z)^2 *
        ‖column W (W.kit.split.pair u (W.mem z)) n‖^2)
      (‖W.kit.split.pair u (W.mem z)‖^2 * coherentVariance L c z) := by
    convert (coherent_occupationVariance W z).mul_left (‖u‖^2) using 1
    · funext n
      rw [column, coordinates_pair, swapBasis_apply, norm_smul, mul_pow]
      ring
    · rw [pairNorm, mul_pow]
      ring
  rw [resolution_law, lintegral_sum_measure, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hs.summable]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- The actual memory of the ordinary swap has the Poisson centered
second moment on every normalized scalar multiple of a coherent column. -/
theorem ordinary_coherent_variance {f : Amp} (hf : Amplitude f) (k : ℂ)
    (τ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull (W.finish false (k • x.J (x.F.expVec f))) τ) :
    let z := fun i => pairAmp (L.packet c H i) f
    (∫⁻ e, ENNReal.ofReal ((e - coherentPrice L c z)^2) ∂stateLaw τ W.kit.A) =
      ENNReal.ofReal (coherentVariance L c z) := by
  let z := fun i => pairAmp (L.packet c H i) f
  let r := f + ∑ i, (-(z i)) • L.packet c H i
  have hW : W.finish false (x.J (x.F.expVec f)) =
      W.kit.split.pair (x.J (x.F.expVec r)) (W.mem z) := finish_coherent W hf
  have hscaled : W.finish false (k • x.J (x.F.expVec f)) =
      W.kit.split.pair (k • x.J (x.F.expVec r)) (W.mem z) := by
    rw [← finishIso_apply, map_smul, finishIso_apply, hW]
    exact ((pairWith W.kit.split (W.mem z)).map_smul k (x.J (x.F.expVec r))).symm
  change (∫⁻ e, ENNReal.ofReal ((e - coherentPrice L c z)^2) ∂stateLaw τ W.kit.A) = _
  rw [reducedLaw_eq_resolution W hτ, hscaled, pair_coherent_secondMoment,
    ← hscaled, hτ.1, one_pow, one_mul]

/-- The physical receipt on a phase-transported coherent input has the
same exact centered second moment on its actual reduced memory. -/
theorem physical_coherent_variance {f : Amp} (hf : Amplitude f) (k : ℂ)
    (τ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull
      (W.finish true (W.phase (k • x.J (x.F.expVec f)))) τ) :
    let z := fun i => pairAmp (L.packet c H i) f
    (∫⁻ e, ENNReal.ofReal ((e - coherentPrice L c z)^2) ∂stateLaw τ W.kit.A) =
      ENNReal.ofReal (coherentVariance L c z) := by
  have h := (physical_vectorInput_iff W _ τ).mp hτ
  rw [W.phase.symm_apply_apply] at h
  exact ordinary_coherent_variance W hf k τ h

end QG.Scalar.Binding.ReceiptCoherentVariance
