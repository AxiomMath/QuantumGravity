import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockTransfer
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

/-! A single transfer bound for the real Taylor sum, including its guard
and the adjoint half of every polarization. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel
open private trialPairedTaylorFockTerm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

namespace TrialTransferUp

variable {H : Hilbert} {S : Spectrum H} {A B : Op H} {u w : ℝ}

theorem mono (hA : TrialTransferUp S A u) (huw : u ≤ w) : TrialTransferUp S A w :=
  fun b => hA.enlarge b (b+w) (add_le_add_right huw b)

theorem add (hA : TrialTransferUp S A w) (hB : TrialTransferUp S B w) :
    TrialTransferUp S (A+B) w := by
  intro b
  rw [mul_add, add_mul, hA b, hB b, add_mul]

theorem zero (S : Spectrum H) (w : ℝ) : TrialTransferUp S 0 w := by
  intro b
  simp

/-- Spectral multipliers add no free-energy transfer. -/
theorem of_commutes (hA : ∀ b, Commute A (S.P (Iic b))) : TrialTransferUp S A 0 := by
  intro b
  rw [add_zero, ← (hA b).eq, mul_assoc, ← S.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

/-- The same cancellation for the full saturation polynomial, using
its actual degree and the largest allowed intermediate energy. -/
theorem compressed_aeval (hA : TrialTransferUp S A w) (hw : 0 ≤ w) (b L : ℝ)
    (p : ℝ[X]) (hL : b + (p.natDegree : ℝ)*w ≤ L) :
    Polynomial.aeval (S.P (Iic L) * A * S.P (Iic L)) p * S.P (Iic b) =
      Polynomial.aeval A p * S.P (Iic b) := by
  simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro n hn
  have hdeg : (n : ℝ) ≤ p.natDegree := by exact_mod_cast (Finset.mem_range_succ_iff.mp hn)
  rw [hA.compressed_pow hw b L n
    ((add_le_add_right (mul_le_mul_of_nonneg_right hdeg hw) b).trans hL)]

end TrialTransferUp

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (hgi : Integrable g) (hθc : Continuous θ)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hR in
private theorem trialWickWidth_mono {m n : ℕ} (h : m ≤ n) :
    c.hbar * (m : ℝ) * R ≤ c.hbar * (n : ℝ) * R :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) c.quantum.le) hR

include hf in
private theorem trialPairedWindowedFockRow_transfer {m n : ℕ} {C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {N : ℕ} (hm : m+2 ≤ N) (hn : n+2 ≤ N) :
    TrialTransferUp x.F.energy (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f)
      (c.hbar * (N : ℝ) * R) := by
  unfold trialPairedWindowedFockRow
  apply TrialTransferUp.add
  · exact (trialWindowedCartesianFockSeries_transfer x hV hR hmK hC hK hr hL f hf 0).mono
      (trialWickWidth_mono (c := c) hR hm)
  · exact (trialWindowedCartesianFockSeries_transfer x hV hR
      (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
      (trialReverseSpinKernel_support hK) hr hL f hf 0).mono
      (trialWickWidth_mono (c := c) hR hn)

include hf in
/-- The bounded Wick sum transfers at most the energy of its largest
changed group. The bound is common to both signs and every occupation. -/
theorem trialRealTaylorWickSum_transfer (β : ℝ) (ps : List TrialRealTaylorTerm)
    (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) :
    TrialTransferUp x.F.energy (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ'
      hS hgi hθc hD hSupp hR hIn hr hL f β ps) (c.hbar * ((N+3 : ℕ) : ℝ) * R) := by
  let width := c.hbar * ((N+3 : ℕ) : ℝ) * R
  let W := trialAnnularCountWindow x.F hV f r
  have hW : TrialTransferUp x.F.energy W 0 :=
    TrialTransferUp.of_commutes (trialAnnularCountWindow_energy x hV f hf r)
  unfold trialRealTaylorWickSum
  apply TrialTransferUp.add
  · have hG := trialGuardFockSeries_transfer x hV hr hL hg hθm hθ'm hθ hθ' hD hSupp hR hIn β 0
    have hG₀ := ((hW.mul hG).mul hW)
    simp only [zero_add, add_zero] at hG₀
    exact hG₀.mono (by exact_mod_cast trialWickWidth_mono (c := c) hR (show 3 ≤ N+3 by omega))
  · let good := fun T : Op x.H => TrialTransferUp x.F.energy T width
    have hList (ls : List (Op x.H)) (hs : ∀ T ∈ ls, good T) : good ls.sum := by
      induction ls with
      | nil => exact TrialTransferUp.zero _ _
      | cons a ls ih => exact (hs a List.mem_cons_self).add (ih (fun T hT => hs T (List.mem_cons_of_mem _ hT)))
    apply hList
    intro T hT
    obtain ⟨p, hp, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hT
    have hn : Fintype.card (TrialNegativeSlots a.1) ≤ p.degree :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have hp' : Fintype.card (TrialPositiveSlots a.1) ≤ p.degree :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have hd := hN p hp
    unfold trialPairedTaylorFockTerm
    exact trialPairedWindowedFockRow_transfer x hV hR hr hL f hf _ _ _ (by omega) (by omega)

include hf in
/-- Each power of the saturation polynomial has the same action with and
without internal upper cuts on a lower column satisfying its energy margin. -/
theorem trialCompressedTaylorWick_pow (β a : ℝ) (ps : List TrialRealTaylorTerm)
    (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) (b : ℝ) (k : ℕ)
    (hb : b + (k : ℝ) * (c.hbar * ((N+3 : ℕ) : ℝ) * R) ≤ c.mass * (4*a*r)) :
    (trialCompressedTaylorWick x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn hr hL f β a ps)^k *
      x.F.energy.P (Iic b) =
    (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn hr hL f β ps)^k *
      x.F.energy.P (Iic b) := by
  unfold trialCompressedTaylorWick
  exact (trialRealTaylorWickSum_transfer x hV hg hθm hθ'm hθ hθ' hS hgi hθc
    hD hSupp hR hIn hr hL f hf β ps N hN).compressed_pow
    (mul_nonneg (mul_nonneg c.quantum.le (Nat.cast_nonneg _)) hR) b _ k hb

end QG.Scalar.Scattering
