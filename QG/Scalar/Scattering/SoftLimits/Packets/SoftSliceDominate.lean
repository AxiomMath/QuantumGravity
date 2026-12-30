import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSquare
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence against an annular family with a uniform
square-integrable budget in the active slices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem softSliceDominate_annulus {r R : ℝ} (hr : 0 < r) :
    Integrable ({k : Shell 1 | ‖k 0‖ ∈ Icc r R}.indicator onShell) volume := by
  let K := {k : Shell 1 | ‖k 0‖ ∈ Icc r R}
  let A := {q : Space3 | ‖q‖ ∈ Icc r R}
  have hA : IsCompact A := by
    have he : A = Metric.closedBall (0 : Space3) R ∩ {q : Space3 | r ≤ ‖q‖} := by
      ext q
      simp [A, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let e (q : Space3) (_ : Fin 1) := q
  have he : Continuous e := continuous_pi (fun _ => continuous_id)
  have hKA : K = e '' A := by
    ext k
    constructor
    · intro hk
      refine ⟨k 0, hk, ?_⟩
      funext i
      fin_cases i
      rfl
    · rintro ⟨q, hq, rfl⟩
      exact hq
  have hK : IsCompact K := hKA ▸ hA.image he
  have hW : ContinuousOn (onShell : Shell 1 → ℝ) K := by
    change ContinuousOn (fun k : Shell 1 => onShell k) K
    simp only [onShell, Fin.prod_univ_one, legMeasure]
    apply ContinuousOn.inv₀
    · fun_prop
    · intro k hk
      have hpos : 0 < ‖k 0‖ := hr.trans_le hk.1
      positivity
  exact (hW.integrableOn_compact hK).integrable_indicator hK.measurableSet

private theorem softSliceDominate_excess_le {y a b w δ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (h : y ≤ w * (b * a)) : max (y - δ * (w * a^2)) 0 ≤ w * (b^2 / (4 * δ)) := by
  have hY : b * a - δ * a^2 ≤ b^2 / (4 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr
    nlinarith only [sq_nonneg (2 * δ * a - b)]
  refine max_le ?_ (mul_nonneg hw (div_nonneg (pow_nonneg hb _) (by positivity)))
  calc
    _ ≤ w * (b * a) - δ * (w * a^2) := sub_le_sub_right h _
    _ = w * (b * a - δ * a^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY hw

set_option maxHeartbeats 1000000 in
/-- Pointwise decay of the sliced dual bounds suffices for convergence
against all the varying test slices with a common unit square budget. -/
theorem softSlice_dominate {c : Constants} {U V : Set (Shell 2)} (h : Hard U V)
    {r R : ℝ} (hr : 0 < r) {v : ℕ → Sector 3}
    (hv : ∀ n, supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} (v n))
    (h₁ : ∀ n, normSector (cartesian c (v n)) ≤ 1)
    {Z : ℕ → Spins 1 → Shell 1 → ℂ}
    (hi : ∀ᶠ n in atTop, ∀ j, Integrable (Z n j) volume)
    (hz : ∀ n j k, ‖k 0‖ ∉ Icc r R → Z n j k = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ j, ∀ᵐ k ∂volume, ‖k 0‖ ∈ Icc r R →
      ‖Z n j k‖ ≤ onShell k * (M * normSector (cartesian c (softSlice (v n) k j))))
    (hl : ∀ j, ∀ᵐ k ∂volume, ‖k 0‖ ∈ Icc r R → ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ‖Z n j k‖ ≤ onShell k * (ε * normSector (cartesian c (softSlice (v n) k j)))) :
    Tendsto (fun n => ∑ j, ∫ k, Z n j k) atTop (𝓝 0) := by
  obtain ⟨hP, ⟨d, hd, hLeg⟩, _, _⟩ := softBand_data h hr (R := R)
  have hCart (n : ℕ) : Ordered (cartesian c (v n)) :=
    ordered_cartesian_supported c hP (fun p hp i => norm_pos_iff.mp (hd.trans_le (hLeg p hp i))) (hv n)
  have hSq (n : ℕ) := softSlice_square c (hCart n).1
  let K := {k : Shell 1 | ‖k 0‖ ∈ Icc r R}
  let N (n : ℕ) (j : Spins 1) (k : Shell 1) :=
    normSector (cartesian c (softSlice (v n) k j))
  let W (n : ℕ) (j : Spins 1) (k : Shell 1) := onShell k * N n j k ^ 2
  have hWInt (n : ℕ) (j : Spins 1) : Integrable (W n j) volume := ((hSq n).1 j).2
  have hWNonneg (n : ℕ) (j : Spins 1) (k : Shell 1) : 0 ≤ W n j k :=
    mul_nonneg (onShell_nonneg k) (sq_nonneg _)
  suffices hJ : ∀ j, Tendsto (fun n => ∫ k, Z n j k) atTop (𝓝 0) by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := Finset.univ) fun j _ => hJ j
  intro j
  have hBudget (n : ℕ) : (∫ k, W n j k) ≤ 1 := by
    calc
      _ ≤ ∑ i : Spins 1, ∫ k, W n i k :=
        Finset.single_le_sum (fun i _ => integral_nonneg (hWNonneg n i)) (Finset.mem_univ j)
      _ = normSector (cartesian c (v n)) ^ 2 := (hSq n).2
      _ ≤ 1 := by
        have hn : 0 ≤ normSector (cartesian c (v n)) := Real.sqrt_nonneg _
        nlinarith only [h₁ n, hn, mul_nonneg (sub_nonneg.mpr (h₁ n)) hn]
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (norm_nonneg _), fun ε hε => ?_⟩
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let F (n : ℕ) (k : Shell 1) := max (‖Z n j k‖ - δ * W n j k) 0
  let G (k : Shell 1) := K.indicator onShell k * (M^2 / (4 * δ))
  have hFNonneg (n : ℕ) (k : Shell 1) : 0 ≤ F n k := le_max_right _ _
  have hFOff (n : ℕ) (k : Shell 1) (hk : k ∉ K) : F n k = 0 := by
    dsimp only [F]
    rw [hz n j k hk, norm_zero]
    exact max_eq_right (sub_nonpos.mpr (mul_nonneg hδ.le (hWNonneg n j k)))
  have hFI : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) volume := by
    filter_upwards [hi] with n hni
    have hMeas := (hni j).aestronglyMeasurable.norm.sub
      ((hWInt n j).aestronglyMeasurable.const_mul δ)
    exact (hMeas.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hDom : ∀ᶠ n in atTop, ∀ᵐ k ∂volume, ‖F n k‖ ≤ G k := by
    filter_upwards [hb] with n hn
    filter_upwards [hn j] with k hk
    by_cases hK : k ∈ K
    · rw [Real.norm_of_nonneg (hFNonneg n k)]
      change F n k ≤ K.indicator onShell k * _
      rw [indicator_of_mem hK]
      exact softSliceDominate_excess_le hδ (onShell_nonneg k) hM (hk hK)
    · simp only [hFOff n k hK, norm_zero, G, indicator_of_notMem hK, zero_mul, le_refl]
  have hGI : Integrable G volume := (softSliceDominate_annulus (R := R) hr).mul_const _
  have hDecay : ∀ᵐ k ∂volume, Tendsto (fun n => F n k) atTop (𝓝 0) := by
    filter_upwards [hl j] with k hk
    by_cases hK : k ∈ K
    · rw [tendsto_order]
      refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hFNonneg n k), fun η hη => ?_⟩
      have hCont : Continuous (fun b : ℝ => onShell k * (b^2 / (4 * δ))) := by fun_prop
      have hZero : Tendsto (fun b : ℝ => onShell k * (b^2 / (4 * δ))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero] using
          (hCont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hm : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
      obtain ⟨b, hb₀, hbη⟩ := (hm.and (hZero.eventually_lt_const hη)).exists
      have hbPos : 0 < b := hb₀
      filter_upwards [hk hK b hbPos] with n hn
      exact (softSliceDominate_excess_le hδ (onShell_nonneg k) hbPos.le hn).trans_lt hbη
    · simpa only [hFOff _ k hK] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hFZero : Tendsto (fun n => ∫ k, F n k) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) G hFI hDom hGI hDecay
  filter_upwards [hi, hFI, hDom, (tendsto_order.mp hFZero).2 δ hδ] with n hni hnm hnd hnδ
  have hf : Integrable (F n) volume := hGI.mono' hnm hnd
  calc
    ‖∫ k, Z n j k‖ ≤ ∫ k, ‖Z n j k‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ k, F n k + δ * W n j k := by
      apply integral_mono (hni j).norm (hf.add ((hWInt n j).const_mul δ))
      intro k
      change ‖Z n j k‖ ≤ F n k + δ * W n j k
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ = (∫ k, F n k) + δ * ∫ k, W n j k := by
      rw [integral_add hf ((hWInt n j).const_mul δ), integral_const_mul]
    _ < ε := by
      have he : δ * (∫ k, W n j k) ≤ δ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hBudget n) hδ.le
      exact (add_lt_add_of_lt_of_le hnδ he).trans_eq (by dsimp only [δ]; ring)

end QG.Scalar.Scattering
