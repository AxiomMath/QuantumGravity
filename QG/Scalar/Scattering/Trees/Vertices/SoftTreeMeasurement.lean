import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.Trees.Vertices.SoftTreePrice
import QG.Scalar.Scattering.Trees.Vertices.SoftTreeSection
import QG.Scalar.Scattering.Trees.Vertices.TreeMeasurable

/-! Measurability and a uniform observation-band bound for the incident shift. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem softTreeRest_measurable :
    Measurable (fun z : Shell 2 × Angle => boostedRestPair (total z.1) z.2) := by
  have hTotal : Measurable (total : Shell 2 → Four) := by
    unfold total nullVec
    fun_prop
  have hShell : Measurable (Prod.fst : Shell 2 × Angle → Shell 2) := measurable_fst
  have hAngle : Measurable (Prod.snd : Shell 2 × Angle → Angle) := measurable_snd
  have hParam : Measurable (fun z : Shell 2 × Angle => (total z.1, z.2)) :=
    (hTotal.comp hShell).prodMk hAngle
  have hRest := measurable_boostedRestPair.comp hParam
  exact hRest

/-- Each spin component is jointly measurable in the outgoing hard pair
and the rest-frame direction. -/
theorem softTreeKernel_measurable (c : Constants) {u : Sector 2}
    (hu : ∀ i : Spins 2, Measurable (fun p : Shell 2 => u p i)) (j : Spins 2) :
    Measurable (fun z : Shell 2 × Angle => softTreeKernel c u z.1 j z.2) := by
  let p (z : Shell 2 × Angle) := boostedRestPair (total z.1) z.2
  have hp : Measurable p := softTreeRest_measurable
  have hPair : Measurable (fun z : Shell 2 × Angle => (p z, z.1)) :=
    hp.prodMk measurable_fst
  have hSymm (i : Spins 2) : Measurable (fun z => symmetrize u (p z) i) := by
    unfold symmetrize
    refine (Finset.measurable_sum _ fun σ _ => ?_).div_const _
    have hPerm : Measurable (fun z : Shell 2 × Angle => p z ∘ σ) :=
      measurable_pi_iff.mpr fun s => (measurable_pi_apply (σ s)).comp hp
    exact (hu (i ∘ σ)).comp hPerm
  unfold softTreeKernel
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_treeEntry c i j).comp hPair).div_const _).mul (hSymm i)

/-- Integration against the finite angular measure gives a measurable
three-body spin component for every scale and signed date. -/
theorem softIncidentShift_measurable (c : Constants) (a t : ℝ) {u : Sector 2}
    (hu : ∀ i : Spins 2, Measurable (fun p : Shell 2 => u p i)) (j : Spins 3) :
    Measurable (fun k : Shell 3 => softIncidentShift c a t u k j) := by
  have hFirst : Measurable (firstTwo : Shell 3 → Shell 2) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · change Measurable (fun k : Shell 3 => k 0)
      exact measurable_pi_apply (0 : Fin 3)
    · change Measurable (fun k : Shell 3 => k 1)
      exact measurable_pi_apply (1 : Fin 3)
  let q (z : Shell 3 × Angle) := firstTwo z.1
  let p (z : Shell 3 × Angle) := boostedRestPair (total (q z)) z.2
  let l (z : Shell 3 × Angle) := z.1 2
  have hq : Measurable q := hFirst.comp
    (measurable_fst : Measurable (Prod.fst : Shell 3 × Angle → Shell 3))
  have hAngle : Measurable (Prod.snd : Shell 3 × Angle → Angle) := measurable_snd
  have hPair : Measurable (fun z : Shell 3 × Angle => (q z, z.2)) := hq.prodMk hAngle
  have hp : Measurable p := by
    have h := softTreeRest_measurable.comp hPair
    exact h
  have hLeg : Measurable (fun k : Shell 3 => k 2) := measurable_pi_apply (2 : Fin 3)
  have hl : Measurable l := hLeg.comp measurable_fst
  have hTraceParam : Measurable (fun z : Shell 3 × Angle => (p z, l z)) := hp.prodMk hl
  have hTrace (s : Option ℝ) : Measurable (fun z => softTrace c a s (p z) (l z) (j 2)) := by
    have h := (measurable_softTrace c a s (j 2)).comp hTraceParam
    exact h
  have hKernel : Measurable (fun z : Shell 3 × Angle =>
      softTreeKernel c u (q z) (firstTwo j) z.2) := by
    have h := (softTreeKernel_measurable c hu (firstTwo j)).comp hPair
    exact h
  let g (k : Shell 3) := -c.vertex / (2 * ‖k 2‖)
  have hg : Measurable g := measurable_const.div (hLeg.norm.const_mul 2)
  have hPrefactor : Measurable (fun k : Shell 3 => (g k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hg
  let f (z : Shell 3 × Angle) := softTreeKernel c u (q z) (firstTwo j) z.2 *
    (softTrace c a none (p z) (l z) (j 2) - softTrace c a (some t) (p z) (l z) (j 2))
  have hf : Measurable f := hKernel.mul ((hTrace none).sub (hTrace (some t)))
  have hIntegral : Measurable (fun k : Shell 3 => ∫ n, f (k, n) ∂phaseTwo) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  change Measurable (fun k : Shell 3 => (g k : ℂ) * ∫ n, f (k, n) ∂phaseTwo)
  exact hPrefactor.mul hIntegral

/-- The hard angular coefficient is bounded on the entire output band
and for every incident packet in the family. -/
theorem softTreeKernel_bound {c : Constants} {U V : Set (Shell 2)}
    {F : Set (Sector 2)} (hUV : Hard U V) (hF : SmoothPackets c F U) :
    ∃ C ≥ (0:ℝ), ∀ u ∈ F, ∀ q ∈ V, ∀ i n, ‖softTreeKernel c u q i n‖ ≤ C := by
  obtain ⟨T,hT,htree⟩ := softTree_price hUV hF
  refine ⟨(Fintype.card (Spins 2) : ℝ) * T, by positivity, ?_⟩
  intro u hu q hq i n
  obtain ⟨δ,hδ,_,hleg,_⟩ := hUV.2.2
  have h := hleg q hq
  have hp := future_total_of_massShell (p := q)
    ⟨fun j => norm_pos_iff.mp (hδ.trans_le (h.1 j)), hδ.trans_le h.2⟩
  unfold softTreeKernel
  calc
    _ ≤ ∑ _j : Spins 2, T :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
        htree u hu q hq _ (total_boostedRestPair _ hp n) s i)
    _ = _ := by simp [nsmul_eq_mul]

/-- The exact incident term has a common pointwise bound over the smooth
family and the observation band, uniform in scale, signed date and spin. -/
theorem softIncidentShift_bound {c : Constants} {U V : Set (Shell 2)}
    {F : Set (Sector 2)} {r : ℝ} (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hr : 0 < r) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ a t : ℝ, ∀ u ∈ F, ∀ k : Shell 3,
      firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R → ∀ j, ‖softIncidentShift c a t u k j‖ ≤ C := by
  obtain ⟨K, hK, hTree⟩ := softTreeKernel_bound hUV hF
  obtain ⟨_, _, hFuture, E, hE, hEnergy⟩ := softBand_data (R := R) hUV hr
  let M := K * (8 * E) * phaseTwo.real univ
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK (by positivity)) measureReal_nonneg
  refine ⟨|c.vertex| / (2 * r) * M, mul_nonneg (by positivity) hM, ?_⟩
  intro a t u hu k hk hBand j
  let q := firstTwo k
  let p (n : Angle) := boostedRestPair (total q) n
  let l := k 2
  have hP : total q ∈ futureCone ∧ l ≠ 0 := hFuture k ⟨hk, hBand⟩
  have hTotal (n : Angle) : total (p n) = total q :=
    total_boostedRestPair (total q) hP.1 n
  have hHardEnergy : (total q).1 ≤ E := by
    apply le_trans _ (hEnergy k ⟨hk, hBand⟩)
    rw [total, total, Fin.sum_univ_two, Fin.sum_univ_three]
    change ‖k 0‖ + ‖k 1‖ ≤ ‖k 0‖ + ‖k 1‖ + ‖k 2‖
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hKernel := hTree u hu q hk (firstTwo j)
  have hTrace (n : Angle) (s : Option ℝ) : ‖softTrace c a s (p n) l (j 2)‖ ≤ 4 * E := by
    refine (norm_softTrace_le c a s (p n) hP.2 (j 2)).trans ?_
    rw [hTotal n]
    exact mul_le_mul_of_nonneg_left hHardEnergy (by norm_num)
  let f (n : Angle) := softTreeKernel c u q (firstTwo j) n *
    (softTrace c a none (p n) l (j 2) - softTrace c a (some t) (p n) l (j 2))
  have hPoint (n : Angle) : ‖f n‖ ≤ K * (8 * E) := by
    have hSub := (norm_sub_le _ _).trans (add_le_add (hTrace n none) (hTrace n (some t)))
    rw [show 4 * E + 4 * E = 8 * E by ring] at hSub
    rw [show ‖f n‖ = _ from norm_mul _ _]
    exact mul_le_mul (hKernel n) hSub (norm_nonneg _) hK
  have hIntegral : ‖∫ n, f n ∂phaseTwo‖ ≤ M :=
    norm_integral_le_of_norm_le_const (ae_of_all _ hPoint)
  have hPrefactor : ‖((-c.vertex / (2 * ‖l‖) : ℝ) : ℂ)‖ ≤ |c.vertex| / (2 * r) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hBand.1 (by norm_num))
  change ‖((-c.vertex / (2 * ‖l‖) : ℝ) : ℂ) * ∫ n, f n ∂phaseTwo‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul hPrefactor hIntegral (norm_nonneg _) (by positivity)

end QG.Scalar.Scattering
