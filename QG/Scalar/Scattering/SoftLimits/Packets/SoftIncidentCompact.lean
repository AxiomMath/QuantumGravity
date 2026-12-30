import QG.Scalar.Scattering.Clustering.FastCubicCompact
import QG.Scalar.Scattering.Shifts.Shift
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandNorm
import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTracePrice

/-! Compactness of the complementary formation profile at a finite scaled date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

private def softIncident_limitTrace (c : Constants) (w : ℝ) (q : Shell 2)
    (l : Space3) : Component → ℂ
  | .inl (b, e) => ∑ i : Fin 2,
      (Tsoft (nullVec (q i)) (unitDirection l) b e : ℂ) *
        cis (w * ‖l‖ / c.hbar * (1 - ⟪unitDirection (q i), unitDirection l⟫_ℝ))
  | .inr _ => 0

private theorem softIncident_trace_tendsto (c : Constants) {a t : ℕ → ℝ} {w : ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (𝓝 w))
    (q : Shell 2) (l : Space3) (j : Component) :
    Tendsto (fun n => softTrace c (a n) none q l j - softTrace c (a n) (some (t n)) q l j)
      atTop (𝓝 (softIncident_limitTrace c w q l j)) := by
  let d (n : ℕ) := a n ^ 6 * t n * ‖l‖ / c.hbar
  let d₀ := w * ‖l‖ / c.hbar
  have hd : Tendsto d atTop (𝓝 d₀) := (ht.mul_const ‖l‖).div_const c.hbar
  have hDen : Tendsto (fun n => 1 + |Real.log (a n)|) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_abs_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp ha))
  have hChar : Tendsto (fun n => shiftChar (d n / (1 + |Real.log (a n)|))) atTop (𝓝 1) := by
    rw [← shiftChar_zero]
    exact continuous_shiftChar.continuousAt.tendsto.comp (hd.div_atTop hDen)
  have hCis : Continuous cis :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rcases j with ⟨b, e⟩ | ⟨⟩
  · simp only [softIncident_limitTrace, softTrace, formation, ← Finset.sum_sub_distrib,
      ← mul_sub, sub_sub_cancel]
    refine tendsto_finsetSum _ fun i _ => ?_
    let z := 1 - ⟪unitDirection (q i), unitDirection l⟫_ℝ
    have hPhase : Tendsto (fun n => cis (d n * z)) atTop (𝓝 (cis (d₀ * z))) :=
      hCis.continuousAt.tendsto.comp (hd.mul_const z)
    simpa only [mul_one, d, d₀, z] using
      (hPhase.mul hChar).const_mul (Tsoft (nullVec (q i)) (unitDirection l) b e : ℂ)
  · simpa only [softIncident_limitTrace, softTrace, sub_zero] using
      (tendsto_const_nhds (x := (0 : ℂ)))

/-- Along a subsequence, the exact complementary formation profiles
converge in Cartesian sector norm on the hard observation band whenever
the scaled dates have a finite limit. -/
theorem softIncident_compact {c : Constants} {U V A : Set (Shell 2)} {r R : ℝ}
    (hUV : Hard U V) (hr : 0 < r) (hA : IsCompact A)
    {F : Set (Sector 2)} (hF : SmoothPackets c F A) {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) {w : ℝ}
    (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (𝓝 w)) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : Sector 3,
      (∀ i, MemLp (fun k => cartesian c (P.indicator v) k i) 2 volume) ∧
        Tendsto (fun n => normSector (cartesian c (P.indicator
          (softShiftProfile c (a (s n)) (t (s n)) (symmetrize (u (s n))) - v)))) atTop (𝓝 0) := by
  intro P
  obtain ⟨s, hs, g, hg, _, hUniform⟩ := fastCubic_compact hA hF u hu
  let z (n : ℕ) := softShiftProfile c (a (s n)) (t (s n)) (symmetrize (u (s n)))
  let v : Sector 3 := fun k j => ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ) *
    softIncident_limitTrace c w (firstTwo k) (k 2) (j 2) * symmetrize g (firstTwo k) (firstTwo j)
  have hSymmLim (q : Shell 2) (i : Spins 2) :
      Tendsto (fun n => symmetrize (u (s n)) q i) atTop (𝓝 (symmetrize g q i)) := by
    unfold symmetrize
    refine (tendsto_finsetSum _ fun σ _ => ?_).div_const _
    exact fastCubic_compact_moving hg hUniform
      (tendsto_const_nhds (x := q ∘ σ)) (i ∘ σ)
  have hScale : Tendsto (a ∘ s) atTop (𝓝[>] 0) := ha.comp hs.tendsto_atTop
  have hDate : Tendsto (fun n => (a ∘ s) n ^ 6 * (t ∘ s) n) atTop (𝓝 w) :=
    ht.comp hs.tendsto_atTop
  have hPoint (k : Shell 3) (j : Spins 3) : Tendsto (fun n => z n k j) atTop (𝓝 (v k j)) := by
    have hTrace := softIncident_trace_tendsto c hScale hDate (firstTwo k) (k 2) (j 2)
    exact (hTrace.const_mul ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)).mul
      (hSymmLim (firstTwo k) (firstTwo j))
  have hSymmMeas (n : ℕ) (i : Spins 2) : Measurable (fun q => symmetrize (u (s n)) q i) := by
    apply Continuous.measurable
    unfold symmetrize
    refine (continuous_finsetSum _ fun σ _ => ?_).div_const _
    exact (((hF.1 _ (hu (s n))).2.2 (i ∘ σ) 0).continuous).comp
      (continuous_pi fun j => continuous_apply (σ j))
  have hMeas (n : ℕ) (j : Spins 3) : Measurable (fun k => z n k j) :=
    (softShift_measurable c 0 0 (a (s n)) (t (s n)) (hSymmMeas n) j).2
  have hLimitMeas (j : Spins 3) : Measurable (fun k => v k j) :=
    measurable_of_tendsto_metrizable (fun n => hMeas n j) (tendsto_pi_nhds.mpr fun k => hPoint k j)
  obtain ⟨hP, ⟨δ, hδ, hLegs⟩, hCone, E, hE, hEnergy⟩ := softBand_data (R := R) hUV hr
  obtain ⟨M₀, hM₀⟩ := hF.2 0
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hSymmPrice (n : ℕ) (q : Shell 2) (i : Spins 2) : ‖symmetrize (u (s n)) q i‖ ≤ M := by
    have hFact : 0 < ((2 : ℕ).factorial : ℝ) := by norm_num
    rw [symmetrize, norm_div, Complex.norm_natCast, div_le_iff₀ hFact]
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin 2), M := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun σ _ => by
          simpa only [norm_iteratedFDeriv_zero] using
            (hM₀ _ (hu (s n)) (i ∘ σ) (q ∘ σ)).trans (le_max_left M₀ 0))
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul, mul_comm]
  let B := |c.vertex| / (2 * r)
  have hB : 0 ≤ B := by unfold B; positivity
  let C := B * (4 * E + 4 * E) * M
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (by positivity)) hM
  have hPrice (n : ℕ) (k : Shell 3) (hk : k ∈ P) (j : Spins 3) : ‖z n k j‖ ≤ C := by
    have hPairEnergy : (total (firstTwo k)).1 ≤ E := by
      apply le_trans _ (hEnergy k hk)
      rw [total, total, Fin.sum_univ_two, Fin.sum_univ_three]
      change ‖k 0‖ + ‖k 1‖ ≤ ‖k 0‖ + ‖k 1‖ + ‖k 2‖
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hTrace (d : Option ℝ) :
        ‖softTrace c (a (s n)) d (firstTwo k) (k 2) (j 2)‖ ≤ 4 * E :=
      (norm_softTrace_le c (a (s n)) d (firstTwo k) (hCone k hk).2 (j 2)).trans
        (mul_le_mul_of_nonneg_left hPairEnergy (by norm_num))
    have hPrefactor : ‖((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hk.2.1 (by norm_num))
    unfold z
    rw [softShiftProfile, norm_mul, norm_mul]
    exact mul_le_mul
      (mul_le_mul hPrefactor ((norm_sub_le _ _).trans (add_le_add (hTrace none) (hTrace (some _))))
        (norm_nonneg _) hB) (hSymmPrice n (firstTwo k) (firstTwo j)) (norm_nonneg _)
      (mul_nonneg hB (by positivity))
  have hLimitPrice (k : Shell 3) (hk : k ∈ P) (j : Spins 3) : ‖v k j‖ ≤ C :=
    le_of_tendsto (hPoint k j).norm (Eventually.of_forall fun n => hPrice n k hk j)
  refine ⟨s, hs, v, ?_, ?_⟩
  · obtain ⟨_, hMem⟩ := (softBand_norm c hP hδ hLegs (w := fun _ => v)
      (Eventually.of_forall fun _ => hLimitMeas) hC (Eventually.of_forall fun _ => hLimitPrice)).1.exists
    exact hMem
  · let e (n : ℕ) := z n - v
    have hErrorMeas (n : ℕ) (j : Spins 3) : Measurable (fun k => e n k j) :=
      (hMeas n j).sub (hLimitMeas j)
    have hErrorPrice (n : ℕ) (k : Shell 3) (hk : k ∈ P) (j : Spins 3) : ‖e n k j‖ ≤ C + C :=
      (norm_sub_le _ _).trans (add_le_add (hPrice n k hk j) (hLimitPrice k hk j))
    refine (softBand_norm c hP hδ hLegs (w := e) (Eventually.of_forall hErrorMeas)
      (add_nonneg hC hC) (Eventually.of_forall hErrorPrice)).2 ?_
    exact ae_of_all _ fun k j => by
      simpa only [e, Pi.sub_apply, sub_self] using
        (hPoint k j).sub (tendsto_const_nhds (x := v k j))

end QG.Scalar.Scattering
