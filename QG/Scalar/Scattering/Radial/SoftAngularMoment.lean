import QG.Scalar.Scattering.Clustering.FastCubicCompact
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandNorm
import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTraceMoving

/-! Decay of finite angular projections of the complementary incoming profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel

attribute [local instance] pairSpectralMeasureFiniteMeasure

/-- An angular moment of the incoming profile at the observed hard total
and marked momentum. -/
def softAngularMoment (c : Constants) (a t : ℝ) (u : Sector 2) (g : Angle → ℂ) : Sector 3 :=
  fun k j => ∫ n, g n * softShiftProfile c a t (symmetrize u)
    (Fin.snoc (boostedRestPair (total (firstTwo k)) n) (k 2)) j ∂phaseTwo

private theorem softAngular_profile_snoc (c : Constants) (a t : ℝ) (u : Sector 2)
    (q : Shell 2) (l : Space3) (j : Spins 3) :
    softShiftProfile c a t u (Fin.snoc q l) j =
      ((-c.vertex / (2 * ‖l‖) : ℝ) : ℂ) *
        (softTrace c a none q l (j 2) - softTrace c a (some t) q l (j 2)) * u q (firstTwo j) := by
  have hFirst : firstTwo (Fin.snoc q l) = q := by
    funext i
    fin_cases i <;> rfl
  have hLast : (Fin.snoc q l : Shell 3) 2 = l := Fin.snoc_last _ _
  simp only [softShiftProfile, hFirst, hLast]

private theorem softAngular_symmetrize_measurable {u : Sector 2}
    (hu : ∀ i : Spins 2, Measurable (fun q : Shell 2 => u q i)) (j : Spins 2) :
    Measurable (fun q : Shell 2 => symmetrize u q j) := by
  unfold symmetrize
  refine (Finset.measurable_sum _ fun σ _ => ?_).div_const _
  exact (hu (j ∘ σ)).comp (Boson.shell_perm_preserving σ).measurable

private theorem softAngular_symmetrize_bound {c : Constants} {A : Set (Shell 2)}
    {F : Set (Sector 2)} (hF : SmoothPackets c F A) :
    ∃ M ≥ (0 : ℝ), ∀ u ∈ F, ∀ q j, ‖symmetrize u q j‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hF.2 0
  let M := max M₀ 0
  refine ⟨M, le_max_right _ _, fun u hu q j => ?_⟩
  have hFact : 0 < ((2 : ℕ).factorial : ℝ) := by norm_num
  rw [symmetrize, norm_div, Complex.norm_natCast, div_le_iff₀ hFact]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin 2), M := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun σ _ => by
        simpa only [norm_iteratedFDeriv_zero] using
          (hM₀ u hu (j ∘ σ) (q ∘ σ)).trans (le_max_left M₀ 0))
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul, mul_comm]

private theorem softAngularMoment_measurable (c : Constants) (a t : ℝ)
    {u : Sector 2} (hu : ∀ i : Spins 2, Measurable (fun q : Shell 2 => u q i))
    {g : Angle → ℂ} (hg : Measurable g) (j : Spins 3) :
    Measurable (fun k : Shell 3 => softAngularMoment c a t u g k j) := by
  have hFirst : Measurable (firstTwo : Shell 3 → Shell 2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_pi_apply (0 : Fin 3)
    · exact measurable_pi_apply (1 : Fin 3)
  have hTotal : Measurable (total : Shell 2 → Four) := by
    unfold total nullVec
    fun_prop
  have hShell : Measurable (Prod.fst : Shell 3 × Angle → Shell 3) := measurable_fst
  have hAngle : Measurable (Prod.snd : Shell 3 × Angle → Angle) := measurable_snd
  have hLeg : Measurable (fun x : Shell 3 × Angle => x.1 2) :=
    (measurable_pi_apply (2 : Fin 3)).comp hShell
  let q (x : Shell 3 × Angle) := boostedRestPair (total (firstTwo x.1)) x.2
  have hParam : Measurable (fun x : Shell 3 × Angle => (total (firstTwo x.1), x.2)) :=
    ((hTotal.comp hFirst).comp hShell).prodMk hAngle
  have hq : Measurable q := by
    have h := measurable_boostedRestPair.comp hParam
    exact h
  let k' (x : Shell 3 × Angle) : Shell 3 := Fin.snoc (q x) (x.1 2)
  have hk' : Measurable k' := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [k', Fin.snoc_last] using hLeg
    · have hj : Measurable (fun x : Shell 3 × Angle => q x j) :=
        (measurable_pi_apply j).comp hq
      simpa only [k', Fin.snoc_castSucc] using hj
  have hw : Measurable (fun k : Shell 3 => softShiftProfile c a t (symmetrize u) k j) :=
    (softShift_measurable c 0 0 a t (softAngular_symmetrize_measurable hu) j).2
  let f (x : Shell 3 × Angle) := g x.2 * softShiftProfile c a t (symmetrize u) (k' x) j
  have hf : Measurable f := (hg.comp hAngle).mul (hw.comp hk')
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Every bounded measurable angular test sees decay of the incoming
profile along escaping scaled dates, even for moving smooth packets. -/
theorem softAngularMoment_decay {c : Constants} {A : Set (Shell 2)} (hA : IsCompact A)
    {F : Set (Sector 2)} (hF : SmoothPackets c F A)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F)
    {a t : ℕ → ℝ} (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (cocompact ℝ))
    {g : Angle → ℂ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ n, ‖g n‖ ≤ B)
    (k : Shell 3) (hk : total (firstTwo k) ∈ futureCone) (hl : k 2 ≠ 0) (j : Spins 3) :
    Tendsto (fun n => softAngularMoment c (a n) (t n) (u n) g k j) atTop (𝓝 0) := by
  let Q := total (firstTwo k)
  let q := boostedRestPair Q
  have hq : Measurable q := by
    have h : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
    exact h.of_uncurry_left
  obtain ⟨M, hM, hPrice⟩ := softAngular_symmetrize_bound hF
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨s, hs, v, hv, _, hLim⟩ := fastCubic_compact hA hF (u ∘ b) (fun n => hu (b n))
  let m := b ∘ s
  let f (n : ℕ) (ω : Angle) := g ω * symmetrize (u (m n)) (q ω) (firstTwo j)
  have hf (n : ℕ) : Measurable (f n) := hg.mul
    ((softAngular_symmetrize_measurable
      (fun i => ((hF.1 _ (hu (m n))).2.2 i 0).continuous.measurable) (firstTwo j)).comp hq)
  have hfB (n : ℕ) (ω : Angle) : ‖f n ω‖ ≤ B * M :=
    (norm_mul _ _).trans_le
      (mul_le_mul (hgB ω) (hPrice _ (hu (m n)) (q ω) (firstTwo j)) (norm_nonneg _) hB)
  have hfLim (ω : Angle) :
      Tendsto (fun n => f n ω) atTop (𝓝 (g ω * symmetrize v (q ω) (firstTwo j))) := by
    unfold f symmetrize
    refine Tendsto.const_mul _ ((tendsto_finsetSum _ fun σ _ => ?_).div_const _)
    exact fastCubic_compact_moving hv hLim
      (tendsto_const_nhds (x := q ω ∘ σ)) (firstTwo j ∘ σ)
  have hTrace := softTrace_decay_moving c Q hk (k 2) hl (j 2) (a := a ∘ m) (t := t ∘ m)
    (ht.comp (hb.comp hs.tendsto_atTop)) hf (mul_nonneg hB hM) hfB hfLim
  let L : ℂ := ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)
  have hScaled := hTrace.const_mul L
  rw [mul_zero] at hScaled
  refine ⟨s, hScaled.congr fun n => ?_⟩
  change L * (∫ ω, f n ω * (softTrace c (a (m n)) none (q ω) (k 2) (j 2) -
    softTrace c (a (m n)) (some (t (m n))) (q ω) (k 2) (j 2)) ∂phaseTwo) =
    softAngularMoment c (a (m n)) (t (m n)) (u (m n)) g k j
  rw [← integral_const_mul, softAngularMoment]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [softAngular_profile_snoc, L, f, q, Q]
  ring

/-- On the compact hard observation band, the angular moment belongs to
the Cartesian square-integrable sectors and tends to zero in their norm. -/
theorem softAngularMoment_norm {c : Constants} {U V A : Set (Shell 2)} {r R : ℝ}
    (hUV : Hard U V) (hr : 0 < r) (hA : IsCompact A)
    {F : Set (Sector 2)} (hF : SmoothPackets c F A)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F)
    {a t : ℕ → ℝ} (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (cocompact ℝ))
    {g : Angle → ℂ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ n, ‖g n‖ ≤ B) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    (∀ᶠ n in atTop, ∀ i,
      MemLp (fun k => cartesian c (P.indicator (softAngularMoment c (a n) (t n) (u n) g)) k i)
        2 volume) ∧
      Tendsto (fun n => normSector
        (cartesian c (P.indicator (softAngularMoment c (a n) (t n) (u n) g)))) atTop (𝓝 0) := by
  intro P
  obtain ⟨hP, ⟨δ, hδ, hLegs⟩, hCone, E, hE, hEnergy⟩ := softBand_data (R := R) hUV hr
  obtain ⟨M, hM, hPrice⟩ := softAngular_symmetrize_bound hF
  let L := |c.vertex| / (2 * r)
  have hL : 0 ≤ L := by unfold L; positivity
  let D := 4 * E + 4 * E
  have hD : 0 ≤ D := by unfold D; positivity
  let C := B * (L * D * M)
  have hC : 0 ≤ C := mul_nonneg hB (mul_nonneg (mul_nonneg hL hD) hM)
  let z (n : ℕ) := softAngularMoment c (a n) (t n) (u n) g
  have hMeas (n : ℕ) (j : Spins 3) : Measurable (fun k => z n k j) :=
    softAngularMoment_measurable c _ _ (fun i => ((hF.1 _ (hu n)).2.2 i 0).continuous.measurable) hg j
  have hBound (n : ℕ) (k : Shell 3) (hk : k ∈ P) (j : Spins 3) :
      ‖z n k j‖ ≤ C * phaseTwo.real univ := by
    have hTotal : (total (firstTwo k)).1 ≤ E := by
      apply le_trans _ (hEnergy k hk)
      rw [total, total, Fin.sum_univ_two, Fin.sum_univ_three]
      change ‖k 0‖ + ‖k 1‖ ≤ ‖k 0‖ + ‖k 1‖ + ‖k 2‖
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hPrefix : ‖((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)‖ ≤ L := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hk.2.1 (by norm_num))
    unfold z softAngularMoment
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => ?_)
    let q := boostedRestPair (total (firstTwo k)) ω
    have hTrace (d : Option ℝ) : ‖softTrace c (a n) d q (k 2) (j 2)‖ ≤ 4 * E := by
      refine (norm_softTrace_le c (a n) d q (hCone k hk).2 (j 2)).trans ?_
      unfold q
      rw [total_boostedRestPair _ (hCone k hk).1]
      exact mul_le_mul_of_nonneg_left hTotal (by norm_num)
    rw [softAngular_profile_snoc, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (hgB ω)
      (mul_le_mul (mul_le_mul hPrefix ((norm_sub_le _ _).trans (add_le_add (hTrace none)
        (hTrace (some (t n))))) (norm_nonneg _) hL)
        (hPrice _ (hu n) q (firstTwo j)) (norm_nonneg _) (mul_nonneg hL hD))
      (by positivity) hB
  obtain ⟨hMem, hNorm⟩ := softBand_norm c hP hδ hLegs (w := z) (Eventually.of_forall hMeas)
    (mul_nonneg hC measureReal_nonneg) (Eventually.of_forall hBound)
  refine ⟨hMem, hNorm ?_⟩
  filter_upwards [ae_restrict_mem hP.measurableSet] with k hk j
  exact softAngularMoment_decay hA hF hu ht hg hB hgB k (hCone k hk).1 (hCone k hk).2 j

end QG.Scalar.Scattering
