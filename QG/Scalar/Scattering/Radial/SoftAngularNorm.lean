import QG.Scalar.Scattering.Radial.SoftAngularImage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandPairing
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContraction
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

/-! A common output-norm comparison for the complete angular sum
and for individual bands on enlarged radial images. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

attribute [local instance] pairSpectralMeasureFiniteMeasure

open private softAngular_symmetrize_bound softAngular_symmetrize_measurable
  from QG.Scalar.Scattering.Radial.SoftAngularMoment
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private softPacket_value_close from QG.Scalar.Scattering.SoftLimits.Packets.SoftContraction

def SoftAngularInput (P : Set (Shell 2)) (M : ℝ) (u : Sector 2) : Prop :=
  (∀ i, Measurable (fun p => u p i)) ∧ (∀ p i, ‖u p i‖ ≤ M) ∧
    ∀ p ∉ P, ∀ i, u p i = 0

def SoftAngularBound (P : Set (Shell 2)) (Q : Set (Shell 3)) (C a : ℝ)
    (B : KernelRS 2 3) : Prop :=
  (∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j)) ∧
    ∀ k ∈ Q, ∀ n : Angle, softPolePair a k n ∈ P →
      ∀ i j, ‖B (softPolePair a k n) k i j‖ ≤ C

variable {c : Constants} {U P : Set (Shell 2)} {Q : Set (Shell 3)}
  {F : Set (Sector 2)} {M C : ℝ}

theorem softAngularInput_smooth (hU : IsCompact U) (hF : SmoothPackets c F U) :
    ∃ M ≥ (0:ℝ), ∀ u ∈ F, SoftAngularInput (permutedShellSet U) M (symmetrize u) := by
  obtain ⟨M,hM,h⟩ := softAngular_symmetrize_bound hF
  refine ⟨M,hM,fun u hu =>
    ⟨softAngular_symmetrize_measurable (u := u)
      (fun i => ((hF.1 u hu).2.2 i 0).continuous.measurable), h u hu, ?_⟩⟩
  intro p hp i
  have hz (σ : Equiv.Perm (Fin 2)) : u (p ∘ σ) (i ∘ σ) = 0 := by
    by_contra hne
    exact hp ⟨σ,fastFive_mem_of_smooth_ne_zero hU.isClosed hF hu hne⟩
  simp only [symmetrize,hz,Finset.sum_const_zero,zero_div]

theorem softAngularInput_close (hF : SmoothPackets c F U)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F)
    {p : ℕ → Shell 2} {x : Shell 2} (hp : Tendsto p atTop (𝓝 x)) (i : Spins 2) :
    Tendsto (fun n => symmetrize (u n) (p n) i - symmetrize (u n) x i) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin 2))) (fun σ _ =>
    softPacket_value_close hF (Eventually.of_forall hu)
      (tendsto_const_nhds (x := x ∘ σ))
      (show Tendsto (fun n => p n ∘ σ) atTop (𝓝 (x ∘ σ)) from
        tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mp hp (σ b)) (i ∘ σ))
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at hsum
  simpa only [symmetrize,← sub_div,zero_div] using hsum.div_const ((2:ℕ).factorial : ℂ)

theorem SoftAngularBound.sum_le {a : ℝ} {B : KernelRS 2 3}
    (hB : SoftAngularBound P Q C a B) (hC : 0 ≤ C) {u : Sector 2}
    (hu : SoftAngularInput P M u) {k : Shell 3} (hk : k ∈ Q) (j : Spins 3) (n : Angle) :
    ‖softAngularSum B a u k j n‖ ≤ Fintype.card (Spins 2) * (C*M) := by
  let p := softPolePair a k n
  calc
    _ ≤ ∑ _i : Spins 2, C*M := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      by_cases hp : p ∈ P
      · rw [norm_mul]
        exact mul_le_mul (hB.2 k hk n hp i j) (hu.2.1 p i) (norm_nonneg _) hC
      change ‖B p k i j * u p i‖ ≤ C * M
      rw [hu.2.2 p hp i,mul_zero,norm_zero]
      exact mul_nonneg hC ((norm_nonneg _).trans (hu.2.1 p i))
    _ = _ := by simp [nsmul_eq_mul]

private theorem softAngularSum_tendsto {B : ℕ → KernelRS 2 3} {D : KernelRS 2 3}
    {a : ℕ → ℝ} {u v : ℕ → Sector 2}
    (hP : IsClosed P) (ha : Tendsto a atTop (𝓝[>] 0))
    (hu : ∀ n, SoftAngularInput P M (u n)) (hv : ∀ n, SoftAngularInput P M (v n))
    (hmove : ∀ {p : ℕ → Shell 2} {x}, Tendsto p atTop (𝓝 x) → ∀ i,
      Tendsto (fun n => u n (p n) i - v n x i) atTop (𝓝 0))
    {k : Shell 3} (hk : total (firstTwo k) ∈ futureCone) (θ : Angle)
    (h : softPolePair 0 k θ ∈ P → ∀ i j, Tendsto
      (fun n => B n (softPolePair (a n) k θ) k i j) atTop (𝓝 (D (softPolePair 0 k θ) k i j)))
    (j : Spins 3) :
    Tendsto (fun n => softAngularSum (B n) (a n) (u n) k j θ -
      softAngularSum D 0 (v n) k j θ) atTop (𝓝 0) := by
  let p (n : ℕ) := softPolePair (a n) k θ
  let x := softPolePair 0 k θ
  have hp : Tendsto p atTop (𝓝 x) := by
    unfold x
    rw [softPolePair_zero]
    exact softPolePair_limit ha tendsto_const_nhds hk θ
  have hterm (i : Spins 2) :
      Tendsto (fun n => B n (p n) k i j * u n (p n) i - D x k i j * v n x i) atTop (𝓝 0) := by
    by_cases hx : x ∈ P
    · have h₁ := (h hx i j).sub (tendsto_const_nhds (x := D x k i j))
      rw [sub_self] at h₁
      have h₂ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ (fun n => u n (p n) i)) :=
        ⟨M,show ∀ᶠ n in atTop, ‖u n (p n) i‖ ≤ M from Eventually.of_forall fun n => (hu n).2.1 _ _⟩
      have h₃ := (h₁.zero_mul_isBoundedUnder_le h₂).add ((hmove hp i).const_mul (D x k i j))
      rw [mul_zero,add_zero] at h₃
      refine h₃.congr fun n => ?_
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp.eventually (hP.isOpen_compl.mem_nhds hx)] with n hn
    rw [(hu n).2.2 _ hn i,(hv n).2.2 _ hx i,mul_zero,mul_zero,sub_zero]
  simpa only [softAngularSum,Finset.sum_sub_distrib,Finset.sum_const_zero,p,x] using
    tendsto_finsetSum Finset.univ fun i _ => hterm i

/-- Both the observation and the input may move. The error tends to zero
in Cartesian sector norm on the whole output band. -/
theorem softAngular_norm {B : ℕ → KernelRS 2 3} {D : KernelRS 2 3}
    {a : ℕ → ℝ} {u v : ℕ → Sector 2} (hP : IsClosed P) (hQ : IsCompact Q)
    {δ : ℝ} (hδ : 0 < δ) (hleg : ∀ k ∈ Q, ∀ b, δ ≤ ‖k b‖)
    (hcone : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone)
    (ha : Tendsto a atTop (𝓝[>] 0))
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : ∀ᶠ n in atTop, SoftAngularBound P Q C (a n) (B n))
    (hD : SoftAngularBound P Q C 0 D)
    (hu : ∀ n, SoftAngularInput P M (u n)) (hv : ∀ n, SoftAngularInput P M (v n))
    (hmove : ∀ {p : ℕ → Shell 2} {x}, Tendsto p atTop (𝓝 x) → ∀ i,
      Tendsto (fun n => u n (p n) i - v n x i) atTop (𝓝 0))
    (h : ∀ᵐ k ∂volume.restrict Q, ∀ᵐ θ ∂phaseTwo, softPolePair 0 k θ ∈ P →
      ∀ i j, Tendsto (fun n => B n (softPolePair (a n) k θ) k i j) atTop
        (𝓝 (D (softPolePair 0 k θ) k i j))) :
    let e n := softAngularImage (B n) (a n) (u n) - softAngularImage D 0 (v n)
    (∀ᶠ n in atTop, ∀ j, MemLp (fun k => cartesian c (Q.indicator (e n)) k j) 2 volume) ∧
      Tendsto (fun n => normSector (cartesian c (Q.indicator (e n)))) atTop (𝓝 0) := by
  intro e
  let T := (Fintype.card (Spins 2):ℝ) * (C*M)
  let L := T * phaseTwo.real univ
  have hL : 0 ≤ L := mul_nonneg (by unfold T; positivity) measureReal_nonneg
  have hmeas : ∀ᶠ n in atTop, ∀ j, Measurable (fun k => e n k j) := by
    filter_upwards [hB] with n hn j
    exact (softAngularSum_measurable hn.1 (hu n).1 _ j).stronglyMeasurable.integral_prod_right'.measurable.sub
      (softAngularSum_measurable hD.1 (hv n).1 _ j).stronglyMeasurable.integral_prod_right'.measurable
  have hbound : ∀ᶠ n in atTop, ∀ k ∈ Q, ∀ j, ‖e n k j‖ ≤ L + L := by
    filter_upwards [hB] with n hn k hk j
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_integral_le_of_norm_le_const (ae_of_all _ (hn.sum_le hC (hu n) hk j))
    · exact norm_integral_le_of_norm_le_const (ae_of_all _ (hD.sum_le hC (hv n) hk j))
  obtain ⟨hmem,hlim⟩ := softBand_norm c hQ hδ hleg hmeas (add_nonneg hL hL) hbound
  refine ⟨hmem,hlim ?_⟩
  filter_upwards [h,ae_restrict_mem hQ.measurableSet] with k hlim hk j
  let f (n : ℕ) := softAngularSum (B n) (a n) (u n) k j
  let g (n : ℕ) := softAngularSum D 0 (v n) k j
  have hdata : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) phaseTwo ∧
      AEStronglyMeasurable (g n) phaseTwo ∧ ∀ θ, ‖f n θ‖ ≤ T ∧ ‖g n θ‖ ≤ T := by
    filter_upwards [hB] with n hn
    have hprod : Measurable (fun θ : Angle => (k,θ)) := measurable_const.prodMk measurable_id
    exact ⟨((softAngularSum_measurable hn.1 (hu n).1 (a n) j).comp hprod).aestronglyMeasurable,
      ((softAngularSum_measurable hD.1 (hv n).1 0 j).comp hprod).aestronglyMeasurable,
      fun θ => ⟨hn.sum_le hC (hu n) hk j θ,hD.sum_le hC (hv n) hk j θ⟩⟩
  have hdiff : Tendsto (fun n => ∫ θ, f n θ - g n θ ∂phaseTwo) atTop
      (𝓝 (∫ _θ, (0:ℂ) ∂phaseTwo)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => T + T)
      (hdata.mono fun _ hn => hn.1.sub hn.2.1) ?_ (integrable_const _) ?_
    · filter_upwards [hdata] with n hn
      exact ae_of_all _ fun θ => (norm_sub_le _ _).trans
        (add_le_add (hn.2.2 θ).1 (hn.2.2 θ).2)
    exact hlim.mono fun θ hθ => softAngularSum_tendsto hP ha hu hv hmove (hcone k hk) θ hθ j
  rw [integral_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [hdata] with n hn
  exact integral_sub ((integrable_const T).mono' hn.1 (ae_of_all _ fun θ => (hn.2.2 θ).1))
    ((integrable_const T).mono' hn.2.1 (ae_of_all _ fun θ => (hn.2.2 θ).2))

end QG.Scalar.Scattering
