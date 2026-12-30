import QG.Scalar.Scattering.LateTime.Angles.LateAngularChart
import QG.Scalar.Scattering.LateTime.Angles.LateAngularModulus

/-! Uniform secants in a moving laboratory chart with an integrable
shape price. At incident momenta outside the leg floor the term
vanishes on a neighbourhood. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants} {m l n : ℕ} {δ ε E D L α : ℝ}
    {f : Shell n × Shell (2+m) → ℂ}

theorem late_angular_margin (hf : LateGroupProfile c E D L f)
    (hreg : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ c.hbar)
    {z : Shell n} {p : Shell (2+m)} (hp : f (z,c.hbar⁻¹ • p) ≠ 0) :
    LateLabRegion (ε^3) E p := by
  have h := late_group_margin (hreg _ hp) hε hh (hf.support _ hp).2
  simpa only [smul_inv_smul₀ c.quantum.ne'] using h

set_option maxHeartbeats 800000 in
theorem late_angular_term (c : Constants) (m l n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1:ℝ),
    ∀ {δ ε E e D L α B G J t : ℝ} {K : KernelRS (2+m) (2+l)}
      {π : SignedPhasePartition (2+m+n)} {σ : SignedPhasePartition (2+l+n)}
      {p : Shell (2+l) → Shell (2+m)} {f : Shell n × Shell (2+m) → ℂ}
      {z : Shell n × Shell (2+l)},
      δ ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 → ε ≤ c.hbar → δ ≤ ε^3 → e ≤ 1 →
      0 ≤ D → 0 ≤ L → 0 ≤ α → 0 ≤ G → C/δ^b ≤ B → J ≤ B →
      LateGroupProfile c E D L f → (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      LateLabRegion δ e (c.hbar • z.2) → LateLabTrack K δ J G p (c.hbar • z.2) →
      LateAngularMatch c K π σ ε α p (c.hbar • z.2) →
      (∀ᶠ y in 𝓝 z, total (p (c.hbar • y.2)) = total (c.hbar • y.2)) →
      ∀ (i : Spins (2+m)) (j : Spins (2+l)),
        let F := lateAngularSample c K i j t π σ f p
        ‖F z‖ ≤ 2*B^4*D*(G+1) ∧
          ∀ᶠ y in 𝓝 z, ‖F z-F y‖ ≤
            2*(2*B^4)^2*(D+L+|t| *α*D)*(G+1)*‖z-y‖ := by
  let Q : Shell n × Shell (2+l) →L[ℝ] Shell (2+l) := c.hbar • snd ℝ _ _
  let U : Shell (2+m) × Shell (2+l) →L[ℝ] Shell (2+m) := c.hbar⁻¹ • fst ℝ _ _
  let Z := fst ℝ (Shell n) (Shell (2+l))
  obtain ⟨b,C,hC,hw⟩ := late_angular_weight_jet c m l
  let H := 1 + C + ‖Q‖ + ‖U‖ + ‖Z‖
  have hH : 1 ≤ H := by unfold H; linarith [norm_nonneg Q,norm_nonneg U,norm_nonneg Z]
  refine ⟨b,H,hH,?_⟩
  intro δ ε E e D L α B G J t K π σ p f z hδ hε hh hd he hD hL hα hG hB hJ
    hf hreg hq htrack hmatch htot i j F
  have hHB : H ≤ B := (le_div_self (zero_le_one.trans hH)
    (pow_pos hδ.1 b) (pow_le_one₀ hδ.1.le hδ.2)).trans hB
  have hB₁ := hH.trans hHB
  have hB₀ := zero_le_one.trans hB₁
  let T := 2*B^4
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hB₁)
  have h₃ : B*(B*B) ≤ T := by
    rw [← pow_two,← pow_succ']
    exact (pow_le_pow_right₀ hB₁ (by decide : 3 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  have hU : ‖U‖ ≤ B := by unfold H at hHB; linarith [norm_nonneg Q,norm_nonneg Z]
  have hQ : LateMotion Q z B := (LateMotion.linear Q z).mono (by
    unfold H at hHB; linarith [norm_nonneg U,norm_nonneg Z])
  have hZ : LateMotion Z z T := (LateMotion.linear Z z).mono (by
    refine le_trans (b:=B) ?_ ((le_mul_of_one_le_right hB₀
      (one_le_mul_of_one_le_of_one_le hB₁ hB₁)).trans h₃)
    unfold H at hHB
    linarith [norm_nonneg U,norm_nonneg Q])
  have hp : LateMotion (fun y => (p (Q y),Q y)) z (B*B) := hQ.comp (htrack.2.1.mono hJ)
  have hin : LateMotion (lateAngularInput c p) z T :=
    hZ.prod ((hp.comp ((LateMotion.linear U _).mono hU)).mono h₃)
  by_cases hl : ∀ a, δ ≤ ‖p (Q z) a‖
  · have hw' := hw δ hδ (p (Q z)) (Q z) htrack.1 (hq.future hδ.1) (hq.energy.trans he)
      hq.mass hl hq.leg
    have hc : C/δ^b ≤ B := (div_le_div_of_nonneg_right
      (show C ≤ H by unfold H; linarith [norm_nonneg Q,norm_nonneg U,norm_nonneg Z])
        (pow_nonneg hδ.1.le b)).trans hB
    have hwB := LateLabJet.comp hp (hw'.mono hc) (one_le_mul_of_one_le_of_one_le hB₁ hB₁)
    have hk := LateLabJet.comp hQ (htrack.2.2 hl i j) hB₁
    have ha : LateLabJet (lateAngularDensity (n:=n) c K i j p) z (T*G) :=
      (hwB.mul hk).mono (le_of_eq (by unfold T; ring))
    refine late_angular_modulus hD hL hT hG hα hf.size hf.lip hin ha ?_
    intro hA hnon
    have hs : ‖z.1‖ ≤ 1 :=
      (_root_.norm_fst_le (lateAngularInput c p z)).trans (hf.support _ hnon).1
    filter_upwards [hmatch z rfl hs (hreg _ hnon) i j (right_ne_zero_of_mul hA),htot]
      with y hφ ht
    exact hφ ht
  push Not at hl
  obtain ⟨a,ha⟩ := hl
  have hnear : ∀ᶠ y in 𝓝 z, F y = 0 := by
    have hc := ((continuous_apply a).continuousAt.comp hp.1.continuousAt.fst).norm
    filter_upwards [hc.eventually_lt continuousAt_const ha] with y hy
    have hu : f (lateAngularInput c p y) = 0 := by
      by_contra hn
      exact (not_le.mpr hy) (hd.trans ((late_angular_margin hf hreg hε hh hn).leg a))
    simp only [F,lateAngularSample,lateGroupWeight,hu,mul_zero]
  rw [hnear.self_of_nhds,norm_zero]
  refine ⟨by positivity,?_⟩
  filter_upwards [hnear] with y hy
  rw [hy,sub_zero,norm_zero]
  positivity

end QG.Scalar.Scattering
