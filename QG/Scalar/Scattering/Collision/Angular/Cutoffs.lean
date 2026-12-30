import QG.Scalar.Scattering.SoftLimits.Packets.Profiles
import QG.Scalar.Scattering.SoftLimits.Packets.Windows

/-! Smooth separated data for arbitrary positive degree budgets. The reference
pair parameters and the angular trial function are fixed before the lift. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- Permit an independent restriction at each degree, without losing antitonicity. -/
def radii (r : ℝ) (budget : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (r/2) (budget 0 / 2)
  | n+1 => min (radii r budget n / 2) (budget (n+1) / 2)

theorem radii_spec (r : ℝ) (budget : ℕ → ℝ) (hr : 0 < r) (hb : ∀ n, 0 < budget n) :
    Antitone (radii r budget) ∧ ∀ n, 0 < radii r budget n ∧
      radii r budget n < r ∧ radii r budget n < budget n := by
  have h (n : ℕ) : 0 < radii r budget n ∧ radii r budget n < r ∧
      radii r budget n < budget n := by
    induction n with
    | zero =>
      rw [radii]
      exact ⟨lt_min (half_pos hr) (half_pos (hb _)),
        (min_le_left _ _).trans_lt (half_lt_self hr),
        (min_le_right _ _).trans_lt (half_lt_self (hb _))⟩
    | succ n ih =>
      rw [radii]
      exact ⟨lt_min (half_pos ih.1) (half_pos (hb _)),
        (min_le_left _ _).trans_lt ((half_lt_self ih.1).trans ih.2.1),
        (min_le_right _ _).trans_lt (half_lt_self (hb _))⟩
  refine ⟨antitone_nat_of_succ_le (fun n => ?_), h⟩
  rw [radii]
  exact (min_le_left _ _).trans (half_lt_self (h n).1).le

/-- Angular trial envelope from the deflection fixed-point argument. -/
def trialCharge (g z : ℝ) := z * g / (z + g)

theorem trialCharge_spec (g : ℝ) (hg : 0 < g) :
    (∀ z > 0, 0 < trialCharge g z) ∧ ContinuousOn (trialCharge g) (Set.Ioi 0) ∧
    Tendsto (fun z => trialCharge g z / z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (trialCharge g) atTop (𝓝 g) := by
  refine ⟨fun z hz => div_pos (mul_pos hz hg) (add_pos hz hg), ?_, ?_, ?_⟩
  · exact (continuousOn_id.mul continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun _ hz => (add_pos hz hg).ne'
  · have hc : ContinuousAt (fun z => g / (z + g)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simpa using hg.ne')
    have h := hc.continuousWithinAt (s := Set.Ioi (0 : ℝ))
    rw [ContinuousWithinAt] at h
    simp only [zero_add, div_self hg.ne'] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold trialCharge
    field_simp [(show 0 < z from hz).ne']
  · have h := tendsto_const_nhds (x := g ^ 2) |>.div_atTop
      (tendsto_atTop_add_const_right (α := ℝ) atTop g tendsto_id)
    have h' := (tendsto_const_nhds (x := g)).sub h
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    unfold trialCharge
    simp only [id_eq]
    field_simp [(add_pos hz hg).ne']
    ring

/-- Construct both windows and the ordered perturbation profile. The radius
budget can include every degree's norm and derivative constraints. The bound
`L` allows an additional frame or calibration ceiling in vertex units. -/
theorem chooseCaps (c : Constants) (T L : ℝ) (hT : T ∈ Set.Ioo (0 : ℝ) 1) (hL : 0 < L)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g strength : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hstrength : 0 < strength)
    (u β : ℝ → ℝ) (hu : ∀ t > 0, 0 < u t) (hc : ContinuousOn u (Set.Ioi 0))
    (hzero : Tendsto (fun z => u z / z) (𝓝[>] 0) (𝓝 1)) (hinf : Tendsto u atTop (𝓝 g))
    (hβ : ∀ n : ℕ, ContDiffOn ℝ n β (Set.Ioi 0))
    (hsupp : ∀ t ≥ T, β t = 0)
    (horder : ∃ b B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |β t| ≤ B * t ^ 3 * (1+|Real.log t|)^b) :
    ∃ A : CollisionData, WindowSeparation A c ∧ A.χ = step ∧ A.μ = μ ∧
      A.contact = contact ∧ A.fixedPoint = g ∧ A.strength = strength ∧ A.u = u ∧
      A.bump = ⇑bump ∧ A.adjust = β ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      ∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs → c.G * m ^ 2 / c.hbar < T := by
  obtain ⟨M, hM, hsmall, hξ⟩ := exists_smallMass c T hT.1
  obtain ⟨edge, he, heq⟩ := exists_edge step step_one
  let r := min (c.vertex * M) L
  have hr := lt_min (mul_pos (vertex_pos c) hM) hL
  obtain ⟨hanti, hrad⟩ := radii_spec r budget hr hb
  have ht := div_pos hM (planck_pos c)
  have hhalf := (hsmall M ⟨hM, le_rfl⟩).1
  let A : CollisionData := {
    χ := step
    smooth := step_smooth
    step := ⟨step_mono, step_zero, step_one⟩
    μ := μ
    contact := contact
    edge := edge
    small := ⟨hμ, he, heq⟩
    fixedPoint := g
    strength := strength
    u := u
    positive := ⟨hg, hstrength, hu, hc, hzero, hinf⟩
    bump := bump
    adjust := β
    adjustment := ⟨fun n => ⟨bump.contDiff, hβ n⟩, bump_support, bump.nonneg', bump_ne_zero,
      ⟨T, hT, hsupp⟩, horder⟩
    R := radii r budget
    Rs := r/2
    decreasing := ⟨hanti, fun n => (hrad n).1, half_pos hr⟩
    ratio := ratio
    ceiling := ceiling (M / c.mass)
    windows := ⟨fun n => ⟨ratio_smooth n, ceiling_smooth _ n⟩, ceiling_near _ ht,
      fun t h => ceiling_zero _ ht t (hhalf.le.trans h),
      fun t h => ⟨ratio_support t h.1, ratio_one t h.1⟩⟩ }
  have hmax : max (A.R 5) A.Rs < r := max_lt (hrad 5).2.1 (half_lt_self hr)
  have hR := hmax.le.trans (min_le_left _ _)
  have hceil : ∀ m ≥ M, A.ceiling (m / c.mass) = 0 :=
    fun m h => ceiling_zero _ ht _ (div_le_div_of_nonneg_right h (planck_pos c).le)
  refine ⟨A, windows A c M T hM hceil hR hsmall hT hξ hsupp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, fun n => (hrad n).2.2, hmax.trans_le (min_le_right _ _), ?_⟩
  intro m hm h
  have hle := le_of_mul_le_mul_left (h.trans hR) (vertex_pos c)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hle 2) c.gravity.le) c.quantum.le) hξ

end QG.Scalar.Scattering
