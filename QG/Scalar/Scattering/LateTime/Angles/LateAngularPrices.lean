import QG.Scalar.Scattering.LateTime.Angles.LateAngularDiscard
import QG.Scalar.Scattering.LateTime.Angles.LateAngularProfile
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSum

/-! Angular comparison in the Cartesian L² space. The size price
is fixed before the small relative phase parameter α. The disposable
part can spend inverse powers of α. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 140000
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private FieldChart.lintegral_norm_sq_toLp from QG.Scalar.Scattering.Shifts.FieldChart

variable {c : Constants} {m l n : ℕ} {t E D L d r D' L' : ℝ}
    {F G : Shell n × Shell (2+l) → ℂ}

def LateAngularApprox (c : Constants) (t E d D L : ℝ)
    (F : Shell n × Shell (2+l) → ℂ) : Prop :=
  ∃ u : LowerClockCartesianL2 l n, ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] F ∧
    ∃ v, ‖u-v‖ ≤ d ∧ LateGroupSum c l n t E D L v

theorem LateAngularApprox.mono (h : LateAngularApprox c t E d D L F)
    (hd : d ≤ r) (hD : D ≤ D') (hL : L ≤ L') :
    LateAngularApprox c t E r D' L' F := by
  obtain ⟨u,hu,v,hv,hg⟩ := h
  exact ⟨u,hu,v,hv.trans hd,(LateGroupSum.linear c l n).mono hg le_rfl hD hL⟩

theorem LateAngularApprox.shift (h : LateAngularApprox c t E d D L F)
    (hr : 0 ≤ r) (hf : Measurable F) (hg : Measurable G)
    (he : (∫⁻ z, ENNReal.ofReal (‖G z-F z‖^2) ∂(volume : Measure (Shell n)).prod volume) ≤
      ENNReal.ofReal (r^2)) :
    LateAngularApprox c t E (r+d) D L G := by
  obtain ⟨u,hu,v,hv,hg'⟩ := h
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell (2+l)))
  have hm := (memLp_two_iff_ofReal_sq (μ:=μ) (hg.sub hf)).mpr (he.trans_lt ENNReal.ofReal_lt_top)
  let y : LowerClockCartesianL2 l n := hm.toLp (G-F)
  have hy : ‖y‖ ≤ r := by
    change (∫⁻ z, ENNReal.ofReal (‖(G-F) z‖^2) ∂μ) ≤ ENNReal.ofReal (r^2) at he
    rw [FieldChart.lintegral_norm_sq_toLp hm] at he
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp he)
  refine ⟨y+u,?_,v,?_,hg'⟩
  · filter_upwards [Lp.coeFn_add y u,hm.coeFn_toLp,hu] with z hsum hy' hu'
    rw [hsum,Pi.add_apply,show y z = G z - F z from hy',hu',sub_add_cancel]
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hy hv)

theorem LateAngularApprox.single {σ : SignedPhasePartition (2+l+n)}
    {g : Shell n × Shell (2+l) → ℂ} (hσ : FieldMany σ) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hg : LateGroupProfile c E D L g) :
    LateAngularApprox c t E 0 D L (lateGroupTerm c σ t g) := by
  obtain ⟨v,hv⟩ := hg.realize hL σ t
  exact ⟨v,hv,v,by rw [sub_self,norm_zero],LateGroupSum.single hD hL ⟨σ,hσ,g,hg,hv⟩⟩

def LateAngularPrices (c : Constants) (n : ℕ) (S : Set (KernelRS (2+m) (2+l))) : Prop :=
  ∃ e > (0:ℝ), ∃ a b : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ α ∈ Ioc (0:ℝ) ε, ∀ η ∈ Ioc (0:ℝ) (α^b),
    ∀ {t E D L : ℝ} {π : SignedPhasePartition (2+m+n)} {f : Shell n × Shell (2+m) → ℂ},
      E < e → 0 ≤ D → 0 ≤ L → FieldMany π → LateGroupProfile c E D L f →
      (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      (LateAngularTransport (m:=m) (n:=n) c π l ∨ LateAngularSplit π ε f) →
      LateAngularFast c t ε η D L → ∀ K ∈ S, ∀ i j,
        LateAngularApprox c t E (2*D*ε) ((ε^a)⁻¹*D) ((ε^a)⁻¹*(D+L+|t| *α*D))
          (lateAngularRow c K i j (lateGroupTerm c π t f))

theorem LateAngularPrices.union {S T : Set (KernelRS (2+m) (2+l))}
    (h : LateAngularPrices c n S) (h' : LateAngularPrices c n T) :
    LateAngularPrices c n (S ∪ T) := by
  obtain ⟨e,he,a,b,h₁⟩ := h
  obtain ⟨e',he',a',b',h₂⟩ := h'
  refine ⟨min e e',lt_min he he',a+a',b+b',?_⟩
  filter_upwards [h₁,h₂,Ioc_mem_nhdsGT one_pos] with ε h₁' h₂' hε α hα η hη
    t E D L π f hE hD hL hπ hf hr hc ht K hk i j
  have hη' {z : ℕ} (hz : z ≤ b+b') : η ∈ Ioc (0:ℝ) (α^z) :=
    ⟨hη.1,hη.2.trans (pow_le_pow_of_le_one hα.1.le (hα.2.trans hε.2) hz)⟩
  have he' {z : ℕ} (hz : z ≤ a+a') :
      (ε^z)⁻¹ ≤ (ε^(a+a'))⁻¹ :=
    inv_anti₀ (pow_pos hε.1 _) (pow_le_pow_of_le_one hε.1.le hε.2 hz)
  rcases hk with hk | hk
  · have h₀ := he' (show a ≤ a+a' by omega)
    exact (h₁' α hα η (hη' (by omega)) (lt_min_iff.mp hE).1 hD hL hπ hf hr hc ht K hk i j).mono
      le_rfl (mul_le_mul_of_nonneg_right h₀ hD) (mul_le_mul_of_nonneg_right h₀ (by positivity [hα.1]))
  have h₀ := he' (show a' ≤ a+a' by omega)
  exact (h₂' α hα η (hη' (by omega)) (lt_min_iff.mp hE).2 hD hL hπ hf hr hc ht K hk i j).mono
    le_rfl (mul_le_mul_of_nonneg_right h₀ hD) (mul_le_mul_of_nonneg_right h₀ (by positivity [hα.1]))

end QG.Scalar.Scattering
