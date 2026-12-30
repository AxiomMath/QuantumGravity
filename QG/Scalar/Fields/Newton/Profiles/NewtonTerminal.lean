import QG.Scalar.Fields.Newton.Profiles.NewtonOrdinaryProbe
import QG.Scalar.Fields.Newton.Profiles.NewtonProbeSquare
import QG.Scalar.Fields.Newton.Cubic.NewtonRmsPair
import QG.Scalar.Fields.Newton.Profiles.NewtonWaitPower
import QG.Scalar.Fields.Newton.Profiles.NewtonWaitSharp

/-! The two Newton sensors on a single physical wait. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The ordinary column of Volume II, following the regular history, on one fixed kick and
date. Only the scalar seen by the specified sensor and a sublinear first comoving graph are
used. -/
def NewtonOneWaitComparison (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (z h : Label) (t : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
    ∃ (f : Amp) (v y : x.H.E) (q : ℂ),
      Amplitude f ∧ ‖q‖ = 1 ∧
      Graph ((S.fock c.hbar).energy.power 1) v y ∧ ‖y‖ ≤ L * η ∧
      |2 * (pairAmp f (amplitude c.hbar h)).im -
        ell c (amplitude c.hbar h) (e.flow (energyData c z) t)| ≤ η ∧
      ‖x.wait (L * t) (launch w z L) -
        q • x.J (S.scaling L (S.displacement (L • f) v))‖ ≤ (L^2)⁻¹

/-- The full installed wait on an opening has enough regularity for two
applications of the commuting field. Both bounds are uniform in the date. -/
theorem newton_wait_probe_twice {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (h : Label) (hc : commutingShift h = 0) (D : Set Label) (hD : IsCompact D) :
    ∀ᶠ L : ℝ in atTop, ∀ z ∈ D, ∀ t : ℝ,
      let u := x.wait t (launch w z L)
      let X := (w.Φ (responseProbe L (amplitude c.hbar h))).operator
      ∃ g k, Graph X u g ∧ Graph X g k ∧
        ‖g‖ ≤ L^(11/6 : ℝ) ∧ ‖k‖ ≤ L^(11/6 : ℝ) := by
  obtain ⟨C, hC, hTwice⟩ := newton_probe_square w A S B hx h hc
  have hδ : 0 < (1/12 : ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hδ).eventually_ge_atTop C,
    newtonWait_compact_powerGraph hF ho w A S B hx D hD 1 _ hδ] with L hL hCL hG z hz t
  obtain ⟨y, hy, hN⟩ := hG z hz t
  rw [Nat.cast_one] at hy hN
  obtain ⟨g, k, hg, hk, hgN, hkN⟩ := hTwice hL hy
  have hBound : C * ‖y‖ ≤ L^(11/6 : ℝ) := by
    refine (mul_le_mul hCL hN (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
    norm_num
  exact ⟨g, k, hg, hk, hgN.trans hBound, hkN.trans hBound⟩

set_option maxHeartbeats 800000 in
/-- The leading quadratic propagation suffices. The order-two price on
the actual waited vector leaves a factor of L^(-1/8) after comparison. -/
theorem newton_terminal_rms_of_leading {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {z h : Label} (hc : commutingShift h = 0) (D : Set ℝ) (M₀ : ℝ)
    (hPhase : ∀ t ∈ D, |ell c (amplitude c.hbar h) (e.flow (energyData c z) t)| ≤ M₀)
    (hFit : ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t ∈ D,
      ∃ (f : Amp) (v y : x.H.E) (q : ℂ),
        Amplitude f ∧ ‖q‖ = 1 ∧
        Graph ((S.fock c.hbar).energy.power 1) v y ∧ ‖y‖ ≤ L * η ∧
        |2 * (pairAmp f (amplitude c.hbar h)).im -
          ell c (amplitude c.hbar h) (e.flow (energyData c z) t)| ≤ η ∧
        ‖x.wait (L * t) (launch w z L) -
          q • x.J (S.scaling L (S.displacement (L • f) v))‖ ≤ L^(-7/8 : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t ∈ D,
      rms (w.Φ (responseProbe L (amplitude c.hbar h)))
        (x.wait (L * t) (launch w z L))
        (ell c (amplitude c.hbar h) (e.flow (energyData c z) t)) ε := by
  let M := |M₀| + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨C, hC, hOrd⟩ := newton_ordinary_probe_graph w A S B hx h hc
  intro ε hε
  let η := min 1 (ε / (8*(C+1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hSmall := (le_div_iff₀ (by positivity : 0 < 8*(C+1))).mp
    (show η ≤ ε / (8*(C+1)) from min_le_right _ _)
  have hηε : η ≤ ε/8 := by nlinarith [mul_nonneg hC hη.le]
  have hCη : C * η ≤ ε/8 := by linarith
  have hFirst : Tendsto (fun L : ℝ => M * L^(-7/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (7/8 : ℝ))).const_mul M
  have hSecond : Tendsto (fun L : ℝ => (1+M) * L^(-(1/8) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/8 : ℝ))).const_mul (1+M)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hFit η hη,
    newton_wait_probe_twice_sharp hF ho w A S B hx h hc {z} isCompact_singleton,
    hFirst.eventually_lt_const (show 0 < ε/8 by positivity),
    hSecond.eventually_lt_const (show 0 < (ε/2)^2/2 by positivity)]
    with L hL hFitL hTwice hSmall₁ hSmall₂ t ht
  let b := ell c (amplitude c.hbar h) (e.flow (energyData c z) t)
  let u := x.wait (L*t) (launch w z L)
  obtain ⟨f, v, y, q, hf, hq, hy, hyN, hScalar, hErr⟩ := hFitL t ht
  let m := 2 * (pairAmp f (amplitude c.hbar h)).im
  let r := q • x.J (S.scaling L (S.displacement (L • f) v))
  change |m-b| ≤ η at hScalar
  have hm : |m| ≤ M := by
    have h := abs_sub_abs_le_abs_sub m b
    exact (sub_le_iff_le_add'.mp (h.trans (hScalar.trans (min_le_left _ _)))).trans
      (add_le_add ((hPhase t ht).trans (le_abs_self _)) le_rfl)
  obtain ⟨d, hd, hdN⟩ := hOrd hL hy hf hq
  have hdSmall : ‖d - m • r‖ ≤ ε / 8 := by
    refine hdN.trans ((mul_le_mul_of_nonneg_left hyN (div_nonneg hC hL.le)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
    exact hCη
  obtain ⟨g, k, hg, hk, hgN, hkN⟩ := hTwice z rfl (L*t)
  have hPay : (‖k‖ + |m| * ‖g‖) * ‖u - r‖ ≤ (ε/2)^2/2 := calc
    _ ≤ (L^(3/4 : ℝ) + M * L^(3/4 : ℝ)) * L^(-7/8 : ℝ) :=
      mul_le_mul (add_le_add hkN (mul_le_mul hm hgN (norm_nonneg _) hM)) hErr
        (norm_nonneg _) (by positivity)
    _ = (1+M) * L^(-(1/8) : ℝ) := by
      rw [← one_add_mul, mul_assoc, ← Real.rpow_add hL]
      norm_num
    _ ≤ _ := hSmall₂.le
  have hApprox : rms (w.Φ (responseProbe L (amplitude c.hbar h))) u m (ε/2) := by
    refine newton_rms_of_pairing hg hk hd (half_pos hε) ?_ hPay
    have hmErr := mul_le_mul hm hErr (norm_nonneg _) hM
    exact (add_le_add hdSmall hmErr).trans_lt (by
      change ε / 8 + M * L^(-7/8 : ℝ) < ε / 2 / 2
      linarith)
  obtain ⟨a, ha, haN⟩ := hApprox
  have hu : ‖u‖ = 1 := by
    simp only [u, launch, LinearIsometryEquiv.norm_map, vacuum_norm x]
  refine ⟨a, ha, ?_⟩
  calc
    ‖a - b • u‖ = ‖a - m • u + (m-b) • u‖ := by rw [sub_smul]; congr 1; abel
    _ ≤ ‖a - m • u‖ + ‖(m-b) • u‖ := norm_add_le _ _
    _ < ε := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      linarith only [hScalar, haN, hηε, hε]

/-- The second-order comparison also gives the terminal estimate. -/
theorem newton_terminal_rms {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {z h : Label} {t : ℝ} (hc : commutingShift h = 0)
    (hFit : NewtonOneWaitComparison w e S z h t) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      rms (w.Φ (responseProbe L (amplitude c.hbar h)))
        (x.wait (L * t) (launch w z L))
        (ell c (amplitude c.hbar h) (e.flow (energyData c z) t)) ε := by
  intro ε hε
  let M := |ell c (amplitude c.hbar h) (e.flow (energyData c z) t)|
  refine (newton_terminal_rms_of_leading hF ho w e A S B hx (z := z) hc {t} M
    (by rintro _ rfl; exact le_rfl) ?_ ε hε).mono fun _ hw => hw t rfl
  intro η hη
  filter_upwards [hFit η hη, eventually_ge_atTop (1 : ℝ)] with L hL hOne
  rintro _ rfl
  obtain ⟨f,v,y,q,hf,hq,hy,hyN,hScalar,hErr⟩ := hL
  refine ⟨f,v,y,q,hf,hq,hy,hyN,hScalar,hErr.trans ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hOne)]
  exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)

end QG.Scalar.Fields
