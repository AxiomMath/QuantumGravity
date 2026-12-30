import QG.Scalar.Scattering.Products.OrderedStationary
import QG.Scalar.Scattering.SoftLimits.Packets.SoftIncidentDecay
import QG.Scalar.Scattering.SoftLimits.Packets.SoftOutgoingDecay
import QG.Scalar.Scattering.SoftLimits.Packets.FastStationary
import QG.Scalar.Scattering.RegisteredScattering

/-! Recover the stationary experiment from arbitrarily late observations.
Take the uniform threshold on the two test balls before passing to the
wave limit at each fixed scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open private opposingDates opposingDates_length unmarkedEnergy_limit
  from QG.Scalar.Scattering.Products.OrderedStationary

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {M : Ends z}
    {U V : Set (Shell 2)} {F : Set (Sector 2)} {r R : ℝ}

private theorem fastDates_on_tail {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t)
    {P : ℕ → Dates → Prop} (h : ∀ b, fastDates a b → ∀ᶠ n in atTop, P n (b n)) :
    ∀ᶠ n in atTop, ∀ s, (t n).length ≤ s.length → P n s := by
  have hbad (n : ℕ) : ∃ b : Dates, (t n).length ≤ b.length ∧
      (P n b → ∀ s, (t n).length ≤ s.length → P n s) := by
    by_cases he : ∀ s, (t n).length ≤ s.length → P n s
    · exact ⟨t n,le_rfl,fun _ => he⟩
    push Not at he
    obtain ⟨s,hs,hfail⟩ := he
    exact ⟨s,hs,fun hp => (hfail hp).elim⟩
  choose b hb hP using hbad
  have hfast : fastDates a b := by
    refine ⟨ht.1,tendsto_atTop_mono' atTop ?_ ht.2⟩
    filter_upwards [ht.1.eventually self_mem_nhdsWithin] with n hn
    exact mul_le_mul_of_nonneg_left (hb n) (le_of_lt hn)
  exact (h b hfast).mono fun n hn => hP n hn

/-- At a fixed physical scale the normalized unmarked error tends to
the stationary error, including the change of the predicted field. -/
theorem softStationary_limit (M : Ends z) (hw : CompleteWaves p f)
    (hUV : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r)
    {u : Sector 2} (hu : u ∈ F) {v : Sector 3}
    (hv : supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v)
    (hv₁ : normSector (cartesian c v) ≤ 1)
    {a : ℝ} (ha : 0 < a) (i : EndKind 2) (j : EndKind 3) :
    let X := rescalePacket a u
    let Y := softPacket a v
    Tendsto (fun n : ℕ =>
      let t := some (opposingDates n)
      transition M none none X Y t / (a ^ 3 : ℝ) - softRead v (formed c a t u))
      atTop (𝓝 (transition M i j X Y none / (a ^ 3 : ℝ) - softRead v (formed c a none u))) := by
  intro X Y
  let s (n : ℕ) := max (n:ℝ) 1
  have htop : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left (n:ℝ) 1) tendsto_natCast_atTop_atTop
  have hbot := tendsto_neg_atTop_atBot.comp htop
  have hI : Tendsto (fun n => datedEnergyColumn M none (-s n) X) atTop
      (𝓝 (collision x (1/2) (p.inject 2 X))) := (unmarkedEnergy_limit M hw false X).comp hbot
  have hO : Tendsto (fun n => datedEnergyColumn M none (s n) Y) atTop
      (𝓝 (collision x (-1/2) (p.inject 3 Y))) := (unmarkedEnergy_limit M hw true Y).comp htop
  have hT : Tendsto (fun n : ℕ => transition M none none X Y (some (opposingDates n)) / (a ^ 3 : ℝ))
      atTop (𝓝 (transition M i j X Y none / (a ^ 3 : ℝ))) := by
    simp only [transition, tested_datedEnergyColumn, tested_stationaryEnergyColumns]
    exact (((hO.inner (𝕜 := ℂ) hI).sub_const _).div_const _).div_const _
  have hin : Tendsto (fun n => a^6 * -s n) atTop (cocompact ℝ) :=
    (hbot.const_mul_atBot (pow_pos ha 6)).mono_right atBot_le_cocompact
  have hout : Tendsto (fun n => a^6 * s n / (1+|Real.log a|)) atTop (cocompact ℝ) :=
    ((htop.const_mul_atTop (pow_pos ha 6)).atTop_div_const (by positivity)).mono_right
      atTop_le_cocompact
  have hi : Tendsto (fun n => softRead v (softIncidentShift c a (-s n) u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [softIncidentShift_uniform hUV hF hr R (a := fun _ => a)
      (t := fun n => -s n) hin hε] with n hn
    rw [dist_zero_right]
    exact (hn u hu).2 v hv hv₁
  have ho : Tendsto (fun n => softRead v (softShiftProfile c a (s n) (softHardOutput c V u)))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [softOutgoingShift_uniform hUV hF hr R (a := fun _ => a) (t := s) hout hε]
      with n hn
    rw [dist_zero_right]
    exact (hn u hu).2 v hv hv₁
  have hpred := (hi.const_add (softRead v (formed c a none u))).sub ho
  simp only [add_zero, sub_zero] at hpred
  refine (hT.sub hpred).congr fun n => ?_
  exact congrArg (_ - ·) ((soft_formed_pair hUV hF hu hr hv a).2.2 (opposingDates n)).symm

/-- The finite-date clauses of the two output-norm tests. -/
def SoftDatedColumns (M : Ends z) : Prop :=
  ∀ U V : Set (Shell 2), Hard U V → ∀ F, SmoothPackets c F U →
    ∀ r R : ℝ, 0 < r → r < R → ∀ a t, fastDates a t →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ F,
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        ∀ i j, hardError M i j u y (a n) (some (t n)) < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        (∀ᵐ k ∂volume, ∀ j, j 2 = sc → v k j = 0) → normSector (cartesian c v) ≤ 1 →
        ∀ i j,
          ‖transition M i j (rescalePacket (a n) u) (softPacket (a n) v) (some (t n)) /
            (a n ^ 3 : ℝ) - softRead v (formed c (a n) (some (t n)) u)‖ < ε

variable {A : CollisionData} {τ : ℝ} {W : RadialDelay.Windows} {start : ℝ}

/-- No independent stationary soft expansion is needed on the selected
ends. The existing installed hard bound supplies the stationary pair. -/
theorem RadialRegistration.Calibrated.soft_of_dated (D : SmoothMixedCollision c A τ)
    (h : RadialRegistration.Calibrated p (adjusted A D.adjustment) f W start)
    (hd : SoftDatedColumns M) : SoftColumns M := by
  intro U V hUV F hF r R hr hR a t ht ε hε
  obtain ⟨_,_,_,hres,_⟩ := D.installation p
  have hard := h.core.soft_hard_undated h.generator hres D.solution.chargePrice M hUV hF ht.1 ε hε
  let P (n : ℕ) (s : Dates) := ∀ u ∈ F,
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        (∀ᵐ k ∂volume, ∀ j, j 2 = sc → v k j = 0) → normSector (cartesian c v) ≤ 1 →
          ‖transition M none none (rescalePacket (a n) u) (softPacket (a n) v) (some s) /
            (a n ^ 3 : ℝ) - softRead v (formed c (a n) (some s) u)‖ < ε/2
  have htail := fastDates_on_tail (P := P) ht (fun b hb =>
    (hd U V hUV F hF r R hr hR a b hb _ (half_pos hε)).mono fun n hn u hu v hv hz hv₁ =>
      (hn u hu).2 v hv hz hv₁ none none)
  filter_upwards [ht.1.eventually self_mem_nhdsWithin, hard, htail,
    hd U V hUV F hF r R hr hR a t ht ε hε] with n ha hhard hlong hdate u hu d hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl
  · refine ⟨hhard u hu,?_⟩
    intro v hv hz hv₁ i j
    have hl := (softStationary_limit M h.complete hUV hF hr hu hv hv₁ ha i j).norm
    apply lt_of_le_of_lt (le_of_tendsto hl ?_) (half_lt_self hε)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (t n).length] with s hs
    exact (hlong (opposingDates s) (by rw [opposingDates_length]; exact hs.trans (le_max_left _ _))
      u hu v hv hz hv₁).le
  exact hdate u hu

end QG.Scalar.Scattering
