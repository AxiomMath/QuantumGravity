import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleIdeal

/-! The two second-order prices of `sp:II:small-columns` on the full incident range 1 ≤ R ≤
L^(2/3). -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {s : ResponseScale}

private theorem response_second_prices {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n) :
    let q := fun n => (s.R n)^(9/2 : ℝ) / s.L n * p n
    s.clock * (s.kick * (s.kick * (s.probe * p))) ≤ᶠ[atTop] q ∧
      s.R * (s.R * (s.probe * p)) ≤ᶠ[atTop] q := by
  intro q
  have eq (n : ℕ) (hr : 1 ≤ s.R n) :
      q n = (s.R n)^4 * (s.probe n * p n) := by
    have h := zero_lt_one.trans_le hr
    dsimp only [q,ResponseScale.probe]
    rw [show (9/2 : ℝ) = ((4 : ℕ) : ℝ) + 1/2 by norm_num,
      Real.rpow_add h, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  constructor
  · filter_upwards [s.range] with n hr
    have hl := (zero_lt_one.trans_le hr.1).trans_le hr.2
    rw [eq n hr.1]
    simp only [Pi.mul_apply,ResponseScale.kick,ResponseScale.clock]
    apply le_of_eq
    calc
      _ = (s.R n)^3 * (Real.sqrt (s.R n))^2 * (s.probe n * p n) := by field_simp
      _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans hr.1)]; ring
  · filter_upwards [s.band,s.probe_bounds,hp] with n hr hq hpn
    rw [eq n hr.1]
    simp only [Pi.mul_apply, ← mul_assoc (s.R n) (s.R n), ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.1 (by decide))
      (mul_nonneg hq.1 hpn)

variable {c : Constants} {x : Realized c} {A : Shear c}
    {S : Sectors x.H} {B : WhiteBasis} (w : Field x) (W : ℝ → Unitary x.H x.H)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)

include hx hF in
/-- Estimate the true second coefficient on every normalized graph
by comparing the two experiments before returning to the scalar. -/
theorem response_scale_second {e : Canonical.Background x} (a : TestsAtMarks)
    {b : ℕ → ℝ} {Y : ℕ → History → ℝ → Amp}
    (hJets : ResponsePhaseJets e a (responseCentrePhase a Y c) b)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (hPrefix : ∀ p ∈ a, ∀ i ≤ p.1.length,
      ScalePrefixAt w W s (fun n => b n * t n) (fun n d => Y n d (b n * t n)) (p.1.take i))
    (hy : ∀ p ∈ a, ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ),
      let y := Y n p.1 (b n * t n + h)
      X 0 y ∧ Amplitude (toAmp c y))
    (hMove : ∀ p ∈ a, ScaleMoving x.F.energy s (fun n h =>
      responseCutPrefix w W (s.L n) (b n * t n + h) p.1 (Y n p.1 (b n * t n + h))))
    {P : ℕ → ℝ} {v : ℕ → x.H.E} (hv : ScaleColumn x.F.energy s P v) :
    ∃ d y : ℕ → x.H.E,
      (∀ᶠ n in atTop, ResponseExpansion
        (fun h => quantumResponse w a (s.L n) (b n * t n + h) (v n)) (d n) (y n)) ∧
      ScaleColumn x.F.energy s (fun n => (s.R n)^(9/2 : ℝ) / s.L n * P n)
        (fun n => y n - iteratedDeriv 2
          (fun r => cis (responseCentrePhase a Y c n r)) (b n * t n) • v n) := by
  have hJet := response_scale_marks w W hx hF a hPrefix
  obtain ⟨d,_,y,z,_,_,h₂,h⟩ := hJet.expand (ScalePair.same hv)
  obtain ⟨_,r,hr,hf⟩ := response_scale_ideal w W hx hF a hJets t ht hy hMove hv
  obtain ⟨hClock,hIdeal⟩ := response_second_prices (s := s) hv.1
  refine ⟨d,y,h.mono fun _ hn => hn.1,((h₂.gap.mono hClock).add (hr.mono hIdeal)).congr ?_⟩
  filter_upwards [h,hf,(hJets t ht).1] with n hn hi hC
  have he := hi.unique (hn.2.sub ((response_cis_expansion hC).smul (v n)))
  rw [he.2]
  abel

end QG.Scalar.Fields
