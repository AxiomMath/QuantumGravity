import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
import QG.Scalar.Integration.Experiments.RegisteredSquareCap
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-! The dimensionless square floors of the fast windows and active dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Canonical Canonical.RadialDelay Canonical.CellRegion
open Fields Scattering QG.Spectral
open private delay_window_count from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private omega_eq_scale_legEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma
open private energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {x : Realized c}

private theorem softGuard_frequency (c : Constants) (k : Space3) :
    frequency c k = legEnergy c k := by
  simpa only [omega, one_mul, frequency] using omega_eq_scale_legEnergy c 1 k

private theorem softGuard_window (W : Windows) {C L δ : ℝ} (hC : 0 < C)
    (hStage : ∀ n : ℕ, 1 ≤ n → 1+(W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ C*Real.sqrt n)
    (hL : 1 ≤ L) (hCL : C^2 ≤ L^8) (hδ : δ ≤ 1) {n : ℕ} {k : Shell n}
    (hUpper : energy c k ≤ L^3)
    (hSquare : ∑ i, (legEnergy c (k i))^2 < δ / (1+(W.stage (L^5) : ℝ))) :
    k ∉ windowSet c W n := by
  intro hw
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hn : (n : ℝ) ≤ L^20 := by
    calc
      _ ≤ C^2*(L^3)^4 := delay_window_count W hC hStage hw hUpper
      _ ≤ L^8*(L^3)^4 := mul_le_mul_of_nonneg_right hCL (by positivity)
      _ = _ := by ring
  have hnStage : (n : ℝ)^(1/4 : ℝ) ≤ L^5 := by
    calc
      _ ≤ (L^(20 : ℕ))^(1/4 : ℝ) := Real.rpow_le_rpow (by positivity) hn (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast L 20, ← Real.rpow_mul hL₀]
        norm_num [Real.rpow_natCast]
  have hLower : 1 / (1+(W.stage (L^5) : ℝ)) ≤ (energy c k)^2 / n := by
    have hj : (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ W.stage (L^5) := by
      exact_mod_cast W.increasing hnStage
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right hj 1)).trans hw.2.2.1.1
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from (by decide : 0 < 5).trans_le hw.1)
  have hEnergy : energy c k = ∑ i, legEnergy c (k i) := by
    simp only [energy, legEnergy, freeTotal_time, Finset.sum_div]
  have hCS : (energy c k)^2 ≤ (n : ℝ) * ∑ i, (legEnergy c (k i))^2 := by
    rw [hEnergy]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => legEnergy c (k i)))
  exact hSquare.not_ge ((div_le_div_of_nonneg_right hδ (by positivity)).trans
    (hLower.trans ((div_le_iff₀ hnPos).2 (by simpa only [mul_comm] using hCS))))

private theorem softGuard_active (W : Windows) (F : Profiles) {a L δ start : ℝ}
    (ha : 0 < a) (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    (hScale : 2*L^3/a ≤ L^5) (hδ : δ ≤ a/16) {p n : ℕ} {k : Shell n}
    (hUpper : energy c k ≤ L^3)
    (hSquare : ∑ i, (legEnergy c (k i))^2 < δ / (1+(W.stage (L^5) : ℝ))) :
    k ∉ activeSet c W F a start p n := by
  rintro ⟨i, _, hDyad⟩
  let r := scale i
  let j := W.stage r
  have hr : 0 < r := by dsimp [r, scale]; positivity
  have hrBound : r ≤ 2*L^3/a := by
    have he := (le_div_iff₀ hr).mp (show a/2 ≤ energy c k/r from hDyad.2.2.2.1.1)
    apply (le_div_iff₀ ha).2
    linarith only [he, hUpper, show r*a = 2*(a/2*r) by ring]
  have hj : (j : ℝ) ≤ W.stage (L^5) := by exact_mod_cast W.increasing (hrBound.trans hScale)
  have hjPos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from (by decide : 0 < 3).trans_le (hStage r hr))
  have hLower : a/(16*(j : ℝ)) ≤ ∑ i, (legEnergy c (k i))^2 :=
    trialSigma_ge_of_dyadRegion c W F hStage hDyad
  have hCompare : δ / (1+(W.stage (L^5) : ℝ)) ≤ a/(16*(j : ℝ)) := by
    calc
      _ ≤ (a/16) / (1+(W.stage (L^5) : ℝ)) := div_le_div_of_nonneg_right hδ (by positivity)
      _ ≤ (a/16) / j :=
        div_le_div_of_nonneg_left (by positivity) hjPos (by linarith)
      _ = _ := by rw [div_div]
  exact hSquare.not_ge (hCompare.trans hLower)

private theorem softGuard_wave_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {B a q : ℝ} {v : x.H.E}
    (hv : x.F.energy.P (Icc (c.mass*B) (c.mass*a)) v = v)
    (hq : 0 ≤ q) (hs : QG.Scalar.Integration.SquareCap x (Real.sqrt q) v) :
    ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      B ≤ energy c k ∧ energy c k ≤ a ∧ ∑ i, (legEnergy c (k i))^2 < q := by
  intro n
  have hE := energy_bounded_wave S (h := c.hbar)
    (indBB (measurableSet_Icc (a := c.mass*B) (b := c.mass*a))) n v
  rw [boundedInd _ measurableSet_Icc, ← hF, hv] at hE
  have hs' := hs n
  rw [hF] at hs'
  filter_upwards [hE, hs'] with k he hk hn
  have hIn : (freeTotal c.hbar k).1 ∈ Icc (c.mass*B) (c.mass*a) := by
    by_contra hout
    exact hn (by rw [he]; simp only [ind, indicator_of_notMem hout, zero_smul])
  have hm : 0 < c.mass := planck_pos c
  refine ⟨(le_div_iff₀ hm).2 (by simpa only [mul_comm B] using hIn.1),
    (div_le_iff₀ hm).2 (by simpa only [mul_comm a] using hIn.2), ?_⟩
  have hσ : ∃ σ, S.wave n v k σ ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨σ,hσ⟩ := hσ
  have hSquare := hk σ hσ
  change ∑ i, (frequency c (k i))^2 < (Real.sqrt q)^2 at hSquare
  simpa only [softGuard_frequency, Real.sq_sqrt hq] using hSquare

end QG.Scalar.Dynamics.Radiation
