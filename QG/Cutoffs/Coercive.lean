import QG.Cutoffs.NormLimit
import QG.Cutoffs.Relative

/-! Uniform in both cutoff and wall strength at a fixed site. Every
fixed number order is controlled by one raw graph on a sufficiently
late tail. Use the first order for norm resolvent convergence. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {n : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

namespace RadialTests

variable (R : RadialTests hh U P)

theorem present {k i : ℕ} (hi : i < k) (b : Series) (d : ℕ) (w : Wall) (m : Occupation n) :
    R.part i m ≤ R.truncation k m + wallWeight hbar b d w m := by
  have h : R.part i m ≤ ∑ j ∈ Finset.range k, R.part j m :=
    Finset.single_le_sum (f := fun j => R.part j m) (fun j _ => R.partNonneg j m)
      (Finset.mem_range.mpr hi)
  have hw : 0 ≤ wallWeight hbar b d w m :=
    mul_nonneg (mul_nonneg (zero_le_one.trans w.property.1) (b.confine d).1.le)
      (radialEigen_nonneg hh _ _ _)
  exact (h.trans (le_add_of_nonneg_right zero_le_one)).trans (le_add_of_nonneg_right hw)

theorem coercive (hn : 0 < n) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, t < k → ∀ (b : Series) (w : Wall) (p : CorePoly n),
      ‖core hh U (weight hh U (powerWeight t) p)‖ ≤ C *
        (‖P.evenSum hh U (R.K+k) p + wallImage hh U b p (2*(R.K+k),w)‖ + ‖core hh U p‖) := by
  obtain ⟨c,hc,h⟩ := R.through hn
  obtain ⟨a,ha,h₀⟩ := R.contribution hn t
  refine ⟨2*(1+c)/a,by positivity,fun k hk b w p => ?_⟩
  let d := 2*(R.K+k)
  let f (m : Occupation n) := R.truncation k m + wallWeight hbar b d w m
  have hf (i) (hi : i < k) : R.part i ≤ f := R.present hi b d w
  let x := core hh U p
  let y := P.evenSum hh U (R.K+k) p + wallImage hh U b p (d,w)
  let z := core hh U (weight hh U f p) + (c : ℂ) • x
  have hid : z = y + (c : ℂ) • x - R.correction k p := by
    dsimp only [z,y,f,correction,wallImage]
    rw [weight_add, LinearMap.add_apply,map_add]
    abel
  have he : ‖R.correction k p‖ ≤ 1/2 * ‖z‖ := h k (by omega) f hf p
  have hz : ‖z‖ ≤ 2 * (‖y‖ + c * ‖x‖) := by
    have h₁ := norm_sub_le (y + (c : ℂ) • x) (R.correction k p)
    rw [← hid] at h₁
    have h₂ := norm_add_le y ((c : ℂ) • x)
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le] at h₂
    linarith
  have hw := weight_norm_scaled_le hh U (s := a) (t := 1) (a := powerWeight t)
    (b := fun m => f m + c) zero_le_one (fun m => by
      rw [one_mul,abs_of_nonneg (mul_nonneg ha.le (powerWeight_pos _ _).le)]
      have hpow : powerWeight t m ≤ powerWeight (R.K+t+1) m :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega)
      exact (mul_le_mul_of_nonneg_left hpow ha.le).trans
        (((h₀ m).trans (hf t hk m)).trans (le_add_of_nonneg_right hc.le))) p
  rw [abs_of_pos ha,one_mul,weight_shift] at hw
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  refine hw.trans (hz.trans ?_)
  change 2 * (‖y‖ + c * ‖x‖) ≤ 2 * (1+c) * (‖y‖ + ‖x‖)
  nlinarith [norm_nonneg x,mul_nonneg hc.le (norm_nonneg y)]

end RadialTests

variable {c : Constants} {r : Regulator c} {a : Site} {L : Expansion (a.g+a.s)}

theorem walledNumber (hj : ∀ d, Jet r.chart r.series (r.basis a) d (L.jet d))
    (R : RadialTests c.quantum (r.coordinates a) L) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in degreeTail a r.series,
      ControlsNumber (numberPower r a t) (r.law a (some m)).raw C := by
  obtain ⟨C,hC,h⟩ := R.coercive (Nat.add_pos_left a.hg _) t
  refine ⟨C,hC,degreeEventually.mpr ⟨2*(R.K+t+1),fun d hd he hmin w v u hg => ?_⟩⟩
  obtain ⟨_,q,_,_,hc,_,_⟩ := r.prescribed a d he hmin w
  rw [r.sameSpace] at hc
  let U := r.coordinates a
  let i := core c.quantum U
  let A := i.comp (polyQuant c.hbar q)
  let B := i.comp (weight c.quantum U (powerWeight t))
  have he' := Nat.two_mul_div_two_of_even he
  let k := d/2 - R.K
  have hk : t < k := by unfold k; omega
  have hd' : 2*(R.K+k) = d := by unfold k; omega
  have hcore (p) : ‖B p‖ ≤ C * (‖A p‖ + ‖i p‖) := by
    have hu := Spectral.graphUnique (core_graph c.quantum U hc p)
      (walledGraph r he hmin w (hj d) p)
    have hb := h k hk r.series w p
    rw [Expansion.evenSum,hd',← hu] at hb
    exact hb
  exact graph_transfer_of_core_bound (H := r.H a) (K := r.H a) (numberOp_closed c.quantum U t)
    i A B (ContinuousLinearMap.id ℂ _) C (numberOp_poly c.quantum U t) hcore
    (((onCore_iff c.quantum U _ q).mp hc _ _).mp hg)

end QG.Cutoffs
