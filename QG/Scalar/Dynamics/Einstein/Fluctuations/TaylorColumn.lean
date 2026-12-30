import QG.Scalar.Dynamics.Einstein.Fluctuations.LetterTaylor
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! First-order Taylor polynomials on the actual physical graph.
The remainder uses the order-zero propagator on each moving letter.
Only the two fixed coefficients require an insertion. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open QG.Scalar.Measurements.Laboratory.PlanePrice
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

/-- A common graph budget for the initial value, the linear coefficient
and the signed second-order remainder on the physical kick interval. -/
def MidTaylor (x : Realized c) (L : ℝ) (m : ℕ) (A : ℝ) (v : ℝ → x.H.E) : Prop :=
  let G := fun u => x.F.energy.graphBound m (x.J.symm u)
  G (v 0) A ∧ ∃ d : x.H.E, G d (A * L^(3/2 : ℝ)) ∧
    ∀ b : ℝ, |b| * L ≤ 1 → G (v b - v 0 - b • d) (A * b^2 * L^3)

namespace MidTaylor

variable {L A B : ℝ} {m k : ℕ} {v : ℝ → x.H.E}

theorem enlarge (hv : MidTaylor x L m A v) (h : A ≤ B) (hL : 0 ≤ L) :
    MidTaylor x L m B v := by
  obtain ⟨h₀, d, hd, hR⟩ := hv
  exact ⟨bound_enlarge h₀ h, d, bound_enlarge hd (by gcongr),
    fun b hb => bound_enlarge (hR b hb) (by gcongr)⟩

theorem lower (hv : MidTaylor x L k A v) (h : m ≤ k) :
    MidTaylor x L m A v := by
  have hp := (freeOrbit x.F c.quantum).positive
  obtain ⟨h₀, d, hd, hR⟩ := hv
  exact ⟨bound_lower hp h h₀, d, bound_lower hp h hd,
    fun b hb => bound_lower hp h (hR b hb)⟩

theorem constant (hL : 0 ≤ L) {u : x.H.E} (hu : x.F.energy.graphBound m (x.J.symm u) A) :
    MidTaylor x L m A (fun _ => u) := by
  have hA := bound_nonneg hu
  have hZero {D : ℝ} (hD : 0 ≤ D) : x.F.energy.graphBound m (x.J.symm 0) D :=
    ⟨0, by rw [map_zero]; exact graphMem.mpr (x.F.energy.power m).graph.zero_mem, by simpa using hD⟩
  refine ⟨hu, 0, hZero (by positivity), fun b _ => ?_⟩
  rw [sub_self, smul_zero, sub_zero]
  exact hZero (by positivity)

end MidTaylor

/-- Advance the three graph budgets through a single signed letter.
Splitting off the Taylor polynomial first avoids differentiating a
chosen graph witness as the incoming column moves. -/
theorem mid_push_letter (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (s : TestsAtMarks) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ i ∈ s.flatMap (responseActualMarkLetters w L), ∀ {A : ℝ} {v : ℝ → x.H.E},
        MidTaylor x L k A v →
        MidTaylor x L m (C * L^ε * A) (fun b => responseLetterUnitary w b i (v b)) := by
  obtain ⟨k,hk,C,hC,ht⟩ := mid_letter_taylor w a S B hx hF h s m hε
  refine ⟨k, hk, 3*C, by linarith, ?_⟩
  intro L hL i hi A v hv
  have hLp := zero_lt_one.trans_le hL
  have hεL := Real.one_le_rpow hL hε.le
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨⟨u₀,hu₀,h₀⟩,d,⟨u₁,hu₁,h₁⟩,hR⟩ := hv
  have hA := (norm_nonneg _).trans h₀
  let U (b : ℝ) := responseLetterUnitary w b i
  obtain ⟨e,he₀,he₁,he⟩ := ht hL i hi hu₀
  obtain ⟨_,hd₀,_,hd⟩ := ht hL i hi hu₁
  have hBudget : C * A ≤ C * L^ε * A := by
    gcongr
    exact le_mul_of_one_le_right hC₀ hεL
  refine ⟨bound_enlarge he₀ ?_, e + U 0 d, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h₀ hC₀).trans
      (hBudget.trans (by nlinarith [show 0 ≤ C * L^ε * A by positivity]))
  · change x.F.energy.graphBound m (x.J.symm (e + U 0 d)) _
    rw [map_add]
    refine bound_enlarge (bound_add he₁ hd₀) ?_
    calc
      _ ≤ C * L^(3/2 : ℝ) * A + C * (A * L^(3/2 : ℝ)) := by gcongr
      _ = 2 * (C * A) * L^(3/2 : ℝ) := by ring
      _ ≤ 3 * (C * L^ε * A) * L^(3/2 : ℝ) := by gcongr; norm_num
      _ = _ := by ring
  · intro b hb
    let r := v b - v 0 - b • d
    obtain ⟨u₂,hu₂,h₂⟩ := hR b hb
    obtain ⟨_,_,_,hr⟩ := ht hL i hi hu₂
    have hAlg :
        U b (v b) - U 0 (v 0) - b • (e + U 0 d) =
          (U b (v 0) - U 0 (v 0) - b • e) + b • (U b d - U 0 d) + U b r := by
      dsimp only [r]
      rw [map_sub, map_sub, map_real_smul (U b) (U b).continuous, smul_add, smul_sub]
      abel
    change x.F.energy.graphBound m
      (x.J.symm (U b (v b) - U 0 (v 0) - b • (e + U 0 d))) _
    rw [hAlg, map_add, map_add, map_real_smul x.J.symm x.J.symm.continuous]
    have hD := bound_smul (b : ℂ) (hd b hb).2.1
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.coe_smul] at hD
    refine bound_enlarge (bound_add (bound_add (he b hb).2.2 hD) (hr b hb).1) ?_
    calc
      _ ≤ C * b^2 * L^(3+ε) * A +
            |b| * (C * |b| * L^(3/2+ε) * (A * L^(3/2 : ℝ))) +
            C * L^ε * (A * b^2 * L^3) := by gcongr
      _ = _ := by
        have hPower : L^(3/2+ε) * L^(3/2 : ℝ) = L^(3+ε) := by
          rw [← Real.rpow_add hLp, show 3/2+ε+3/2 = 3+ε by ring]
        rw [show |b| * (C * |b| * L^(3/2+ε) * (A * L^(3/2 : ℝ))) =
            C * |b|^2 * (L^(3/2+ε) * L^(3/2 : ℝ)) * A by ring,
          hPower, sq_abs, Real.rpow_add hLp, Real.rpow_ofNat]
        ring

end QG.Scalar.Fields
