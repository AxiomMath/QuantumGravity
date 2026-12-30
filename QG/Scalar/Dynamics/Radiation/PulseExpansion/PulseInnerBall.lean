import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWord
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseCaps

/-! Restore the ordinary identification on the target column after the comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private outgoing_restored_dyad from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowDyad
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

variable {c : Constants} {x : Realized c} {L b γ : ℕ → ℝ}

private theorem remove_displacement_distance {H : Hilbert} (D P : Unitary H H)
    (q : ℂ) (hq : ‖q‖ = 1) (a y v : H.E) :
    ‖D.symm (q • a) - v‖ ≤ ‖a - P y‖ + ‖D.symm (q • y) - v‖ + ‖P (D v) - D v‖ := by
  rw [← D.norm_map, map_sub, D.apply_symm_apply]
  have h := dist_triangle4 (q • a) (q • P y) (P (D v)) (D v)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,hq,one_mul,
    ← map_smul,← map_sub,P.norm_map] at h
  have hEq : ‖D.symm (q • y)-v‖ = ‖q • y-D v‖ := by
    rw [← D.norm_map,map_sub,D.apply_symm_apply]
  rwa [hEq]

/-- On a comoving dyad keep the ideal product in the inner coordinates.
Both uses of the end comparison are on free-frame vectors. -/
def InnerBall (x : Realized c) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (Z : Unitary x.H x.H) (T : ℝ) (a : Amp) (g : ℕ → Amp) (L b γ : ℕ → ℝ) : Prop :=
  ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
    ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
      ‖(S.displacement (g n)).symm
        (cis (-γ n) • innerPulse x A S B Z T a (L n) (b n) v) - x.F.free T v‖ ≤
        |G n| * (|b n| * (2:ℝ)^j + (L n)^(-(2:ℝ))*((2:ℝ)^j)^3)*‖v‖

private theorem inner_ball_price {A C G J t u b R v : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G) (_hJ : 0 ≤ J)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hb : 0 ≤ b) (hR : 1 ≤ R) (hv : 0 ≤ v) :
    G*t*(u*R^3)*v + A*u*((2*R)^2*v) + J*(b*R+u*R^3)*v + A*u*(C*R^2*v) ≤
      ((G*t+A*(4+C))+J)*(b*R+u*R^3)*v := by
  have hR₀ := zero_le_one.trans hR
  have h₂ : R^2 ≤ R^3 := pow_le_pow_right₀ hR (by decide)
  have h₃ : u * R^3 ≤ b*R+u*R^3 := le_add_of_nonneg_left (by positivity)
  calc
    _ = G*t*(u*R^3)*v + A*(4+C)*(u*R^2)*v + J*(b*R+u*R^3)*v := by ring
    _ ≤ G*t*(b*R+u*R^3)*v + A*(4+C)*(b*R+u*R^3)*v + J*(b*R+u*R^3)*v := by
      have h₄ := (mul_le_mul_of_nonneg_left h₂ hu).trans h₃
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- The cut/inner comparison and the low dyad ideal estimate imply the
full physical uniform ball at the same phase. -/
theorem inner_ball_actual (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) (hEnds : InnerEnds x Z) (hL : Tendsto L atTop atTop)
    (hWait : PulseInnerWait x A S B Z (amplitude c.hbar z) L b)
    (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hw : ∀ k : ℕ, ∃ B ≥ (0:ℝ), ∀ᶠ n in atTop,
      X k (toEnergy c (g n)) ∧ xNorm k (toEnergy c (g n)) ≤ B ∧ normAmp (g n) ≤ B)
    (hBall : InnerBall x A S B Z T (amplitude c.hbar z) g L b γ) :
    let d := closingPulse c T z hz
    ∃ F : ℕ → ℝ, subpower atTop L F 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
        ‖(S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v) -
          x.F.free (duration d) v‖ ≤
          |F n| * (|b n| * (2:ℝ)^j + (L n)^(-(2:ℝ))*((2:ℝ)^j)^3)*‖v‖ := by
  intro d
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  obtain ⟨K,hK,hEnd⟩ := hEnds
  obtain ⟨G,hG,hWait⟩ := hWait
  obtain ⟨J,hJ,hBall⟩ := hBall
  obtain ⟨C,hC,hRest⟩ := rareReturn_outgoing_restored_graphs d S hF g hg hw 2 (by norm_num)
  have hConst (r : ℝ) : subpower atTop L (fun _ => r) 0 := by
    intro ε hε
    simpa only [Function.comp_apply,zero_add] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |r|
  let t := 1+|T|/c.hbar
  have ht : 0 ≤ t := add_nonneg zero_le_one (div_nonneg (abs_nonneg T) c.quantum.le)
  let M := C*(2:ℝ)^2
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨_,subpower_zero_add hL (subpower_zero_add hL
    (closing_pair_subpower_mul hL hG (hConst t)) (hConst (K*(4+M)))) hJ,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hWait,hBall,hRest] with n hn hWait hBall hRest
  intro j hj v hv
  let R := (2:ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR₀ := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hn
  have hV : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 :=
    hv.mono fun e he => (le_sub_iff_add_le').mpr he.2.1
  obtain ⟨y,hy,hyN⟩ := positivePower_of_upper_support _ (freeOrbit x.F c.quantum).positive
    (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ 2*R-1) hV
  rw [show 1+(2*R-1) = 2*R by ring,Real.rpow_two] at hyN
  obtain ⟨q,hq,hqN⟩ := outgoing_restored_dyad d S g hR (by norm_num : (0:ℝ) ≤ 2)
    hC hRest hv
  rw [Real.rpow_two,Real.rpow_two] at hqN
  have hEntry := (hEnd hn hy).trans (mul_le_mul_of_nonneg_left hyN (by positivity))
  have hExit := (hEnd hn hq).trans (mul_le_mul_of_nonneg_left hqN (by positivity))
  rw [← innerIdentification_difference Z x.J] at hExit
  have hTime : duration d = T := closingPulse_duration c T z hz
  have hActual := (innerPulse_distance w A S B hx T z hz Z hl (b n) v).trans
    (add_le_add (hWait j hj v hv T) hEntry)
  let D := S.displacement (g n)
  have hMatch := remove_displacement_distance D (innerIdentification x Z x.J (L n))
    (cis (-γ n)) (Complex.norm_exp_I_mul_ofReal _)
    ((x.F.scaling (L n)).symm (exitRun w d (L n) (b n) (x.F.scaling (L n) v)))
    (innerPulse x A S B Z T (amplitude c.hbar z) (L n) (b n) v)
    (x.F.free (duration d) v)
  have hIdeal := hBall j hj v hv
  rw [show x.F.free T v = x.F.free (duration d) v by rw [hTime]] at hIdeal
  have hStep := hMatch.trans (add_le_add (add_le_add hActual hIdeal) hExit)
  refine hStep.trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ |(|G n*t| + |K*(4+M)|)| + |J n|),
    abs_of_nonneg (by positivity : 0 ≤ |G n*t| + |K*(4+M)|),abs_mul,abs_of_nonneg ht,
    abs_of_nonneg (by positivity : 0 ≤ K*(4+M))]
  exact inner_ball_price hK hM (abs_nonneg _) (abs_nonneg _) ht (by positivity)
    (abs_nonneg _) hR (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
