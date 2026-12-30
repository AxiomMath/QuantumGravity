import QG.Scalar.Dynamics.Radiation.SoftModes.PowerComparison
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetFramesTransport

/-! Passing from each oriented finite-order difference estimate to the
same joint comparison as in the reached graph calculation. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private idealProduct_cis_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProduct
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem powerRun_cubic {l R : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R)
    (hR' : R ≤ l^(1/100:ℝ)) : l^(-(2:ℝ))*R^3 ≤ l⁻¹ := by
  have h := zero_lt_one.trans_le hl
  calc
    _ ≤ l^(-(2:ℝ))*(l^(1/100:ℝ))^3 := by gcongr
    _ ≤ l^(-(1:ℝ)) := by
      rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = _ := Real.rpow_neg_one _

set_option maxHeartbeats 800000 in
theorem powerComparison_of_letter (S : Sectors x.H) (hL : Tendsto L atTop atTop)
    {U V : ℕ → ℕ → Unitary x.H x.H} {f : ℕ → ℕ → Amp} {θ : ℕ → ℕ → ℝ} (j : ℕ)
    (hGraph : PulseTransport x L (fun n => pulseMovingLetter S (U n j) (f n j) (f n (j+1))))
    {k : ℕ} (hk : 1 ≤ k) {G : ℝ → ℝ} (hG : subpower atTop id G 0)
    (hStep : ∀ᶠ n in atTop, ∀ {R D : ℝ}, 1 ≤ R → R ≤ (L n)^(1/100:ℝ) → 0 ≤ D →
      ∀ {u : x.H.E}, (∀ m ≤ k, x.F.energy.graphBound m u (R^m*D)) →
        ‖idealMovingLetter S (U n) (f n) (θ n) j u - V n j u‖ ≤
          G (L n) * (|b n| * R + (L n)^(-(2:ℝ))*R^3) * D) :
    PowerComparison x L b (fun n => pulseMovingLetter S (U n j) (f n j) (f n (j+1)))
      (fun n => V n j) := by
  refine ⟨hGraph,fun n => -(θ n j),?_⟩
  intro ξ hξ
  have hCost := radialSubpower_mul (radialSubpower_const 2) hG ξ hξ
  refine ⟨k,hk,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hCost,hStep] with n hn hC hStep
  intro R hR hRange u D hNorm hu
  have hl := zero_lt_one.trans_le hn
  have hD := (norm_nonneg _).trans hNorm
  have hAll (m : ℕ) (hm : m ≤ k) : x.F.energy.graphBound m u (R^m*(2*D)) := by
    have h := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive hR hNorm hu
      (p := (m:ℝ)) (Nat.cast_nonneg m) (by exact_mod_cast hm)
    rwa [Real.rpow_natCast,mul_comm (2*D)] at h
  have hAngle (v : x.H.E) : ‖cis (-(θ n j)) • v‖ = ‖v‖ := by
    rw [norm_smul,idealProduct_cis_norm,one_mul]
  have h := hStep hR hRange (by positivity) hAll
  rw [← hAngle] at h
  simp only [idealMovingLetter,map_smul,smul_sub,smul_smul,cis_neg_mul,one_smul] at h
  have hC' : 2 * G (L n) ≤ (L n)^ξ := by
    simpa only [id_eq,zero_add] using (le_abs_self _).trans hC
  refine h.trans ?_
  calc
    _ = 2*G (L n)*(|b n| * R + (L n)^(-(2:ℝ))*R^3)*D := by ring
    _ ≤ (L n)^ξ*(|b n| * R + (L n)^(-(2:ℝ))*R^3)*D := by gcongr
    _ ≤ _ := by gcongr; exact powerRun_cubic hn hR hRange

theorem powerComparison_impulse (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (T : ℝ) {a : Amp} (ha : Annular a) (hL : Tendsto L atTop atTop)
    (d : ℕ) (hd : 32 ≤ d) (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16:ℝ)/d))
    {N : ℕ} {w : SplittingWindows N c} {B₀ : ℕ → Op x.H} {q : ℕ}
    {G : ℕ → ℝ} {Y v : ℕ → Amp} {X : ℕ → ℕ → Amp} {θ : ℕ → ℕ → ℝ}
    (hRun : ∀ᶠ n in atTop, PulsePowerRun w S B₀ A T a (L n) (b n) (G n) q d 11
      (Y n) (v n) (X n) (θ n))
    {j : ℕ} (hj : j = 2 ∨ j = 8) :
    PowerComparison x L b (fun n => pulseMovingLetter S (innerPulseLetter x A S B V T a (L n) (b n) j)
      (powerLabel (L n) (X n) j) (powerLabel (L n) (X n) (j+1)))
      (fun n => innerPulseLetter x A S B V T a (L n) 0 j) := by
  obtain ⟨K,hK,hKG,hStep⟩ := powerImpulse_prices A S B hF T ha d hd 1
  have hGraph := powerTransport_impulse A S B hF V T ha hL d hd hb hRun hj
  refine powerComparison_of_letter S hL
    (U := fun n => innerPulseLetter x A S B V T a (L n) (b n))
    (V := fun n => innerPulseLetter x A S B V T a (L n) 0)
    (f := fun n => powerLabel (L n) (X n)) (θ := θ) j hGraph le_rfl hKG ?_
  filter_upwards [hL.eventually hStep,hL.eventually_ge_atTop 1,hRun,hb] with n hStep hn hRun hb
  intro R D hR _ hD u hu
  have h := (hStep hn hb V hRun hj hu).2.1
  have hK₀ := hK (L n)
  refine h.trans ?_
  rw [mul_assoc (K (L n)) |b n|]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (zero_le_one.trans hK₀)) hD

end QG.Scalar.Dynamics.Radiation
