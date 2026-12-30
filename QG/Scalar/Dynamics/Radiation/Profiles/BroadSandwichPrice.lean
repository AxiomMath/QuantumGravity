import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadProfilePrice

/-! With the finite cubic coefficient the same estimate pays for the velocity and the entire real tangent. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

theorem broad_sandwich_price {F G : ValidAmp → Amp} {φ α P D J U H : ℝ}
    {p q : Amp} (hp : Amplitude p) (hq : Amplitude q)
    (hF : BroadTangentBound F U) (hG : BroadTangentBound G P)
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hU : 0 ≤ U) (hJ : 1 ≤ J)
    (hH : 1 ≤ H) (hDH : D ≤ H)
    (hφ : |φ| ≤ 1) (hα : |α| ≤ P*D^2)
    (hp' : D*normAmp p ≤ 2*J) (hq' : normAmp q ≤ P*D) (hF' : D^2*U ≤ 10*J^2) :
    BroadTangentBound (broadSandwichHessian φ α p q F G) (53*P*J^2*H) ∧
      normAmp ((2*φ*α) • p + φ^2 • q) ≤ 53*P*J^2*H := by
  have hn : 0 ≤ normAmp p := Real.sqrt_nonneg _
  have hn' : 0 ≤ normAmp q := Real.sqrt_nonneg _
  have hJ₀ := zero_le_one.trans hJ
  have hJ' : J ≤ J^2 := by rw [pow_two]; exact le_mul_of_one_le_right hJ₀ hJ
  have hP' : P ≤ P*J^2 := le_mul_of_one_le_right hP (hJ.trans hJ')
  have hPJ := mul_le_mul_of_nonneg_left hJ' hP
  have hφ₂ : |φ^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hφ
  have hφ' : |2*φ| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hφ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)
  constructor
  · refine (((hG.smul (φ^2)).add (((BroadTangentBound.product hp hq).add
      (BroadTangentBound.product hq hp)).smul φ)).add
      (((BroadTangentBound.product hp hp).add (hF.smul (2*φ))).smul α)).mono ?_
    have h₁ : |φ^2| * P ≤ P := mul_le_of_le_one_left hP hφ₂
    have h₂ : |φ| * (4*normAmp p*normAmp q + 4*normAmp q*normAmp p) ≤ 16*P*J := by
      calc
        _ ≤ 4*normAmp p*normAmp q + 4*normAmp q*normAmp p :=
          mul_le_of_le_one_left (by positivity) hφ
        _ = 8 * normAmp p * normAmp q := by ring
        _ ≤ 8 * normAmp p * (P*D) := mul_le_mul_of_nonneg_left hq' (by positivity)
        _ = 8*P*(D*normAmp p) := by ring
        _ ≤ 8*P*(2*J) := mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = _ := by ring
    have h₃ : |α| * (4*normAmp p*normAmp p + |2*φ| * U) ≤ 36*P*J^2 := by
      calc
        _ ≤ P*D^2*(4*normAmp p*normAmp p + 2*U) :=
          mul_le_mul hα (add_le_add le_rfl (mul_le_mul_of_nonneg_right hφ' hU))
            (by positivity) (by positivity)
        _ = P*(4*(D*normAmp p)^2 + 2*(D^2*U)) := by ring
        _ ≤ P*(4*(2*J)^2 + 2*(10*J^2)) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hp' 2) (by norm_num))
              (mul_le_mul_of_nonneg_left hF' (by norm_num))) hP
        _ = _ := by ring
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hH)
    linarith only [h₁,h₂,h₃,hP',hPJ]
  · have h₁ : |2*φ*α| * normAmp p ≤ 4*P*J*D := by
      rw [abs_mul]
      calc
        _ ≤ (2*(P*D^2))*normAmp p := mul_le_mul_of_nonneg_right
          (mul_le_mul hφ' hα (abs_nonneg _) (by norm_num)) hn
        _ = 2*P*D*(D*normAmp p) := by ring
        _ ≤ 2*P*D*(2*J) := mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = _ := by ring
    have h₂ : |φ^2| * normAmp q ≤ P*D := (mul_le_of_le_one_left hn' hφ₂).trans hq'
    calc
      _ ≤ normAmp ((2*φ*α) • p) + normAmp (φ^2 • q) :=
        normAmp_add_bound (line_valid hp _) (line_valid hq _)
      _ ≤ 4*P*J*D + P*D := by
        rw [normAmp_real_smul _ hp,normAmp_real_smul _ hq]
        exact add_le_add h₁ h₂
      _ = (4*P*J+P)*D := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hP',hPJ,hP]) hDH hD (by positivity)

theorem broad_sandwich_velocity (c : Constants) {l φ α : ℝ} (hl : 1 ≤ l)
    {p q : Amp} (hp : Amplitude p) (hq : Amplitude q) :
    let g := newtonCubicDirection c l φ α 1 p q
    Amplitude g ∧ c.hbar/l * normAmp g =
      normAmp ((2*φ*α) • p + φ^2 • ((-c.hbar/l) • q)) := by
  intro g
  have hl₀ := zero_lt_one.trans_le hl
  have hg : Amplitude g := amplitude_add (line_valid hp _) (line_valid hq _)
  have he : (-c.hbar/l) • g = (2*φ*α) • p + φ^2 • ((-c.hbar/l) • q) := by
    have h : (-c.hbar/l) * (-(l*(2*φ*α*1))/c.hbar) = 2*φ*α := by
      field_simp [c.quantum.ne',hl₀.ne']
    unfold g newtonCubicDirection
    rw [smul_add,smul_smul,h,smul_comm (-c.hbar/l)]
  refine ⟨hg,?_⟩
  rw [← he,normAmp_real_smul _ hg,neg_div,abs_neg,abs_of_pos (div_pos c.quantum hl₀)]

end QG.Scalar.Dynamics.Radiation
