import QG.Scalar.Laboratory.Communication.Offers.ScaledTrajectory
import QG.Scalar.Laboratory.Communication.Offers.ScaledPulse

/-! Fourier entries and the actual lifted pulse transport with the
same fixed bank and the same scaled trajectory. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledEntry

open ScalarModel Boson Recognition Canonical.Timing
open ScalarModel.Lab (Ordinary Step Means Frequency ω)
open ScaledSpares ScaledGate ScaledPulse ScaledCircle ScaledTrajectory ScaledBank

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L ε : ℝ}
  {O : Ordinary A} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)} {r : ℕ}
  (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hL : 0 < L) (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)
  (C : Circle O 1 ε y g slots)

local notation "Uₗ" => S.scaling L
local notation "C₁" => circle a S b hx hL hq hp C

theorem entry_scaling (i j : Frequency r) :
    (C₁).entry i j = carry Uₗ (C.entry i j) := by
  let J := carryLinear Uₗ
  let F (t : ℝ) := cis ((ω j - ω i) * t) • C.B t
  have hCont : Continuous F := by
    have hCis : Continuous cis := by unfold cis; fun_prop
    exact (hCis.comp (continuous_const.mul continuous_id)).smul (C.regular.1 0).continuous
  have hIntegral :
      (∫ t in (-8 : ℝ)..8, cis ((ω j - ω i) * t) • (C₁).B t) =
      carry Uₗ (∫ t in (-8 : ℝ)..8, F t) := by
    simp_rw [circle_B, ← carryLinear_apply]
    change (∫ t in (-8 : ℝ)..8, cis ((ω j - ω i) * t) • J (C.B t)) =
      J (∫ t in (-8 : ℝ)..8, F t)
    simp_rw [← map_smul]
    exact J.intervalIntegral_comp_comm (hCont.intervalIntegrable (μ := volume) (-8 : ℝ) 8)
  have hOne : carryLinear Uₗ (1 : Op x.H) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [carryLinear_apply, carryApply]
    exact (Uₗ).apply_symm_apply v
  unfold Circle.entry
  rw [hIntegral]
  simp only [← carryLinear_apply, map_add, ← Complex.coe_smul, map_smul]
  split_ifs
  · rw [map_smul, hOne]
  · rw [map_zero]

/-- The exact block-clock equations use the same finite bank, carried
with the same unitary as every operator entry. -/
theorem blockClock_scaling (hF : x.F = S.fock c.hbar) (B : DialBank x r)
    {d : Op x.H} {s : Preset} (h : blockClock B C d s) :
    blockClock (bank S hF hL B) C₁ (carry Uₗ d) s := by
  obtain ⟨hLower, hPos, hRows⟩ := h
  rw [blockClock, weight_eq (circle_ψ a S b hx hL hq hp C)]
  refine ⟨hLower, hPos, ?_⟩
  intro k v
  obtain ⟨v, rfl⟩ := (Uₗ).surjective v
  simp only [bank_V, bank_Q, carryAt, entry_scaling]
  rw [hRows, map_sum]

/-- On each continuous vector fibre the full pulse lift is carried.
The scaled physical time enters the same Fourier phase at t/L. -/
theorem liftPacket_scaling (hF : x.F = S.fock c.hbar) (B : DialBank x r)
    (s : Preset) (t : ℝ) (u : ℝ → x.H.E) (hu : Continuous u) :
    liftPacket (bank S hF hL B) C₁ s t (fun θ => Uₗ (u θ)) =
      Uₗ (liftPacket B C s (t / L) u) := by
  unfold liftPacket
  simp only [circle_Δ, circle_ψ, weight_eq (circle_ψ a S b hx hL hq hp C), div_one,
    bank_V, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  let J := unitaryOp Uₗ
  let F (θ : ℝ) := (cis (-ω k * (t / L + θ)) * C.ψ (-1 + θ)) • u θ
  have hCont : Continuous F := by
    have hCis : Continuous cis := by unfold cis; fun_prop
    have hPhase : Continuous (fun θ : ℝ => -ω k * (t / L + θ)) := by fun_prop
    have hArg : Continuous (fun θ : ℝ => -1 + θ) := by fun_prop
    exact ((hCis.comp hPhase).mul ((C.pulse.1 0).continuous.comp hArg)).smul hu
  have hIntegral :
      (∫ θ in (-C.Δ)..C.Δ, (cis (-ω k * (t / L + θ)) * C.ψ (-1 + θ)) • Uₗ (u θ)) =
      Uₗ (∫ θ in (-C.Δ)..C.Δ, F θ) := by
    change (∫ θ in (-C.Δ)..C.Δ, (cis (-ω k * (t / L + θ)) * C.ψ (-1 + θ)) • J (u θ)) =
      J (∫ θ in (-C.Δ)..C.Δ, F θ)
    simp_rw [← map_smul]
    exact J.intervalIntegral_comp_comm (hCont.intervalIntegrable (μ := volume) (-C.Δ) C.Δ)
  rw [hIntegral, ← Complex.coe_smul, ← map_smul, carryAt]
  rfl

/-- The transported trajectory on a transported input gives the exact
lift of the original trajectory column. -/
theorem liftPacket_trajectory (hF : x.F = S.fock c.hbar) (B : DialBank x r)
    (s : Preset) (t : ℝ) (P : Trajectory C) (v : x.H.E) :
    liftPacket (bank S hF hL B) C₁ s t
      (fun θ => (trajectory a S b hx hL hq hp P).U θ t (Uₗ v)) =
    Uₗ (liftPacket B C s (t / L) (fun θ => P.U θ (t / L) v)) := by
  simp_rw [trajectory_U]
  refine liftPacket_scaling a S b hx hL hq hp C hF B s t _ ?_
  exact (P.continuous v).comp (continuous_id.prodMk continuous_const)

end QG.Scalar.Measurements.Laboratory.ScaledEntry
