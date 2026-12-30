import QG.Scalar.Fields.Newton.Spin.HighBall
import QG.Scalar.Fields.Newton.Spin.HighSpinDegree
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

/-! Incident ball transfer and Hamiltonian estimates for the moving spin rows. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {H : Hilbert} (S : Sectors H) (c : Constants)

local notation "J" => S.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (S.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- The spin transfer keeps the incident ball radius at both physical
marginals, with half a power of that radius per open leg. -/
theorem high_spin_transfer (m q : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ {K : ℝ}, 0 ≤ K → ∀ {T : ℝ → EndJ},
      HighSpinBand S c q d K T → ∀ s, ∀ G : Spectrum H, G = J ∨ G = E →
      ∀ {R D : ℝ}, 1 ≤ R → ∀ v : Core, HighBall G (m+q+2) R D v.val →
        HighBall G m R (C * K * Real.sqrt (R^q) * D) (T s v).val := by
  obtain ⟨C₀, hC₀, hZero⟩ := high_spin_ball S c 0 q hd
  obtain ⟨Cₘ, _, hTop⟩ := high_spin_ball S c m q hd
  let C := max C₀ Cₘ
  refine ⟨C, hC₀.trans (le_max_left _ _), ?_⟩
  intro K hK T hT s G hG R D hR v hBall
  have hG₀ : G.nonnegative := by
    rcases hG with h | h
    · rw [h]
      exact S.joint_nonnegative c.quantum zero_le_one
    · rw [h]
      exact (S.energyScale c.quantum).nonnegative
  have hD := (norm_nonneg v.val).trans hBall.norm
  have hR₀ := zero_le_one.trans hR
  let B := C * K * Real.sqrt (R^q) * D
  have hPrice (A : ℝ) (hA : A ≤ C) : A * K * D * Real.sqrt (R^q) ≤ B := by
    dsimp only [B]
    calc
      _ = A * (K * D * Real.sqrt (R^q)) := by ring
      _ ≤ C * (K * D * Real.sqrt (R^q)) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = _ := by ring
  obtain ⟨u, hu, huN⟩ := hZero hK (T s) (hT.symmetric s) G hG (hT.cap s G hG)
    hR v hBall.norm (hBall.graph (0+q+2) (by omega))
  have he : (T s v).val = u := (powerZero G _ _).mp (by simpa only [Nat.cast_zero] using hu)
  have hv : ‖(T s v).val‖ ≤ B := by
    rw [he]
    calc
      _ ≤ C₀ * K * D * Real.sqrt (R^q) := by simpa only [pow_zero, mul_one] using huN
      _ ≤ B := hPrice C₀ (le_max_left _ _)
  obtain ⟨y, hy, hyN⟩ := hTop hK (T s) (hT.symmetric s) G hG (hT.cap s G hG)
    hR v hBall.norm (hBall.graph (m+q+2) le_rfl)
  have hGraph : G.graphBound m (T s v).val (B * R^m) := by
    refine ⟨y, hy, hyN.trans ?_⟩
    calc
      _ = (Cₘ * K * D * Real.sqrt (R^q)) * R^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPrice Cₘ (le_max_right _ _)) (pow_nonneg hR₀ _)
  refine ⟨hv, fun i hi => ?_⟩
  simpa only [Real.rpow_natCast] using
    (softBall_intermediate G hG₀ hR hv hGraph (Nat.cast_nonneg i) (Nat.cast_le.mpr hi))

/-- The quadratic moving spin row has the joint graph and form bounds
required by the Hamiltonian on any time set. -/
theorem high_spin_hamiltonian {I : Set ℝ} {d K : ℝ} (hd : 1 ≤ d) (hK : 0 ≤ K)
    {T : ℝ → EndJ} (hT : HighSpinBand S c 2 d K T) : BroadHamiltonian J I T where
  symmetric s _ := hT.symmetric s
  continuous v := (hT.continuous v).continuousOn
  graph m := by
    obtain ⟨C, hC, hGraph⟩ := high_spin_graph S c 2 m hd
    exact ⟨C * K, mul_nonneg hC hK, fun s _ => hGraph hK hT s⟩
  paired p hp := by
    obtain ⟨C, hC, hForm⟩ := high_spin_quadratic S c p hp hd
    exact ⟨C * K, mul_nonneg hC hK, fun s _ => hForm hK hT s J (Or.inl rfl)⟩

end QG.Scalar.Fields
