import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedCoherent
import QG.Scalar.Laboratory.Communication.WorkingSpace.HighVacuum

/-! At first graph order, the low Weyl factor multiplies the vacuum
graph price by a constant independent of the packet and band reader. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Approximation Canonical.InstalledSupply

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

theorem BandReader.eventually_coherent_jointGraph (σ : Shear c) (S : Sectors x.H)
    (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β) (w : Field x)
    {z : Label} (hz : BoundedLabel c.hbar z) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (E : Envelopes) (T : x.H.E →L[ℂ] FrameSpace x.H),
      BandReader x S j T →
      (∀ i,
        let f := packetAmp c E j i
        Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
          lowEdge x ≤ c.length * ‖k‖ ∧
          |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ) ∧ 0 < side i * k 2) →
      (∀ i l, i ≠ l → Disjoint (tsupport (packetAmp c E j i)) (tsupport (packetAmp c E j l))) →
      (S.jointEnergy c.hbar 1).graphBound ((1 : ℕ) : ℝ)
        (insertPacket T E j (S.scaling (physicalS j) (S.expVec (amplitude c.hbar z))))
        ((j : ℝ)^d) := by
  obtain ⟨d, hVacuum⟩ := BandReader.eventually_vacuum_jointGraph σ S β hx w 1
  obtain ⟨N, hN, hWeights⟩ := boundedLabel_dilate_jointWeights hz
  obtain ⟨C, hC, hWeyl⟩ := jointWeyl_power_polynomial S c.quantum 1
  let f := amplitude c.hbar z
  let α := (Complex.exp (-pairAmp f f / 2))⁻¹
  let P := C * (1 + N)^2
  obtain ⟨K, hK⟩ := exists_nat_ge (‖α‖ * P)
  refine ⟨d + 1, ?_⟩
  filter_upwards [hVacuum, eventually_dilate_lowRegion (x := x) hz, eventually_ge_atTop K]
    with j hj hLow hjK E T hT hPacket hDistinct
  have hS : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  let g := dilate (physicalS j) f
  obtain ⟨hg, hg₂, hg₃, hgN⟩ := hWeights hS
  have hPrice : C * (1 + normAmp (weightAmp (jointLabelWeight 3) g)) ^ 2 ≤ P := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (add_le_add le_rfl hgN) 2) hC.le
    exact add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hInsertedVacuum : (S.jointEnergy c.hbar 1).graphBound ((1 : ℕ) : ℝ)
      (insertPacket T E j S.vac) ((j : ℝ)^d) := by
    change (S.jointEnergy c.hbar 1).graphBound ((1 : ℕ) : ℝ)
      (T.adjoint ((packet_vector_memLp E j S.vac).toLp _)) ((j : ℝ)^d)
    exact hj E T hT hPacket hDistinct
  obtain ⟨u, hu, huBound⟩ := hInsertedVacuum
  have hW := hWeyl hg hg₂ hg₃ hu
  rw [pow_one] at hW
  have hW' : (S.jointEnergy c.hbar 1).graphBound ((1 : ℕ) : ℝ)
      (S.displacement g (insertPacket T E j S.vac)) (P * (j : ℝ)^d) :=
    PlanePrice.bound_enlarge (m := 1) hW (mul_le_mul hPrice huBound (norm_nonneg _) (by dsimp [P]; positivity))
  rw [hT.insertPacket_dilate_expVec S E (amplitude_valid c.quantum z) hLow]
  refine PlanePrice.bound_enlarge (m := 1) (PlanePrice.bound_smul α hW') ?_
  have hJ : ‖α‖ * P ≤ (j : ℝ) := hK.trans (by exact_mod_cast hjK)
  rw [← mul_assoc, pow_succ, mul_comm ((j : ℝ)^d)]
  exact mul_le_mul_of_nonneg_right hJ (by positivity)

end QG.Scalar.Measurements.Laboratory
