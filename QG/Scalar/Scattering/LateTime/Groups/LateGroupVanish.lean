import QG.Scalar.Scattering.LateTime.Groups.LateGroupMassFloor
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSlot
import QG.Scalar.Scattering.LateTime.Angles.LateActiveBands

/-! A physical lower mass floor and the upper spectator gate restrict
the angular kernel to a polynomial number of bands. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical LogMass ActiveBands

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_slotForm_apply lowerClock_slot_coords_quasi lowerClock_slotTerm
  lowerClock_slotLeft from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n : ℕ}
    {K : KernelRS (2+m) (2+l)} {B δ : ℝ}

def LateInactive (K : KernelRS (2+m) (2+l)) (B δ : ℝ) : Prop :=
  ∀ (q : Shell (2+m)) (q' : Shell (2+l)), total q = total q' →
    δ ≤ invariantMass (total q) → (total q).1 ≤ B → ∀ i j, K q q' i j = 0

theorem LateLift.angular_zero (H : LateLift p K B n) (h : LateInactive K B δ)
    (i : Spins (2+m)) (j : Spins (2+l)) {u : LowerClockCartesianL2 m n}
    (hu : LateGroupMassFloor c δ u) : H.angular i j u = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [angular,fieldSlotOperator_inner,lowerClock_slotForm_apply,inner_zero_right]
  apply integral_eq_zero_of_ae
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  have he := (quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure (2+m) (2+l))).ae hμ.1
  have hc := (lowerClock_slot_coords_quasi p m l n).1.ae hu
  filter_upwards [he,hc] with z hz hf
  rw [Pi.zero_apply]
  unfold lowerClock_slotTerm
  by_cases hv : u (lowerClock_slotLeft c z) = 0
  · rw [hv,mul_zero,mul_zero]
  have hm := hf hv
  simp only [lowerClock_slotLeft,smul_inv_smul₀ c.quantum.ne'] at hm
  have hzero : lowerClock_cutKernel (gateActiveCap c B n) K z.2.1 z.2.2 i j = 0 := by
    unfold lowerClock_cutKernel
    split
    · rename_i hcap
      exact h _ _ hz.2.2 hm (hcap.trans (gateActiveCap_le n)) i j
    · rfl
  rw [hzero,mul_zero,zero_mul]

theorem LateLift.angular_small (H : LateLift p K B n) (h : LateInactive K B δ)
    (i : Spins (2+m)) (j : Spins (2+l)) {u : LowerClockCartesianL2 m n} {r : ℝ}
    (hu : ∃ v, ‖u-v‖ ≤ r ∧ LateGroupMassFloor c δ v) :
    ‖H.angular i j u‖ ≤ H.price * r := by
  obtain ⟨v,he,hv⟩ := hu
  have hdiff := (H.angular i j).le_of_opNorm_le (H.angular_norm i j) (u-v)
  rw [map_sub,H.angular_zero h i j hv,sub_zero] at hdiff
  exact hdiff.trans (mul_le_mul_of_nonneg_left he H.nonneg)

theorem late_group_inactive (A : CollisionData) (c : Constants) (d : Data) :
    ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ C / η^100 ∧ ∀ {m l : ℕ} {B : ℝ}, B ≤ e → ∀ j ∉ S,
        LateInactive (block d A c j (2+m) (2+l)) B (Real.exp (-1)*η^24) := by
  obtain ⟨e,he,C,hC,h⟩ := late_active_bands A c d
  refine ⟨e,he,C,hC,?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-1)) c.quantum)]
    with η hη hℏ
  have hμ : η^25 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hη.1 _,pow_le_one₀ hη.1.le hη.2⟩
  obtain ⟨S,hS,hact⟩ := h _ hμ
  refine ⟨S,by rw [← pow_mul] at hS; exact hS,?_⟩
  intro m l B hB j hj q q' hq hm hE i k
  have hd : c.hbar*η^25 ≤ invariantMass (total q) := by
    refine le_trans ?_ hm
    rw [pow_succ,mul_comm (η^24),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' c.quantum).mp hℏ.2) (pow_nonneg hη.1.le _)
  have hf := ordinary_total_future_of_mass_pos q ((mul_pos c.quantum hμ.1).trans_le hd)
  have hhi := (mass_le_lab_energy (total q) hf).trans (hE.trans hB)
  exact not_ne_iff.mp (mt (hact (by omega) (by omega) q q' hq hd hhi i k j) hj)

end QG.Scalar.Scattering
