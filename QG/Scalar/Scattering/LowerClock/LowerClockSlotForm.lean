import QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
import QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryContraction

/-! A conserving active matrix entry as a bounded form on full Cartesian columns. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private delay_forward_unit from QG.Scalar.Scattering.Delay.DelayQuarticFree

private def lowerClock_slotMeasure (p : Packets x) (m l n : ℕ) :
    Measure (Shell n × (Shell (2+m) × Shell (2+l))) :=
  (volume : Measure (Shell n)).prod (p.measure (2+m) (2+l))

private def lowerClock_slotLeft (c : Constants) {m l n : ℕ}
    (z : Shell n × (Shell (2+m) × Shell (2+l))) : LowerClockCartesian m n :=
  (z.1, c.hbar⁻¹ • z.2.1)

private def lowerClock_slotRight (c : Constants) {m l n : ℕ}
    (z : Shell n × (Shell (2+m) × Shell (2+l))) : LowerClockCartesian l n :=
  (z.1, c.hbar⁻¹ • z.2.2)

private theorem lowerClock_slot_coords_quasi (p : Packets x) (m l n : ℕ) :
    QuasiMeasurePreserving (lowerClock_slotLeft c) (lowerClock_slotMeasure p m l n)
      (lowerClock_cartesianMeasure m n) ∧
    QuasiMeasurePreserving (lowerClock_slotRight c) (lowerClock_slotMeasure p m l n)
      (lowerClock_cartesianMeasure l n) := by
  let ν : Measure (Shell n) := volume
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hscale (a : ℕ) := quasiMeasurePreserving_smul (volume : Measure (Shell (2+a)))
    (inv_ne_zero c.quantum.ne')
  exact ⟨QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν) ((hscale m).comp hL),
    QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν) ((hscale l).comp hR)⟩

private def lowerClock_slotTerm (c : Constants) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) (u : LowerClockCartesianL2 m n) (v : LowerClockCartesianL2 l n)
    (z : Shell n × (Shell (2+m) × Shell (2+l))) : ℂ :=
  conj ((jac c z.2.2 : ℂ) * v (lowerClock_slotRight c z)) * K z.2.1 z.2.2 i j *
    ((jac c z.2.1 : ℂ) * u (lowerClock_slotLeft c z))

private def LowerClockSlotBound (p : Packets x) {m l : ℕ} (K : KernelRS (2+m) (2+l))
    (n : ℕ) (i : Spins (2+m)) (j : Spins (2+l)) (C : ℝ) : Prop :=
  ∀ (u : LowerClockCartesianL2 m n) (v : LowerClockCartesianL2 l n),
    Integrable (lowerClock_slotTerm c K i j u v) (lowerClock_slotMeasure p m l n) ∧
      ‖∫ z, lowerClock_slotTerm c K i j u v z ∂lowerClock_slotMeasure p m l n‖ ≤ C * ‖u‖ * ‖v‖

private def LowerClockSlotAbsoluteBound (p : Packets x) {m l : ℕ} (K : KernelRS (2+m) (2+l))
    (n : ℕ) (i : Spins (2+m)) (j : Spins (2+l)) (C : ℝ) : Prop :=
  ∀ (u : LowerClockCartesianL2 m n) (v : LowerClockCartesianL2 l n),
    Integrable (lowerClock_slotTerm c K i j u v) (lowerClock_slotMeasure p m l n) ∧
      (∫ z, ‖lowerClock_slotTerm c K i j u v z‖ ∂lowerClock_slotMeasure p m l n) ≤ C * ‖u‖ * ‖v‖

private theorem lowerClock_slotBound_of_absolute (p : Packets x) {m l : ℕ}
    (K : KernelRS (2+m) (2+l)) (n : ℕ) (i : Spins (2+m)) (j : Spins (2+l))
    {C : ℝ} (hC : LowerClockSlotAbsoluteBound p K n i j C) : LowerClockSlotBound p K n i j C :=
  fun u v => ⟨(hC u v).1, (norm_integral_le_integral_norm _).trans (hC u v).2⟩

private def lowerClock_slotForm (p : Packets x) {m l : ℕ} (K : KernelRS (2+m) (2+l))
    (n : ℕ) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C) :
    LowerClockCartesianL2 m n →L[ℂ] LowerClockCartesianL2 l n →L⋆[ℂ] ℂ := by
  let μ := lowerClock_slotMeasure p m l n
  let F := lowerClock_slotTerm c (n := n) K i j
  obtain ⟨hL, hR⟩ := lowerClock_slot_coords_quasi p m l n
  have hI (u : LowerClockCartesianL2 m n) (v : LowerClockCartesianL2 l n) : Integrable (F u v) μ := (hC u v).1
  refine LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun u v => ∫ z, F u v z ∂μ) ?_ ?_ ?_ ?_) C ?_
  · intro u u' v
    rw [← integral_add (hI u v) (hI u' v)]
    apply integral_congr_ae
    filter_upwards [hL.ae (Lp.coeFn_add u u')] with z hz
    simp only [F, lowerClock_slotTerm, hz, Pi.add_apply, mul_add]
  · intro a u v
    simp only [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [hL.ae (Lp.coeFn_smul a u)] with z hz
    simp only [F, lowerClock_slotTerm, hz, Pi.smul_apply, smul_eq_mul]
    ring
  · intro u v v'
    rw [← integral_add (hI u v) (hI u v')]
    apply integral_congr_ae
    filter_upwards [hR.ae (Lp.coeFn_add v v')] with z hz
    simp only [F, lowerClock_slotTerm, hz, Pi.add_apply, mul_add, map_add, add_mul]
  · intro a u v
    simp only [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hR.ae (Lp.coeFn_smul a v)] with z hz
    simp only [F, lowerClock_slotTerm, hz, Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply]
    ring
  · intro u v
    exact (hC u v).2

private theorem lowerClock_slotForm_apply (p : Packets x) {m l : ℕ} (K : KernelRS (2+m) (2+l))
    (n : ℕ) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C)
    (u : LowerClockCartesianL2 m n) (v : LowerClockCartesianL2 l n) :
    lowerClock_slotForm p K n i j hC u v =
      ∫ z, lowerClock_slotTerm c K i j u v z ∂lowerClock_slotMeasure p m l n := rfl

private def lowerClock_physicalPhase (c : Constants) {m n : ℕ} (t : ℝ)
    (z : LowerClockCartesian m n) : ℂ :=
  forward c.hbar t (total (c.hbar • z.2) + freeTotal c.hbar z.1).1

private theorem lowerClock_slotForm_phase (p : Packets x) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C)
    (t : ℝ) (u u' : LowerClockCartesianL2 m n) (v v' : LowerClockCartesianL2 l n)
    (hu : u' =ᵐ[lowerClock_cartesianMeasure m n] fun z => lowerClock_physicalPhase c t z * u z)
    (hv : v' =ᵐ[lowerClock_cartesianMeasure l n] fun z => lowerClock_physicalPhase c t z * v z) :
    lowerClock_slotForm p K n i j hC u' v' = lowerClock_slotForm p K n i j hC u v := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure (2+m) (2+l)
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := lowerClock_slot_coords_quasi p m l n
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  rw [lowerClock_slotForm_apply, lowerClock_slotForm_apply]
  apply integral_congr_ae
  filter_upwards [hc, hL.ae hu, hR.ae hv] with z hz hu hv
  unfold lowerClock_slotTerm
  rw [hu, hv]
  have he : lowerClock_physicalPhase c t (lowerClock_slotLeft c z) =
      lowerClock_physicalPhase c t (lowerClock_slotRight c z) := by
    simp only [lowerClock_physicalPhase, lowerClock_slotLeft, lowerClock_slotRight,
      smul_inv_smul₀ c.quantum.ne', hz.2.2]
  rw [he]
  let η := lowerClock_physicalPhase c t (lowerClock_slotRight c z)
  have hη : conj η * η = 1 := delay_forward_unit c.hbar t _
  simp only [map_mul]
  linear_combination (conj (jac c z.2.2 : ℂ) * conj (v (lowerClock_slotRight c z)) *
    K z.2.1 z.2.2 i j * (jac c z.2.1 : ℂ) * u (lowerClock_slotLeft c z)) * hη

end QG.Scalar.Scattering
