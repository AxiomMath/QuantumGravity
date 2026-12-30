import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
import QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeRange
import QG.Scalar.Scattering.Products.PoleSingleTest
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenClip

/-! The bounded physical energy commutator of one installed large reserve. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Recognition QG.Canonical QG.Spectral QG.Boson QG.Scalar.Scattering
open CellReserve RadialDelay LogMass UpperClock
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest
open private norm_le_of_wave_norm_le from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenClip
open private reserveProjection_commutes from QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeRange
open private CellReserve.Data.largeClosed from QG.Canonical.CellReserve
open private upperMass_pos upperEdge_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {j m n : ℕ}

private def cellValue (c : Constants) (M : UpperMesh) (j : ℕ) (e : ℝ) : ℝ :=
  if e ∈ cellEvent c M j then e else 0

private theorem cellValue_measurable (c : Constants) (M : UpperMesh) (j : ℕ) :
    Measurable (cellValue c M j) :=
  measurable_id.ite (cellEvent_measurable c M j) measurable_const

private theorem cellValue_nonneg (c : Constants) (M : UpperMesh) (j : ℕ) (e : ℝ) :
    0 ≤ cellValue c M j e := by
  unfold cellValue
  split_ifs with he
  · rw [cellEvent_eq_Ico] at he
    exact (mul_nonneg (upperMass_pos c).le (upperEdge_pos M j).le).trans he.1
  · exact le_rfl

private theorem cellValue_le (c : Constants) (M : UpperMesh) (j : ℕ) (e : ℝ) :
    cellValue c M j e ≤ c.mass * M.edge (j+1) := by
  unfold cellValue
  split_ifs with he
  · rw [cellEvent_eq_Ico] at he
    exact he.2.le
  · exact mul_nonneg (upperMass_pos c).le (upperEdge_pos M _).le

private theorem cellValue_bb (c : Constants) (M : UpperMesh) (j : ℕ) :
    IsBoundedBorel (fun e => (cellValue c M j e : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (cellValue_measurable c M j),
    c.mass * M.edge (j+1), fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (cellValue_nonneg c M j e)]
  exact cellValue_le c M j e

private def fibreEnergy (ϑ : Cutoff) (P : Space3) (y : ℝ) : ℝ :=
  (momentumAt ϑ P y).1

private theorem fibreEnergy_measurable (ϑ : Cutoff) :
    Measurable (Function.uncurry (fibreEnergy ϑ)) := by
  change Measurable (fun z : Space3 × ℝ =>
    Real.sqrt (‖z.1‖ ^ 2 + (ϑ.massUnit * Real.exp z.2)^2))
  fun_prop

private theorem fibreEnergy_mono (ϑ : Cutoff) (P : Space3) :
    Monotone (fibreEnergy ϑ P) := by
  intro s t hst
  change Real.sqrt (‖P‖ ^ 2 + (ϑ.massUnit * Real.exp s)^2) ≤
    Real.sqrt (‖P‖ ^ 2 + (ϑ.massUnit * Real.exp t)^2)
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply pow_le_pow_left₀ (mul_nonneg ϑ.massUnit_pos.le (Real.exp_nonneg s))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) ϑ.massUnit_pos.le

private def energyCentre (p : Profile c M ϑ j) (P : Space3) : ℝ :=
  ∫ y, cellValue c M j (fibreEnergy ϑ P y) * p.value P y ^ 2

private theorem energyCentre_measurable (p : Profile c M ϑ j) :
    Measurable (energyCentre p) :=
  (((cellValue_measurable c M j).comp (fibreEnergy_measurable ϑ)).mul
      (p.measurable.pow_const 2)).stronglyMeasurable.integral_prod_right'.measurable

private theorem profile_support_interval (p : Profile c M ϑ j) {P : Space3} {y : ℝ}
    (h : p.value P y ≠ 0) :
    eligible c M j P ∧ y ∈ Icc (p.left P) (p.right P) := by
  have hP : eligible c M j P := by
    by_contra hn
    exact h (congrFun (p.absent P hn) y)
  exact ⟨hP, p.supported P hP (subset_tsupport (p.value P) h)⟩

private theorem energy_on_profile (p : Profile c M ϑ j) {P : Space3}
    (hP : eligible c M j P) {y : ℝ} (hy : y ∈ Icc (p.left P) (p.right P)) :
    cellValue c M j (fibreEnergy ϑ P y) = fibreEnergy ϑ P y := by
  have hcell := (p.interior P hP).2 hy
  exact ite_eq_left (show fibreEnergy ϑ P y ∈ cellEvent c M j from ⟨hcell.1.le, hcell.2⟩)

private theorem energyCentre_integrable (p : Profile c M ϑ j) {P : Space3}
    (hP : eligible c M j P) :
    Integrable (fun y => cellValue c M j (fibreEnergy ϑ P y) * p.value P y ^ 2) := by
  have hL := (p.normalized P hP).1.integrable_sq.const_mul (c.mass * M.edge (j+1))
  apply hL.mono'
  · exact (((cellValue_measurable c M j).comp ((fibreEnergy_measurable ϑ).comp
        (measurable_const.prodMk measurable_id))).mul
        ((p.measurable.comp (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (cellValue_nonneg c M j _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (cellValue_le c M j _) (sq_nonneg _)

private theorem energyCentre_bounds (p : Profile c M ϑ j) (P : Space3) :
    0 ≤ energyCentre p P ∧ energyCentre p P ≤ c.mass * M.edge (j+1) := by
  by_cases hP : eligible c M j P
  · refine ⟨integral_nonneg (fun y => mul_nonneg (cellValue_nonneg c M j _) (sq_nonneg _)), ?_⟩
    calc
      energyCentre p P ≤ ∫ y, (c.mass * M.edge (j+1)) * p.value P y ^ 2 :=
        integral_mono (energyCentre_integrable p hP)
          ((p.normalized P hP).1.integrable_sq.const_mul _)
          (fun y => mul_le_mul_of_nonneg_right (cellValue_le c M j _) (sq_nonneg _))
      _ = _ := by rw [integral_const_mul, (p.normalized P hP).2, mul_one]
  · have hz : energyCentre p P = 0 := by simp [energyCentre, p.absent P hP]
    rw [hz]
    exact ⟨le_rfl, mul_nonneg (upperMass_pos c).le (upperEdge_pos M _).le⟩

private theorem energyCentre_interval (p : Profile c M ϑ j) {P : Space3}
    (hP : eligible c M j P) :
    energyCentre p P ∈ Icc (fibreEnergy ϑ P (p.left P)) (fibreEnergy ϑ P (p.right P)) := by
  have hsq := (p.normalized P hP).1.integrable_sq
  have hnorm := (p.normalized P hP).2
  constructor
  · calc
      fibreEnergy ϑ P (p.left P) = ∫ y, fibreEnergy ϑ P (p.left P) * p.value P y ^ 2 := by
        rw [integral_const_mul, hnorm, mul_one]
      _ ≤ energyCentre p P := by
        apply integral_mono (hsq.const_mul _) (energyCentre_integrable p hP)
        intro y
        by_cases hy : p.value P y = 0
        · simp [hy]
        · have hI := (profile_support_interval p hy).2
          change fibreEnergy ϑ P (p.left P) * p.value P y ^ 2 ≤
            cellValue c M j (fibreEnergy ϑ P y) * p.value P y ^ 2
          rw [energy_on_profile p hP hI]
          exact mul_le_mul_of_nonneg_right (fibreEnergy_mono ϑ P hI.1) (sq_nonneg _)
  · calc
      energyCentre p P ≤ ∫ y, fibreEnergy ϑ P (p.right P) * p.value P y ^ 2 := by
        apply integral_mono (energyCentre_integrable p hP) (hsq.const_mul _)
        intro y
        by_cases hy : p.value P y = 0
        · simp [hy]
        · have hI := (profile_support_interval p hy).2
          change cellValue c M j (fibreEnergy ϑ P y) * p.value P y ^ 2 ≤
            fibreEnergy ϑ P (p.right P) * p.value P y ^ 2
          rw [energy_on_profile p hP hI]
          exact mul_le_mul_of_nonneg_right (fibreEnergy_mono ϑ P hI.2) (sq_nonneg _)
      _ = _ := by rw [integral_const_mul, hnorm, mul_one]

private theorem energyCentre_width {C : Blocks M} (L : Large x C ϑ j m)
    {P : Space3} {y : ℝ} (h : L.profile.value P y ≠ 0) :
    |cellValue c M j (fibreEnergy ϑ P y) - energyCentre L.profile P| ≤
      c.mass * Real.exp (-(m : ℝ)^2) := by
  have ⟨hP, hI⟩ := profile_support_interval L.profile h
  have hc := energyCentre_interval L.profile hP
  have hlo := fibreEnergy_mono ϑ P hI.1
  have hhi := fibreEnergy_mono ϑ P hI.2
  have hw := L.width P hP
  change fibreEnergy ϑ P (L.profile.right P) / c.mass -
    fibreEnergy ϑ P (L.profile.left P) / c.mass ≤ Real.exp (-(m : ℝ)^2) at hw
  rw [← sub_div, div_le_iff₀ (upperMass_pos c), mul_comm] at hw
  rw [energy_on_profile L.profile hP hI, abs_le]
  exact ⟨by linarith only [hlo, hc.2, hw], by linarith only [hhi, hc.1, hw]⟩

private theorem centre_charge_bb (p : Profile c M ϑ j) :
    IsBoundedBorel (fun q : Four => (energyCentre p q.2 : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp ((energyCentre_measurable p).comp measurable_snd),
    c.mass * M.edge (j+1), fun q => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (energyCentre_bounds p q.2).1]
  exact (energyCentre_bounds p q.2).2

private theorem cartesian_profile_mul (p : Profile c M ϑ j) (s : ShapeField n)
    (a : Space3 → ℂ) (k : Shell n) :
    cartesian c (transportedProfile p (fun P q => a P • s P q)) k =
      a (total (c.hbar • k)).2 • cartesian c (transportedProfile p s) k := by
  funext i
  change transportedProfile p (fun P q => a P • s P q) (c.hbar • k) i /
    (jac c (c.hbar • k) : ℂ) = a (total (c.hbar • k)).2 *
      (transportedProfile p s (c.hbar • k) i / (jac c (c.hbar • k) : ℂ))
  simp only [transportedProfile]
  split_ifs
  · simp only [transport, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (a _), ← Finset.mul_sum]
    ring
  · simp

private theorem centre_preserves_tensor (p : Profile c M ϑ j)
    {shapes : Space3 → Set (Shell n)} {v : x.H.E} (hv : tensorRange x p shapes v) :
    tensorRange x p shapes
      (x.F.charge.bounded (fun q : Four => (energyCentre p q.2 : ℂ)) v) := by
  obtain ⟨hz, s, hs, hw⟩ := hv
  let a (P : Space3) : ℂ := energyCentre p P
  refine ⟨?_, fun P q => a P • s P q, ?_, ?_⟩
  · intro l hl
    filter_upwards [fock_charge_bounded_wave x.F (centre_charge_bb p) v l, hz l hl] with k h₁ h₂
    rw [h₁, h₂]
    simp
  · intro P q h
    change a P • s P q = 0
    rw [hs P q h, smul_zero]
  · filter_upwards [fock_charge_bounded_wave x.F (centre_charge_bb p) v n, hw] with k h₁ h₂
    rw [h₁, h₂, cartesian_profile_mul, freeTotal_eq_total]

private theorem bounded_real_selfAdjoint {H : Hilbert} {Y : Type} [MeasurableSpace Y]
    (S : Spectral H Y) (a : Y → ℝ) (ha : IsBoundedBorel (fun y => (a y : ℂ))) :
    IsSelfAdjoint (S.bounded (fun y => (a y : ℂ))) := by
  change star (S.bounded (fun y => (a y : ℂ))) = _
  rw [ContinuousLinearMap.star_eq_adjoint, boundedAdj S ha]
  congr 1
  funext y
  exact Complex.conj_ofReal _

private theorem profile_pointwise_width {C : Blocks M} (L : Large x C ϑ j m)
    (s : ShapeField (m+4)) (k : Shell (m+4)) (i : Spins (m+4)) :
    let p := freeTotal c.hbar k
    let w := cartesian c (transportedProfile L.profile s) k i
    ‖((cellValue c M j p.1 - energyCentre L.profile p.2 : ℝ) : ℂ) * w‖ ≤
      c.mass * Real.exp (-(m : ℝ)^2) * ‖w‖ := by
  intro p w
  let z : Shell (m+4) := c.hbar • k
  have hP : p = total z := freeTotal_eq_total c k
  by_cases hw : w = 0
  · simp [hw]
  have hz : massShell z := by
    by_contra hn
    exact hw (by simp [w, cartesian, transportedProfile, z, hn])
  have hprof : L.profile.value (total z).2 (logCoordinate ϑ (total z)) ≠ 0 := by
    intro hzero
    exact hw (by simp [w, cartesian, transportedProfile, z, hz, hzero])
  have hf := energyCentre_width L hprof
  have he : fibreEnergy ϑ (total z).2 (logCoordinate ϑ (total z)) = (total z).1 :=
    congrArg Prod.fst (momentumAt_logCoordinate ϑ (total z) (future_total_of_massShell hz))
  rw [he] at hf
  rw [hP, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

private theorem projection_commutator_bound {H : Hilbert} {R A B : Op H}
    (hR : IsSelfAdjoint R) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hBR : Commute R B) {d : ℝ} (h : ‖(A - B) * R‖ ≤ d) :
    ‖A * R - R * A‖ ≤ 2 * d := by
  have hAdj : star ((A - B) * R) = R * (A - B) := by
    rw [star_mul, star_sub, hR.star_eq, hA.star_eq, hB.star_eq]
  have hNorm : ‖R * (A - B)‖ ≤ d := by rwa [← hAdj, norm_star]
  rw [show A * R - R * A = (A - B) * R - R * (A - B) by
    rw [sub_mul, mul_sub, hBR.eq]
    abel]
  linarith only [norm_sub_le ((A - B) * R) (R * (A - B)), h, hNorm]

/-- The exact large reserve commutator, uniform over the incident Fock
space and with the physical units of the installed cell energy. -/
theorem rareReturn_upper_largeReserve_energy_commutator (V : CellReserve.Data x M ϑ) (j m : ℕ) :
    let A := rareReturnUpperCellEnergy x M j
    ‖A * V.Rlarge j m - V.Rlarge j m * A‖ ≤ 2 * c.mass * Real.exp (-(m : ℝ)^2) := by
  intro A
  have hAeq : A = x.F.energy.bounded (fun e => (cellValue c M j e : ℂ)) := by
    change x.F.energy.bounded (fun e => if e ∈ cellEvent c M j then (e : ℂ) else 0) = _
    apply congrArg x.F.energy.bounded
    funext e
    simp only [cellValue]
    split_ifs <;> simp
  let U := V.largeSpace j m
  let : CompleteSpace U := (CellReserve.Data.largeClosed V j m).completeSpace_coe
  let R := U.starProjection
  change ‖A * R - R * A‖ ≤ _
  have hWidth : 0 ≤ c.mass * Real.exp (-(m : ℝ)^2) :=
    mul_nonneg (upperMass_pos c).le (Real.exp_pos _).le
  by_cases h : V.blocks.active j ∧ (V.blocks.d j)^8 < (m : ℝ)
  · let L := V.large j m h.1 h.2
    let B := x.F.charge.bounded (fun q : Four => (energyCentre L.profile q.2 : ℂ))
    have hU : U = L.lane.range := by simp [U, CellReserve.Data.largeSpace, h, L]
    have hR : IsSelfAdjoint R := isSelfAdjoint_starProjection _
    have hA : IsSelfAdjoint A := by
      rw [hAeq]
      exact bounded_real_selfAdjoint x.F.energy (cellValue c M j) (cellValue_bb c M j)
    have hB : IsSelfAdjoint B := bounded_real_selfAdjoint x.F.charge _ (centre_charge_bb L.profile)
    have hComm : Commute R B := by
      apply reserveProjection_commutes hB
      intro v hv
      rw [hU, L.lane.exactRange] at hv ⊢
      exact centre_preserves_tensor L.profile hv
    have hbound : ‖(A - B) * R‖ ≤ c.mass * Real.exp (-(m : ℝ)^2) := by
      apply ContinuousLinearMap.opNorm_le_bound _ hWidth
      intro v
      let w := R v
      have hw : w ∈ U := U.starProjection_apply_mem v
      rw [hU, L.lane.exactRange] at hw
      have hWave : ‖(A - B) w‖ ≤ c.mass * Real.exp (-(m : ℝ)^2) * ‖w‖ := by
        apply norm_le_of_wave_norm_le x hWidth
        intro l i
        have hA' := fock_energy_bounded_wave x.F (cellValue_bb c M j) l w
        rw [← hAeq] at hA'
        have hB' : ∀ᵐ k ∂volume, x.F.wave l (B w) k =
            (energyCentre L.profile (freeTotal c.hbar k).2 : ℂ) • x.F.wave l w k :=
          fock_charge_bounded_wave x.F (centre_charge_bb L.profile) w l
        have hd : x.F.wave l ((A - B) w) =ᵐ[volume]
            x.F.wave l (A w) - x.F.wave l (B w) := fock_wave_sub x.F l _ _
        obtain ⟨hz, s, _, hs⟩ := hw
        by_cases hl : l = m+4
        · subst l
          filter_upwards [hA', hB', hd, hs] with k ha hb hd hs
          rw [hd, Pi.sub_apply, ha, hb, hs]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub]
          exact profile_pointwise_width L s k i
        · filter_upwards [hA', hB', hd, hz l hl] with k ha hb hd hz
          rw [hd, Pi.sub_apply, ha, hb, hz]
          simp
      exact hWave.trans (mul_le_mul_of_nonneg_left
        (U.norm_starProjection_apply_le v) hWidth)
    simpa only [mul_assoc] using projection_commutator_bound hR hA hB hComm hbound
  · have hU : U = ⊥ := by simp [U, CellReserve.Data.largeSpace, h]
    have hR : R = 0 := by
      ext v
      have hv : R v ∈ U := U.starProjection_apply_mem v
      have hv' : R v ∈ (⊥ : Submodule ℂ x.H.E) := hU ▸ hv
      simpa only [Submodule.mem_bot, zero_apply] using hv'
    rw [hR, mul_zero, zero_mul, sub_self, norm_zero, mul_assoc]
    exact mul_nonneg (by norm_num) hWidth


end QG.Scalar.Fields
