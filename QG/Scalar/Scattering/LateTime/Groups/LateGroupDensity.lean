import QG.Scalar.Scattering.LateTime.Groups.LateGroupVelocity
import QG.Scalar.Scattering.Shifts.LateSpatialSoft
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand

/-! Local estimates for reconstructed active shells and their density ratio. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lateGroupVelocity_input lateGroupVelocity_total lateGroupVelocity_mass_floor
  lateGroupVelocity_scaled_mass_floor lateGroupVelocity_discriminant_floor
  lateGroup_four_future_mass from QG.Scalar.Scattering.LateTime.Groups.LateGroupVelocity

variable {m : ℕ} {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X}

private theorem lateGroupDensity_shell {f : ℝ → X → Shell m}
    (h : ∀ i, LateLocal S (fun ε z => f ε z i)) : LateLocal S f := by
  obtain ⟨n, hn⟩ := late_local_uniform h
  refine ⟨n, ?_⟩
  filter_upwards [hn n le_rfl, Ioc_mem_nhdsGT one_pos] with ε hε he x hx y hy
  have hT : 0 ≤ (ε^n)⁻¹ := inv_nonneg.mpr (pow_nonneg he.1.le _)
  exact ⟨(pi_norm_le_iff_of_nonneg hT).2 (fun i => (hε i x hx y hy).left),
    (pi_norm_le_iff_of_nonneg hT).2 (fun i => (hε i x hx y hy).right),
    (pi_norm_le_iff_of_nonneg (mul_nonneg hT (norm_nonneg _))).2
      (fun i => (hε i x hx y hy).diff)⟩

theorem LateLocal.group_move (c : Constants) (m n : ℕ) :
    LateLocal (lateGroupRegion c m n) (fun _ z => lateGroupMove c z.1 z.2.2) := by
  let S := lateGroupRegion c m n
  let P := fun z : ℝ × Shell n × Shell m => total (c.hbar • z.2.2)
  let P' := fun z : ℝ × Shell n × Shell m => lateGroupFour z.1 (P z)
  have hP := lateGroupVelocity_total c m n
  have hM := hP.mass (lateGroupVelocity_mass_floor c m n)
  have hm := (lateGroupVelocity_input c m n).fst.mul hM
  have hp' := LateLocal.group_four c m n
  have he' : LateFloor S (fun _ z => (P' z).1) :=
    (lateGroupVelocity_discriminant_floor c m n).sqrt
  have hm' : LateFloor S (fun _ z => invariantMass (P' z)) := by
    obtain ⟨d, hd⟩ := lateGroupVelocity_scaled_mass_floor c m n
    refine ⟨d, ?_⟩
    filter_upwards [hd, Ioc_mem_nhdsGT one_pos] with ε hε he z hz
    have ha : 0 < z.1 := (Real.exp_pos _).trans_le hz.1.1
    have hP₀ : P z ∈ futureCone := hz.2.2.1.future he.1
    change ε^d ≤ invariantMass (lateGroupFour z.1 (P z))
    rw [(lateGroup_four_future_mass ha hP₀).2]
    exact hε z hz
  apply lateGroupDensity_shell
  intro i
  have hLeg := hp'.boost he' hm' (hm.smul (LateLocal.group_shape c m n i).null)
  exact (LateLocal.const c.hbar⁻¹).smul hLeg.snd

omit [NormedAddCommGroup X] in
private theorem lateGroupDensity_energy_floor (c : Constants) {f : ℝ → X → Shell m}
    (h : ∀ ε, ∀ z ∈ S ε, LateLabRegion ε 1 (c.hbar • f ε z)) :
    LateFloor S (fun ε z => (total (c.hbar • f ε z)).1) := by
  refine ⟨1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε he z hz
  rw [pow_one]
  exact (h ε z hz).mass.trans (mass_le_lab_energy _ ((h ε z hz).future he.1))

private theorem lateGroupDensity_jac (c : Constants) {f : ℝ → X → Shell m}
    (hf : LateLocal S f) (hfloor : ∀ i, LateFloor S (fun ε z => ‖f ε z i‖)) :
    LateLocal S (fun ε z => jac c (f ε z)) ∧ LateFloor S (fun ε z => jac c (f ε z)) := by
  let K : ℝ := (2 * Real.pi)^3 * 2
  have hK : 0 < K := by dsimp only [K]; positivity [Real.pi_pos]
  have hbar : 0 < c.hbar^3 := pow_pos c.quantum _
  have hrad (i : Fin m) : LateFloor S (fun ε z => K * ‖f ε z i‖ / c.hbar^3) :=
    ((LateFloor.const hK).mul (hfloor i)).div_const hbar
  exact ⟨LateLocal.prod Finset.univ (fun i =>
      (((LateLocal.const K).mul (hf.leg i).norm).div_const (c.hbar^3)).sqrt (hrad i)),
    LateFloor.prod Finset.univ (fun i => (hrad i).sqrt)⟩

private theorem lateGroupDensity_bounds (c : Constants) {f : ℝ → X → Shell m}
    (hf : LateLocal S f) (hr : ∀ ε, ∀ z ∈ S ε, LateLabRegion ε 1 (c.hbar • f ε z)) :
    LateLocal S (fun ε z => lateGroupDensity c (f ε z)) ∧
      LateFloor S (fun ε z => lateGroupDensity c (f ε z)) := by
  let q := fun ε z => c.hbar • f ε z
  let M := fun ε z => invariantMass (total (q ε z))
  let E := fun ε z => (total (q ε z)).1
  let K : ℝ := (2 * Real.pi)^4
  have hK : 0 < K := by dsimp only [K]; positivity [Real.pi_pos]
  have hq : LateLocal S q := (LateLocal.const c.hbar).smul hf
  have hM₀ : LateFloor S M := LateFloor.parameter.mono fun ε z hz => (hr ε z hz).mass
  have hE₀ : LateFloor S E := lateGroupDensity_energy_floor c hr
  have hM := hq.total_momenta.mass hM₀
  have hE := hq.total_momenta.fst
  have hDen := (LateLocal.const K).mul hE
  have hDen₀ := (LateFloor.const hK).mul hE₀
  have hRad := (hM.pow 2).div hDen hDen₀
  have hRad₀ := (hM₀.pow 2).div hDen₀ hDen
  obtain ⟨hJac, hJac₀⟩ := lateGroupDensity_jac c hq (fun i =>
    LateFloor.parameter.mono fun ε z hz => (hr ε z hz).leg i)
  exact ⟨((hM.pow (m-2)).mul (hRad.sqrt hRad₀)).mul hJac,
    ((hM₀.pow (m-2)).mul hRad₀.sqrt).mul hJac₀⟩

theorem LateLocal.group_density (c : Constants) {f : ℝ → X → Shell m}
    (hf : LateLocal S f) (hr : ∀ ε, ∀ z ∈ S ε, LateLabRegion ε 1 (c.hbar • f ε z)) :
    LateLocal S (fun ε z => lateGroupDensity c (f ε z)) :=
  (lateGroupDensity_bounds c hf hr).1

theorem LateFloor.group_density (c : Constants) {f : ℝ → X → Shell m}
    (hf : LateLocal S f) (hr : ∀ ε, ∀ z ∈ S ε, LateLabRegion ε 1 (c.hbar • f ε z)) :
    LateFloor S (fun ε z => lateGroupDensity c (f ε z)) :=
  (lateGroupDensity_bounds c hf hr).2

theorem LateLocal.group_ratio (c : Constants) (m n : ℕ) :
    LateLocal (lateGroupRegion c m n) (fun _ z => lateGroupRatio c z.1 z.2.2) := by
  obtain ⟨hOrig, hFloor⟩ := lateGroupDensity_bounds c (lateGroupVelocity_input c m n).snd.snd
    (fun _ _ hz => hz.2.2.1)
  have hMoved := LateLocal.group_density c (LateLocal.group_move c m n) (fun _ _ hz => hz.2.2.2)
  exact hMoved.div hOrig hFloor

end QG.Scalar.Scattering
