import QG.Scalar.Scattering.LateTime.Groups.LateGroupMove

/-! Divided active-leg motion with polynomial secants at unit mass ratio. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def lateGroupVelocity (c : Constants) (a : ℝ) {m : ℕ} (p : Shell m) (i : Fin m) : Space3 :=
  let q := c.hbar • p
  let P := total q
  let M := invariantMass P
  let E := P.1
  let E' := (lateGroupFour a P).1
  let v := P.2
  let x := restShape q i
  c.hbar⁻¹ • (M • x -
    (⟪v,x⟫_ℝ * ((a+1)*M^2/(E'+E)+M) / ((E'+a*M)*(E+M))) • v)

private theorem lateGroup_shell_explicit {m : ℕ} (q : Shell m) (P : Four)
    (hP : P ∈ futureCone) (i : Fin m) :
    shellAt q (invariantMass P) P i =
      invariantMass P • q i +
        (‖q i‖ + ⟪P.2,q i⟫_ℝ / (P.1 + invariantMass P)) • P.2 := by
  let M := invariantMass P
  have hM : 0 < M := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg P.2).trans_lt hP
  simp only [shellAt, boostTo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, nullVec,
    real_inner_smul_right]
  change M • q i + ((M*‖q i‖ + M*⟪P.2,q i⟫_ℝ/(P.1+M))/M) • P.2 =
    M • q i + (‖q i‖ + ⟪P.2,q i⟫_ℝ/(P.1+M)) • P.2
  congr 2
  field_simp [hM.ne', (add_pos hE hM).ne']

private theorem lateGroup_four_future_mass {a : ℝ} (ha : 0 < a) {P : Four}
    (hP : P ∈ futureCone) :
    lateGroupFour a P ∈ futureCone ∧ invariantMass (lateGroupFour a P) = a * invariantMass P := by
  let M := invariantMass P
  have hM : 0 < a*M := mul_pos ha (invariantMass_pos_of_future P hP)
  have hE : (lateGroupFour a P).1^2 = ‖P.2‖^2 + (a*M)^2 := Real.sq_sqrt (by positivity)
  have hf : lateGroupFour a P ∈ futureCone := by
    change ‖P.2‖ < (lateGroupFour a P).1
    have hE₀ : 0 ≤ (lateGroupFour a P).1 := Real.sqrt_nonneg _
    apply (sq_lt_sq₀ (norm_nonneg _) hE₀).mp
    rw [hE]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hM)
  refine ⟨hf, (sq_eq_sq₀ (invariantMass_pos_of_future _ hf).le hM.le).mp ?_⟩
  rw [invariantMass_sq_of_future _ hf, hE]
  change ‖P.2‖^2 + (a*M)^2 - ‖P.2‖^2 = _
  ring

theorem late_group_move_velocity (c : Constants) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (p : Shell m) (hp : total (c.hbar • p) ∈ futureCone) (i : Fin m) :
    lateGroupMove c a p i - p i = (a-1) • lateGroupVelocity c a p i := by
  let q := c.hbar • p
  let P := total q
  let M := invariantMass P
  let E := P.1
  let P' := lateGroupFour a P
  let E' := P'.1
  let v := P.2
  let x := restShape q i
  let B := ⟪v,x⟫_ℝ
  let D := B * ((a+1)*M^2/(E'+E)+M) / ((E'+a*M)*(E+M))
  obtain ⟨hP', hM'⟩ := lateGroup_four_future_mass ha hp
  have hM : 0 < M := invariantMass_pos_of_future P hp
  have hE : 0 < E := (norm_nonneg v).trans_lt hp
  have hE' : 0 < E' := (norm_nonneg v).trans_lt hP'
  have hDen₁ : 0 < E'+a*M := add_pos hE' (mul_pos ha hM)
  have hDen₂ : 0 < E+M := add_pos hE hM
  have hDen₃ : 0 < E'+E := add_pos hE' hE
  have hEsq : M^2 = E^2 - ‖v‖^2 := invariantMass_sq_of_future P hp
  have hE'sq : E'^2 = ‖v‖^2 + (a*M)^2 := Real.sq_sqrt (by positivity)
  have hDiff : E'-E = (a-1) * ((a+1)*M^2/(E'+E)) := by
    rw [← mul_div_assoc, eq_div_iff hDen₃.ne']
    nlinarith only [hEsq, hE'sq]
  have hDenDiff : E'+a*M-(E+M) = (a-1)*((a+1)*M^2/(E'+E)+M) := by
    linarith only [hDiff]
  have hRatio : (‖x‖ + B/(E'+a*M)) - (‖x‖ + B/(E+M)) = -((a-1)*D) := by
    calc
      _ = -(B*(E'+a*M-(E+M))/((E'+a*M)*(E+M))) := by
        field_simp [hDen₁.ne', hDen₂.ne']
        ring
      _ = _ := by rw [hDenDiff]; dsimp only [D]; ring
  have hOld : p i = c.hbar⁻¹ • (M • x + (‖x‖ + B/(E+M)) • v) := calc
    _ = c.hbar⁻¹ • shellAt (restShape q) M P i := by
      rw [shellAt_restShape q hp]
      change p i = c.hbar⁻¹ • (c.hbar • p i)
      rw [inv_smul_smul₀ c.quantum.ne']
    _ = _ := congrArg (fun w : Space3 => c.hbar⁻¹ • w)
      (lateGroup_shell_explicit (restShape q) P hp i)
  have hNew : lateGroupMove c a p i = c.hbar⁻¹ • ((a*M) • x + (‖x‖ + B/(E'+a*M)) • v) := by
    have hh := lateGroup_shell_explicit (restShape q) P' hP' i
    change invariantMass P' = a*M at hM'
    rw [hM'] at hh
    exact congrArg (fun w : Space3 => c.hbar⁻¹ • w) hh
  rw [hNew, hOld, ← smul_sub, add_sub_add_comm, ← sub_smul, ← sub_smul, hRatio, neg_smul,
    ← sub_eq_add_neg, show a*M-M = (a-1)*M by ring, ← smul_smul, ← smul_smul, ← smul_sub,
    smul_comm c.hbar⁻¹ (a-1)]
  rfl

private theorem lateGroupVelocity_input (c : Constants) (m n : ℕ) :
    LateLocal (lateGroupRegion c m n) (fun _ z => z) := by
  apply LateLocal.input (M := max (Real.exp 1) (max 1 c.hbar⁻¹))
  intro ε z hz
  obtain ⟨ha, hz₁, hp, _⟩ := hz
  rw [Prod.norm_def, Prod.norm_def]
  have ha₁ : ‖z.1‖ ≤ Real.exp 1 :=
    (Real.norm_of_nonneg ((Real.exp_pos _).le.trans ha.1)).trans_le ha.2
  have hc : 0 ≤ c.hbar⁻¹ := inv_nonneg.mpr c.quantum.le
  have htot : (∑ i, ‖(c.hbar • z.2.2 : Shell m) i‖) ≤ 1 := by
    simpa only [total, Prod.fst_sum, nullVec] using hp.energy
  have hz₂ : ‖z.2.2‖ ≤ c.hbar⁻¹ := (pi_norm_le_iff_of_nonneg hc).2 fun i => by
    have hleg := (Finset.single_le_sum
      (fun j _ => norm_nonneg ((c.hbar • z.2.2 : Shell m) j)) (Finset.mem_univ i)).trans htot
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.quantum.le] at hleg
    rw [← one_div, le_div_iff₀' c.quantum]
    exact hleg
  exact max_le (ha₁.trans (le_max_left _ _))
    ((max_le (hz₁.trans (le_max_left _ _)) (hz₂.trans (le_max_right _ _))).trans (le_max_right _ _))

private theorem lateGroupVelocity_total (c : Constants) (m n : ℕ) :
    LateLocal (lateGroupRegion c m n) (fun _ z => total (c.hbar • z.2.2)) :=
  ((LateLocal.const c.hbar).smul (lateGroupVelocity_input c m n).snd.snd).total_momenta

private theorem lateGroupVelocity_mass_floor (c : Constants) (m n : ℕ) :
    LateFloor (lateGroupRegion c m n) (fun _ z => invariantMass (total (c.hbar • z.2.2))) :=
  LateFloor.parameter.mono fun _ _ hz => hz.2.2.1.mass

private theorem lateGroupVelocity_energy_floor (c : Constants) (m n : ℕ) :
    LateFloor (lateGroupRegion c m n) (fun _ z => (total (c.hbar • z.2.2)).1) := by
  refine ⟨1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε he z hz
  let P := total (c.hbar • z.2.2)
  have hP : P ∈ futureCone := hz.2.2.1.future he.1
  have hM : 0 < invariantMass P := invariantMass_pos_of_future P hP
  have hE : 0 ≤ P.1 := (norm_nonneg P.2).trans hP.le
  have hME : invariantMass P ≤ P.1 := (sq_le_sq₀ hM.le hE).mp (by
    rw [invariantMass_sq_of_future P hP]
    exact sub_le_self _ (sq_nonneg _))
  rw [pow_one]
  exact hz.2.2.1.mass.trans hME

private theorem lateGroupVelocity_scaled_mass_floor (c : Constants) (m n : ℕ) :
    LateFloor (lateGroupRegion c m n)
      (fun _ z => z.1 * invariantMass (total (c.hbar • z.2.2))) :=
  ((LateFloor.const (Real.exp_pos (-1))).mono fun _ _ hz => hz.1.1).mul
    (lateGroupVelocity_mass_floor c m n)

private theorem lateGroupVelocity_discriminant_floor (c : Constants) (m n : ℕ) :
    LateFloor (lateGroupRegion c m n) (fun _ z => ‖(total (c.hbar • z.2.2)).2‖^2 +
      (z.1 * invariantMass (total (c.hbar • z.2.2)))^2) :=
  ((lateGroupVelocity_scaled_mass_floor c m n).pow 2).mono
    fun _ _ _ => le_add_of_nonneg_left (sq_nonneg _)

theorem LateLocal.group_four (c : Constants) (m n : ℕ) :
    LateLocal (lateGroupRegion c m n) (fun _ z => lateGroupFour z.1 (total (c.hbar • z.2.2))) := by
  have hP := lateGroupVelocity_total c m n
  have hM := hP.mass (lateGroupVelocity_mass_floor c m n)
  have ha := (lateGroupVelocity_input c m n).fst
  exact (((hP.snd.norm.pow 2).add ((ha.mul hM).pow 2)).sqrt
    (lateGroupVelocity_discriminant_floor c m n)).pair hP.snd

theorem LateLocal.group_shape (c : Constants) (m n : ℕ) (i : Fin m) :
    LateLocal (lateGroupRegion c m n) (fun _ z => restShape (c.hbar • z.2.2) i) := by
  have hq := (LateLocal.const c.hbar).smul (lateGroupVelocity_input c m n).snd.snd
  have hP := hq.total_momenta
  have hf := lateGroupVelocity_mass_floor c m n
  have hRest := hP.rest_frame (lateGroupVelocity_energy_floor c m n) hf (hq.leg i).null
  exact ((hP.mass hf).inv hf).smul hRest.snd

theorem LateLocal.group_velocity (c : Constants) (m n : ℕ) (i : Fin m) :
    LateLocal (lateGroupRegion c m n) (fun _ z => lateGroupVelocity c z.1 z.2.2 i) := by
  let S := lateGroupRegion c m n
  let P := fun z : ℝ × Shell n × Shell m => total (c.hbar • z.2.2)
  let M := fun z => invariantMass (P z)
  let E := fun z => (P z).1
  let E' := fun z => (lateGroupFour z.1 (P z)).1
  have hP := lateGroupVelocity_total c m n
  have hM := hP.mass (lateGroupVelocity_mass_floor c m n)
  have hE := hP.fst
  have hE' := (LateLocal.group_four c m n).fst
  have hEf := lateGroupVelocity_energy_floor c m n
  have hE'f : LateFloor S (fun _ z => E' z) :=
    (lateGroupVelocity_discriminant_floor c m n).sqrt
  have hSum : LateFloor S (fun _ z => E' z + E z) :=
    hE'f.mono fun _ _ _ => le_add_of_nonneg_right (by
      simp only [E, P, total, Prod.fst_sum, nullVec]
      positivity)
  have ha := (lateGroupVelocity_input c m n).fst
  have hA : LateFloor S (fun _ z => E' z + z.1 * M z) :=
    hE'f.mono fun _ _ hz => le_add_of_nonneg_right
      (mul_nonneg ((Real.exp_pos (-1)).le.trans hz.1.1) (Real.sqrt_nonneg _))
  have hB : LateFloor S (fun _ z => E z + M z) :=
    hEf.mono fun _ _ _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hx := LateLocal.group_shape c m n i
  have hv := hP.snd
  have hNumer := (((ha.add (LateLocal.const 1)).mul (hM.pow 2)).div (hE'.add hE) hSum).add hM
  have hDen := (hE'.add (ha.mul hM)).mul (hE.add hM)
  have hCoef := ((hv.inner hx).mul hNumer).div hDen (hA.mul hB)
  exact (LateLocal.const c.hbar⁻¹).smul ((hM.smul hx).sub (hCoef.smul hv))

end QG.Scalar.Scattering
