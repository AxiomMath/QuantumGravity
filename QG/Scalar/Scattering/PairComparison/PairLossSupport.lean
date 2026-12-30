import QG.Boson.Coordinates
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.Clustering.LiftSupport
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.Collision.Angular.PacketNorm
import QG.Scalar.Scattering.PairComparison.Signed

/-! Support of the actual two-scalar trials and of the first auxiliary lift column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {y : Realized c}

private theorem rescale_scalarBall_support {D a : ℝ} {u : Sector 2} (ha : 0 < a)
    (hu : scalarBall c D u) :
    ∀ᵐ k ∂volume, ∀ i, rescalePacket a u k i ≠ 0 →
      allScalar i ∧ (total k).1 ≤ a * D := by
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
    (inv_ne_zero ha.ne')
  filter_upwards [hs.ae hu.2] with k hk i hi
  have hval : u (a⁻¹ • k) i ≠ 0 := fun h => hi (by simp only [rescalePacket, h, mul_zero])
  obtain ⟨hscalar, henergy⟩ := hk i hval
  have heq : (total k).1 = a * (total (a⁻¹ • k)).1 := by
    have h := total_smul a ha.le (a⁻¹ • k)
    rw [smul_inv_smul₀ ha.ne'] at h
    exact congrArg Prod.fst h
  exact ⟨hscalar, heq.le.trans (mul_le_mul_of_nonneg_left henergy ha.le)⟩

private theorem scalarBall_trial_wave_two_support (q : Packets y) {D a : ℝ} {u : Sector 2}
    (ha : 0 < a) (hu : scalarBall c D u) :
    ∀ᵐ k ∂volume, ∀ i, y.F.wave 2 (q.trial a u) k i ≠ 0 →
      allScalar i ∧ (freeTotal c.hbar k).1 ≤ a * D := by
  have horder := ordered_rescale c a ha u hu.1
  have hperm (σ : Equiv.Perm (Fin 2)) : ∀ᵐ k ∂volume, ∀ i,
      rescalePacket a u (c.hbar • (k ∘ σ)) i ≠ 0 →
        allScalar i ∧ (total (c.hbar • (k ∘ σ))).1 ≤ a * D :=
    (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
        c.quantum.ne').ae (rescale_scalarBall_support ha hu))
  filter_upwards [q.same 2 (rescalePacket a u) horder, ae_all_iff.mpr hperm] with k hk hs i hi
  have hslot : ∃ σ : Equiv.Perm (Fin 2),
      rescalePacket a u (c.hbar • (k ∘ σ)) (i ∘ σ) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hi
    change y.F.wave 2 (q.inject 2 (rescalePacket a u)) k i = 0
    rw [hk]
    simp only [symmetrize, cartesian, hn, zero_div, Finset.sum_const_zero]
  obtain ⟨σ, hσ⟩ := hslot
  obtain ⟨hscalar, hE⟩ := hs σ (i ∘ σ) hσ
  constructor
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hscalar (σ.symm j)
  · rw [freeTotal_eq_total]
    have heq : total (c.hbar • (k ∘ σ)) = total (c.hbar • k) :=
      Equiv.sum_comp σ (fun j => nullVec (c.hbar • k j))
    simpa only [heq] using hE

/-- The actual trial has the scaled energy support and unchanged norm. Its only
occupation is two, with almost-everywhere scalar spin support. -/
theorem scalarBall_trial_support (q : Packets y) {D a : ℝ} {u : Sector 2}
    (ha : 0 < a) (hu : scalarBall c D u) :
    boundedEnergy y (a * D) (q.trial a u) ∧ finiteCount y 2 (q.trial a u) ∧
      ‖q.trial a u‖ = ‖q.inject 2 u‖ ∧
      (∀ᵐ k ∂volume, ∀ i, ¬ allScalar i → y.F.wave 2 (q.trial a u) k i = 0) ∧
      ∀ n ≠ 2, y.F.wave n (q.trial a u) =ᵐ[volume] 0 := by
  have horder := ordered_rescale c a ha u hu.1
  have htwo := scalarBall_trial_wave_two_support q ha hu
  have hother (n : ℕ) (hn : n ≠ 2) : y.F.wave n (q.trial a u) =ᵐ[volume] 0 :=
    q.others 2 (rescalePacket a u) horder n hn.symm
  refine ⟨(boundedEnergy_iff (a * D) _).mpr ?_, inject_finiteCount q horder,
    inject_rescale q a ha hu.1, ?_, hother⟩
  · intro n
    by_cases hn : n = 2
    · subst n
      filter_upwards [htwo] with k hk hE
      exact funext fun i => by
        by_contra hi
        exact (not_le_of_gt hE) (hk i hi).2
    · exact (hother n hn).mono fun _ hk _ => hk
  · filter_upwards [htwo] with k hk i hi
    by_contra hval
    exact hi (hk i hval).1

private def tensorPart {n : ℕ} (f : Sector n) : Sector n :=
  fun k i => if ∀ j, i j ≠ sc then f k i else 0

private theorem tensor_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Spins n) :
    (∀ j, (i ∘ σ) j ≠ sc) ↔ ∀ j, i j ≠ sc := by
  constructor
  · intro h j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j)
  · exact fun h j => h (σ j)

private theorem tensorPart_valid {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    SymmetricSector (tensorPart f) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · by_cases hi : ∀ j, i j ≠ sc
    · simpa only [tensorPart, ite_eq_left hi] using hf.1 i
    · simp only [tensorPart, ite_eq_right hi]
      exact MemLp.zero'
  · filter_upwards [hf.2.1 σ] with k hk i
    simp only [tensorPart, tensor_perm_iff, hk i]
  · filter_upwards [hf.2.2] with k hk i j
    have hupdate (b d : Axis) :
        (∀ l, Function.update i j (tt b d) l ≠ sc) ↔ ∀ l ≠ j, i l ≠ sc := by
      constructor
      · intro h l hl
        simpa only [Function.update_of_ne hl] using h l
      · intro h l
        by_cases hl : l = j
        · subst l
          simp [tt, sc]
        · simpa only [Function.update_of_ne hl] using h l hl
    by_cases hi : ∀ l ≠ j, i l ≠ sc
    · simpa only [Screen, tensorPart, hupdate, ite_eq_left hi] using hk i j
    · simp [Screen, tensorPart, hupdate, hi]

private theorem symmetrize_ae_eq {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    symmetrize f =ᵐ[volume] f := by
  filter_upwards [ae_all_iff.mpr hf.2.1] with k hk
  funext i
  simp only [symmetrize, hk, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

private theorem symmetrize_ae_congr {n : ℕ} {f g : Sector n} (h : f =ᵐ[volume] g) :
    symmetrize f =ᵐ[volume] symmetrize g := by
  have hp (σ : Equiv.Perm (Fin n)) : ∀ᵐ k ∂volume, f (k ∘ σ) = g (k ∘ σ) :=
    (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hp] with k hk
  funext i
  simp only [symmetrize, hk]

private theorem marked_false_tensor_zero (A : CollisionData) (p : Shell 2) (q : Shell 3)
    (i : Spins 2) (j : Spins 3) (hj : ∀ a, j a ≠ sc) :
    marked A c false p q i j = 0 := by
  rw [marked_false]
  apply Finset.sum_eq_zero
  intro a _
  have hother : ¬ (∀ b ≠ a, j b = sc) := by
    intro h
    by_cases ha : a = 0
    · exact hj 1 (h 1 (by simpa only [ha] using (by decide : (1 : Fin 3) ≠ 0)))
    · exact hj 0 (h 0 (Ne.symm ha))
  cases j a <;> simp [hother]

private theorem trial_tensor_test_lift_zero (q : Packets y) (A : CollisionData)
    {u : Sector 2} {f : Sector 3} (hu : Ordered (cartesian c u))
    (hf : Ordered (cartesian c (invariant c (tensorPart f)))) :
    liftElement q (prescribedBlock A c false) 3 (q.inject 2 u)
      (q.inject 3 (invariant c (tensorPart f))) = 0 := by
  rw [liftElement_inject q _ 3 (r := 2) (s := 3) (by omega) le_rfl hu hf,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · change lifted q (prescribedBlock A c false) 2 3 0 _ _ = 0
    rw [lifted_no_spectators q _ le_rfl (by omega) hu hf]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun z => ?_
    unfold contraction
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : ∀ b, j b ≠ sc
    · have hm : prescribedBlock A c false 2 3 z.1 z.2 i j = 0 := by
        rw [prescribed_false]
        exact marked_false_tensor_zero A z.1 z.2 i j hj
      simp only [hm, mul_zero, zero_mul]
    · have hz : symmetrize (invariant c (tensorPart f)) z.2 j = 0 := by
        simp only [symmetrize, invariant, tensorPart, tensor_perm_iff, ite_eq_right hj,
          mul_zero, Finset.sum_const_zero, zero_div]
      simp only [hz, map_zero, zero_mul]
  · intro n hn hne
    have hh := Finset.mem_range.mp hn
    exact ite_eq_right (by omega : ¬ (2 ≤ 2 - n ∧ 2 ≤ 3 - n))

/-- The first image under the auxiliary generator has no all-tensor
three-particle coefficient. -/
theorem trial_pairLift_wave_three_tensor_zero {q : Packets y} {A : CollisionData}
    (g : GeneratorLaw q A false)
    {D a : ℝ} {u : Sector 2} (ha : 0 < a) (hu : scalarBall c D u)
    {w : y.H.E} (hw : Graph y.K.operator (q.trial a u) w) :
    ∀ᵐ k ∂volume, ∀ i : Spins 3, (∀ j, i j ≠ sc) → y.F.wave 3 w k i = 0 := by
  obtain ⟨hE, hN, _, _, _⟩ := scalarBall_trial_support q ha hu
  have hwE : boundedEnergy y (a * D) w := by
    have hcut := generator_charge g (measurable_fst (t := Iic (a * D)) measurableSet_Iic) hw
    have he := y.F.totalEnergy (Iic (a * D)) measurableSet_Iic
    rw [← he, hE] at hcut
    obtain ⟨h₁, e₁⟩ := hw
    obtain ⟨h₂, e₂⟩ := hcut
    exact e₂.symm.trans e₁
  let f := tensorPart (y.F.wave 3 w)
  let v := q.inject 3 (invariant c f)
  have hvalid : SymmetricSector f := tensorPart_valid (y.F.valid 3 w)
  have he := ae_cartesian_invariant c f
  have hvO : Ordered (cartesian c (invariant c f)) := by
    refine ⟨fun i => MemLp.ae_eq (he.symm.mono fun _ h => congrFun h i) (hvalid.1 i), ?_⟩
    filter_upwards [he, hvalid.2.2] with k hk hscreen
    rwa [hk]
  have hv3 : y.F.wave 3 v =ᵐ[volume] f :=
    (q.same 3 _ hvO).trans ((symmetrize_ae_congr he).trans (symmetrize_ae_eq hvalid))
  have hvE : boundedEnergy y (a * D) v := (boundedEnergy_iff (a * D) _).2 fun n => by
    by_cases hn : n = 3
    · subst n
      filter_upwards [hv3, (boundedEnergy_iff (a * D) w).1 hwE 3] with k hk hwk hhigh
      rw [hk]
      funext i
      simp only [f, tensorPart, hwk hhigh, Pi.zero_apply, ite_self]
    · exact (q.others 3 _ hvO n (Ne.symm hn)).mono fun _ hk _ => hk
  have hvN : finiteCount y 3 v := inject_finiteCount q hvO
  have hN' : finiteCount y 3 (q.trial a u) := (finiteCount_iff 3 _).2 fun n hn =>
    (finiteCount_iff 2 _).1 hN n (by omega)
  have hentry : ⟪v, w⟫_ℂ = 0 := (g.2.1 3 (a * D) _ _ _ hE hvE hN' hvN hw).trans
    (trial_tensor_test_lift_zero q A (ordered_rescale c a ha u hu.1) hvO)
  have hinner (s : y.H.E) : ⟪v, s⟫_ℂ = sectorInner f (y.F.wave 3 s) := by
    rw [← (y.F.inner v s).tsum_eq, tsum_eq_single 3]
    · exact Boson.sectorInner_congr hv3 EventuallyEq.rfl
    · intro n hn
      rw [Boson.sectorInner_congr (q.others 3 _ hvO n hn.symm) EventuallyEq.rfl]
      simp [sectorInner]
  have heq : sectorInner f (y.F.wave 3 w) = sectorInner f f := by
    apply integral_congr_ae
    refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ∀ j, i j ≠ sc <;> simp [f, tensorPart, hi]
  have hvzero : v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (by
    rw [hinner, Boson.sectorInner_congr EventuallyEq.rfl hv3, ← heq, ← hinner, hentry])
  let S : Boson.Sectors y.H := ⟨y.F.wave, y.F.valid, y.F.inner, y.F.full⟩
  have hzero : y.F.wave 3 (0 : y.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul] using S.wave_smul 3 (0 : ℂ) (0 : y.H.E)
  rw [hvzero] at hv3
  filter_upwards [hv3.symm.trans hzero] with k hk i hi
  simpa only [f, tensorPart, ite_eq_left hi, Pi.zero_apply] using congrFun hk i

end QG.Scalar.Scattering
