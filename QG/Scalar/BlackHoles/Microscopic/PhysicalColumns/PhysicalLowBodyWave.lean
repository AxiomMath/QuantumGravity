import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyModes
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCenteredFrequency

/-! The normalized two-band TT columns, in the original symmetric Fock
representation. -/

noncomputable section

open MeasureTheory Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Boson QG.Scalar.Scattering QG.Scalar.Binding
open scoped Classical ContDiff ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalLowBodyWave

open PhysicalLowBodyModes
open private swapTwo from QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections
open private sectorInner_finset_sum_left sectorInner_finset_sum_right
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCenteredFrequency
open private sectorInner_add_left_of_memLp from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

variable {c : Constants} (H : Harmonics) (s : IdleLaw.Setting)

private def lower (j : ℕ) (m : Fin 5) : Amp := modeIn (reserve H) c s false j m
private def upper (m : Fin 5) : Amp := modeIn (reserve H) c s true 0 m

private def legs (j : ℕ) (m : Fin 5) (flip : Bool) : Fin 2 → Amp :=
  if flip then ![upper (c := c) H s m, lower (c := c) H s j m]
  else ![lower (c := c) H s j m, upper (c := c) H s m]

private theorem legs_valid (j : ℕ) (m : Fin 5) (flip : Bool) (i : Fin 2) :
    Amplitude (legs (c := c) H s j m flip i) := by
  cases flip <;> fin_cases i <;> exact modeIn_valid _ _ _ _ _ _

private def orderedWave (j : ℕ) (flip : Bool) : Sector 2 :=
  ∑ m : Fin 5, productSector (legs (c := c) H s j m flip)

private theorem ordered_valid (j : ℕ) (flip : Bool) :
    Ordered (orderedWave (c := c) H s j flip) := by
  constructor
  · intro σ
    simpa only [orderedWave, Finset.sum_apply] using
      (memLp_finsetSum Finset.univ fun m _ => product_mem (legs_valid (c := c) H s j m flip) σ)
  filter_upwards [ae_all_iff.mpr fun m : Fin 5 =>
    product_screen (legs_valid (c := c) H s j m flip)] with k hk σ i
  let v (m : Fin 5) (b : Component) :=
    productSector (legs (c := c) H s j m flip) k (Function.update σ i b)
  have hs : Screen (k i) (∑ m : Fin 5, v m) :=
    Finset.sum_induction v (Screen (k i)) (fun _ _ => screen_add)
      (screen_zero _) (fun m _ => hk m σ i)
  convert hs using 1
  funext b
  simp only [orderedWave, v, Finset.sum_apply]

private theorem half_symmetrized (j : ℕ) :
    symmetrize (orderedWave (c := c) H s j false) =
      (2 : ℂ)⁻¹ • (orderedWave (c := c) H s j false + orderedWave (c := c) H s j true) := by
  funext k σ
  rw [symmetrize_two_slots]
  change (_ + orderedWave (c := c) H s j false (k ∘ Equiv.swap 0 1) (σ ∘ Equiv.swap 0 1)) / 2 = _
  have hflip : orderedWave (c := c) H s j false
      (k ∘ Equiv.swap 0 1) (σ ∘ Equiv.swap 0 1) = orderedWave (c := c) H s j true k σ := by
    simp only [orderedWave, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp [productSector, legs, Fin.prod_univ_two, mul_comm]
  rw [hflip]
  simp [div_eq_mul_inv, mul_comm]

private theorem ordered_inner (j i : ℕ) (flip : Bool) :
    sectorInner (orderedWave (c := c) H s j flip) (orderedWave (c := c) H s i false) =
      if flip then 0 else if j = i then 5 else 0 := by
  have hp (k : ℕ) (e : Bool) (m : Fin 5) :=
    product_mem (legs_valid (c := c) H s k m e)
  change sectorInner (∑ m, productSector (legs (c := c) H s j m flip))
    (orderedWave (c := c) H s i false) = _
  rw [sectorInner_finset_sum_left Finset.univ _ _
    (fun m _ => hp j flip m) (ordered_valid (c := c) H s i false).1]
  unfold orderedWave
  simp_rw [sectorInner_finset_sum_right _ _ _ (hp j flip _) (fun m _ => hp i false m), product_inner]
  cases flip
  · simp only [legs, Bool.false_eq_true, ite_false, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, lower, upper, modeIn_pair_same, true_and]
    by_cases h : j = i
    · subst i
      have h5 : (∑ m : Fin 5, ∑ l : Fin 5, (if m = l then (1 : ℂ) else 0)) = 5 := by
        norm_num [Fin.sum_univ_succ]
      rw [ite_eq_left rfl, ← h5]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by
        by_cases h : m = l <;> simp [h]
    · simp [h]
  · simp only [legs, Bool.false_eq_true, ite_false, ite_true, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, lower, upper,
      modeIn_pair_cross, mul_zero, Finset.sum_const_zero]

/-- The common scalar normalization and the full two-particle coefficient. -/
def packet (j : ℕ) : Sector 2 :=
  (Real.sqrt (2/5) : ℂ) • symmetrize (orderedWave (c := c) H s j false)

theorem packet_real (j : ℕ) (k : Shell 2) (σ : Spins 2) :
    conj (packet (c := c) H s j k σ) = packet (c := c) H s j k σ := by
  simp only [packet, half_symmetrized]
  simp [orderedWave, productSector, Fin.prod_univ_two, legs, lower, upper, modeIn_real, map_ofNat]

private theorem packet_valid (j : ℕ) : SymmetricSector (packet (c := c) H s j) := by
  have h := ordered_symmetrize (ordered_valid (c := c) H s j false)
  let z : ℂ := Real.sqrt (2/5)
  refine ⟨fun σ => (h.1 σ).const_smul z, fun π => ?_, ?_⟩
  · filter_upwards [h.2.1 π] with k hk σ
    exact congrArg (z * ·) (hk σ)
  · filter_upwards [h.2.2] with k hk σ i
    exact screen_smul z (hk σ i)

private theorem packet_inner (j i : ℕ) :
    sectorInner (packet (c := c) H s j) (packet (c := c) H s i) = if j = i then 1 else 0 := by
  rw [packet, packet, sector_smul_left, sector_smul_right,
    sectorInner_symmetrize_right (ordered_symmetrize (ordered_valid (c := c) H s j false))
      (ordered_valid (c := c) H s i false).1, half_symmetrized, sector_smul_left,
    sectorInner_add_left_of_memLp (ordered_valid (c := c) H s j false).1
      (ordered_valid (c := c) H s j true).1 (ordered_valid (c := c) H s i false).1,
    ordered_inner, ordered_inner]
  have hsq : (Real.sqrt (2/5) : ℂ) ^ 2 = (2/5 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2/5:ℝ))]
    push_cast
    rfl
  simp only [Complex.conj_ofReal, map_inv₀, map_ofNat, Bool.false_eq_true, ite_false, ite_true,
    add_zero]
  split_ifs
  · linear_combination (5/2 : ℂ) * hsq
  · ring

/-- These columns use the realized Fock map, including its chosen a.e.
representatives. -/
def vector (x : Realized c) (j : ℕ) : x.H.E :=
  (exists_singleOccupation x (packet_valid (c := c) H s j)).choose

theorem vector_two (x : Realized c) (j : ℕ) :
    x.F.wave 2 (vector H s x j) =ᵐ[volume] packet (c := c) H s j :=
  (exists_singleOccupation x (packet_valid (c := c) H s j)).choose_spec.1

theorem vector_other (x : Realized c) (j n : ℕ) (hn : n ≠ 2) :
    x.F.wave n (vector H s x j) =ᵐ[volume] 0 :=
  (exists_singleOccupation x (packet_valid (c := c) H s j)).choose_spec.2 n hn.symm

theorem vector_orthonormal (x : Realized c) : Orthonormal ℂ (vector H s x) := by
  rw [orthonormal_iff_ite]
  intro j i
  rw [← (x.F.inner _ _).tsum_eq, tsum_eq_single 2]
  · rw [sectorInner_congr (vector_two H s x j) (vector_two H s x i), packet_inner]
  · intro n hn
    rw [sectorInner_congr EventuallyEq.rfl (vector_other H s x i n hn)]
    simp [sectorInner]

private theorem ordered_nonzero {j : ℕ} {flip : Bool} {k : Shell 2} {σ : Spins 2}
    (h : orderedWave (c := c) H s j flip k σ ≠ 0) :
    frequency c (k 0) ∈ band s flip ∧ frequency c (k 1) ∈ band s (!flip) ∧
      ∀ i, σ i ≠ sc := by
  obtain ⟨m, -, hm⟩ : ∃ m ∈ (Finset.univ : Finset (Fin 5)),
      productSector (legs (c := c) H s j m flip) k σ ≠ 0 := by
    by_contra! hz
    apply h
    exact Finset.sum_eq_zero hz
  have h₀ := left_ne_zero_of_mul (by simpa only [productSector, Fin.prod_univ_two] using hm :
    legs (c := c) H s j m flip 0 (k 0) (σ 0) *
      legs (c := c) H s j m flip 1 (k 1) (σ 1) ≠ 0)
  have h₁ := right_ne_zero_of_mul (by simpa only [productSector, Fin.prod_univ_two] using hm :
    legs (c := c) H s j m flip 0 (k 0) (σ 0) *
      legs (c := c) H s j m flip 1 (k 1) (σ 1) ≠ 0)
  cases flip <;>
    simp [legs, lower, upper] at h₀ h₁
  all_goals
    obtain ⟨hl,hσ₀⟩ := modeIn_support c s H _ _ m h₀
    obtain ⟨hu,hσ₁⟩ := modeIn_support c s H _ _ m h₁
    refine ⟨hl, hu, fun i => ?_⟩
    fin_cases i
    · exact hσ₀
    · exact hσ₁

theorem vector_support (x : Realized c) (j : ℕ) :
    QG.Canonical.BodyPlacement.Supported x (vector H s x j)
      (fun n k σ => IdleLaw.smallBody (c := c) s n k σ) := by
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [vector_two H s x j] with k hk σ hσ
    rw [hk, packet, half_symmetrized] at hσ
    have hprod := right_ne_zero_of_mul hσ
    have hbranches : orderedWave (c := c) H s j false k σ ≠ 0 ∨
        orderedWave (c := c) H s j true k σ ≠ 0 := by
      by_contra! hz
      exact hprod (by simp [hz.1, hz.2])
    rcases hbranches with h | h
    · obtain ⟨hl,hu,hσ⟩ := ordered_nonzero (c := c) H s h
      refine ⟨rfl,hσ,fun a ha => ?_⟩
      rcases (show a = 1 ∨ a = 2 from by simpa using ha) with rfl | rfl
      · exact ⟨0, by norm_num [band, radiusScale] at hl ⊢; exact hl⟩
      · exact ⟨1, by norm_num [band, radiusScale] at hu ⊢; exact hu⟩
    · obtain ⟨hu,hl,hσ⟩ := ordered_nonzero (c := c) H s h
      refine ⟨rfl,hσ,fun a ha => ?_⟩
      rcases (show a = 1 ∨ a = 2 from by simpa using ha) with rfl | rfl
      · exact ⟨1, by norm_num [band, radiusScale] at hl ⊢; exact hl⟩
      · exact ⟨0, by norm_num [band, radiusScale] at hu ⊢; exact hu⟩
  · filter_upwards [vector_other H s x j n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

private theorem ordered_smooth (j : ℕ) (flip : Bool) (σ : Spins 2) :
    ContDiff ℝ ∞ (fun k => orderedWave (c := c) H s j flip k σ) := by
  have ht (m : Fin 5) (i : Fin 2) :
      ContDiff ℝ ∞ (fun k : Space3 => legs (c := c) H s j m flip i k (σ i)) := by
    cases flip <;> fin_cases i <;> exact modeIn_smooth _ _ _ _ _ _ _
  unfold orderedWave
  simp only [Finset.sum_apply, productSector, Fin.prod_univ_two]
  apply ContDiff.sum
  intro m _
  exact ((ht m 0).comp ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 => Space3) 0).contDiff)).mul ((ht m 1).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Space3) 1).contDiff))

theorem vector_smooth (x : Realized c) (j : ℕ) :
    QG.Canonical.BodyPlacement.SmoothSectors x (vector H s x j) := by
  intro n σ
  by_cases hn : n = 2
  · subst n
    refine ⟨fun k => packet (c := c) H s j k σ, fun l => ?_, (vector_two H s x j).mono fun k h => congrFun h σ⟩
    refine ContDiff.of_le ?_ (by simp : (l : WithTop ℕ∞) ≤ ∞)
    simp only [packet, half_symmetrized, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    exact contDiff_const.mul (contDiff_const.mul
      ((ordered_smooth (c := c) H s j false σ).add (ordered_smooth (c := c) H s j true σ)))
  · exact ⟨fun _ => 0, fun _ => contDiff_const,
      (vector_other H s x j n hn).mono fun k h => congrFun h σ⟩

end QG.Scalar.Microscopic.PhysicalLowBodyWave
