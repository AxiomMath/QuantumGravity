import QG.Scalar.Fields.Occupation.OccupiedShiftRead

/-! The retained list carries the missing translation character of
the three created particles. All other motions act on the spin slot
and preserve the real occupation weight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Removal Scattering Recognition QG.Scalar.Binding
open QG.Scalar.Integration.RegisteredSpeciesMotion
open private shiftedList retainedWeight retainedSpin retained_read
  from QG.Scalar.Fields.Occupation.OccupiedShiftRead
open private spinMatrix character_total_add from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private modeRead_join_iff from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {n : ℕ}

private def legCharacter (M : RadialMotion) (c : Constants) (p : Shell 3) : ℂ :=
  match M with
  | .spatial y => character c.hbar (0,y) (ScalarModel.total (c.hbar • p))
  | _ => 1

private theorem shiftedList_shell (M : RadialMotion) (j : Fin n) (p : Shell 3) (k : Shell n) :
    shiftedList j (M.shell 3 p) (M.shell n k) = M.shell n (shiftedList j p k) := by
  funext l
  by_cases h : l = j <;>
    simp [shiftedList, RadialMotion.shell, vacancyShellIsometry_apply, h, map_sum]

private theorem retainedWeight_shell (M : RadialMotion) (Λ η : ℝ) (ξ : Fin 3)
    (j : Fin n) (p : Shell 3) (k : Shell n) :
    retainedWeight Λ η ξ j (M.shell 3 p) (M.shell n k) = retainedWeight Λ η ξ j p k := by
  have he (l : Fin n) :
      dist (shiftedList j (M.shell 3 p) (M.shell n k) l) (M.shell 3 p ξ) =
      dist (shiftedList j p k l) (p ξ) := by
    rw [shiftedList_shell]
    exact M.rotation.dist_map _ _
  simp only [retainedWeight, he]

private theorem shiftedList_mode (M : RadialMotion) (c : Constants) (u u' : Lp ℂ 2 (dm n))
    (h : ModeRead M c u u') :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell 3 ∂volume, ∀ j : Fin n, ∀ a : Spins n,
      u' (M.shell n (shiftedList j p k),a) =
        ∑ b, spinMatrix M c (c.hbar • shiftedList j p k) a b * M.scalar (u (shiftedList j p k,b)) := by
  simp_rw [ae_all_iff]
  intro j a
  have hp : MeasurePreserving (fun z : Shell 3 × Shell n => (z.1,shiftedList j z.1 z.2))
      ((volume : Measure (Shell 3)).prod (volume : Measure (Shell n)))
      ((volume : Measure (Shell 3)).prod (volume : Measure (Shell n))) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun p k => shiftedList j p k) ?_ (Eventually.of_forall fun p => ?_)
    · unfold shiftedList
      apply measurable_snd.add
      apply Measurable.of_eval
      intro l
      split
      · exact Finset.univ.measurable_sum fun i _ => (measurable_pi_apply i).comp measurable_fst
      · exact measurable_const
    · exact (measurePreserving_add_right volume
        (fun l : Fin n => if l = j then ∑ i, p i else 0)).map_eq
  have hpk := (Measure.quasiMeasurePreserving_snd.comp hp.quasiMeasurePreserving).ae h
  have hin := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpk)
  exact hin.mono fun _ hk => hk.mono fun _ hp => hp a

private theorem spinMatrix_shifted (M : RadialMotion) (c : Constants)
    (p : Shell 3) (k : Shell n) (j : Fin n) (a b : Spins n) :
    spinMatrix M c (c.hbar • shiftedList j p k) a b =
      legCharacter M c p * spinMatrix M c (c.hbar • k) a b := by
  cases M with
  | sign | mate | rotate => simp [spinMatrix, legCharacter]
  | spatial y =>
    have hSum : (∑ l, shiftedList j p k l) = (∑ i, p i) + ∑ l, k l := by
      simp [shiftedList, Finset.sum_add_distrib, add_comm]
    have hs : (ScalarModel.total (c.hbar • shiftedList j p k)).2 =
        (ScalarModel.total (c.hbar • p) + ScalarModel.total (c.hbar • k)).2 := by
      simp only [ScalarModel.total, Prod.snd_sum, nullVec, Pi.smul_apply, Prod.snd_add, ← Finset.smul_sum,
        hSum, smul_add]
    by_cases hab : a = b
    · simp only [spinMatrix, legCharacter, hab, ite_true, ← character_total_add]
      simp only [character, hs, zero_mul]
    · simp [spinMatrix, legCharacter, hab]

private theorem retainedSpin_motion (M : RadialMotion) (c : Constants)
    (Λ η : ℝ) {u u' : Lp ℂ 2 (dm n)} (h : ModeRead M c u u') :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell 3 ∂volume, ∀ a : Spins n,
      retainedSpin Λ η u' (M.shell 3 p) (M.shell n k) a =
        legCharacter M c p * ∑ b, spinMatrix M c (c.hbar • k) a b *
          M.scalar (retainedSpin Λ η u p k b) := by
  filter_upwards [shiftedList_mode M c u u' h] with k hk
  filter_upwards [hk] with p hp a
  have hSlot (j : Fin n) :
      cubicSpinSlot j (M.shell n k j) (fun b =>
        u' (shiftedList j (M.shell 3 p) (M.shell n k),b)) a =
        ∑ b, (legCharacter M c p * spinMatrix M c (c.hbar • k) a b) *
          M.scalar (cubicSpinSlot j (k j) (fun b => u (shiftedList j p k,b)) b) := by
    rw [shiftedList_shell]
    change cubicSpinSlot j (M.rotation (k j)) _ a = _
    simp_rw [hp j]
    rw [cubicSpinSlot_motion]
    simp only [spinMatrix_shifted]
  simp only [retainedSpin, retainedWeight_shell, hSlot, map_sum, map_mul, M.scalar_real,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins n)))]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins n)))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

private theorem shifted_transfer (M : RadialMotion) (c : Constants) {K : Modes 3 → ℂ}
    (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) (n : ℕ)
    (hKernel : ∀ᵐ p : Shell 3 ∂volume, ∀ i : Spins 3,
      Complex.I * K (M.shell 3 p,i) * legCharacter M c p =
        ∑ j, spinMatrix M c (c.hbar • p) i j * M.scalar (Complex.I * K (p,j))) :
    TransferMotion M c (Complex.I • anchoredCubicLabelled (n := n) hK hΛ η) := by
  intro u u' h
  rw [modeRead_join_iff]
  filter_upwards [retained_read hK hΛ η u,
    (M.shell_preserving n).quasiMeasurePreserving.ae (retained_read hK hΛ η u'),
    retainedSpin_motion M c Λ η h] with k hu hu' hSpin a
  filter_upwards [hu, (M.shell_preserving 3).quasiMeasurePreserving.ae hu', hSpin, hKernel]
    with p hv hv' hS hP i
  simp only [smul_apply, hv' a i, hS a, ← mul_assoc (Complex.I * _), hP i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv b j]
  simp only [map_mul]
  ring

end QG.Scalar.Fields.OccupiedSandwich
