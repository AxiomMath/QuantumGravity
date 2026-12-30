import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingCutGraph
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

/-! Position tests for the exact band product of two fixed occupation sectors. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalHighBodyBandTest

open BandFockProduct (InRegion join join_wave eq_of_coherent join_coherent)
open QG.Canonical.BH.Driven (tensorWave)
open QG.Canonical.ReserveFibre (symmetrization)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (chart read read_norm test exterior)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (physicalMemMomentumClosure_allScreened)
open QG.Scalar.Laboratory (oneDateAppend oneDateAppend_rep oneDateChart_append oneDateChart_symmetrize
  oneDateAppend_mem_momentumClosure oneDatePositionSymmetrize oneDatePositionSymmetrize_rep
  oneDatePositionSymmetrize_exterior oneDatePositionSymmetrize_norm oneDateAppend_exterior)
open private append_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrderedAppend
open private oneDateSymmetrize_congr oneDateSector_rep oneDateMomentum_mem
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
open private momentumSector from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private sectorRep from QG.Boson.Completion
open private ambient_eq sectorRep_smul from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private symmetrization_sq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private restore_probe restore_expVec from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

variable {c : Constants} {x : Realized c} {V : Set Space3} {f g : x.H.E} {n m : ℕ}

private theorem symmetrization_eq_choose (n m : ℕ) :
    symmetrization n 0 m = Real.sqrt ((n+m).choose n : ℝ) := by
  have hs : 0 ≤ symmetrization n 0 m := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hs (Real.sqrt_nonneg _)).mp
  rw [symmetrization_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.mul_one]
  apply (div_eq_iff (by positivity)).mpr
  rw [Nat.choose_symm_add (a := n) (b := m)]
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n m).symm.trans (mul_assoc _ _ _)

theorem symmetrization_le (n m : ℕ) : symmetrization n 0 m ≤ (1+(n+m:ℕ):ℝ)^m := by
  have hA : 1 ≤ (1+(n+m:ℕ):ℝ)^m := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hc : ((n+m).choose n : ℝ) ≤ (1+(n+m:ℕ):ℝ)^m := by
    rw [Nat.choose_symm_add]
    exact (show ((n+m).choose m : ℝ) ≤ ((n+m:ℕ):ℝ)^m by exact_mod_cast Nat.choose_le_pow (n+m) m).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  rw [symmetrization_eq_choose]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    hc.trans (by nlinarith only [hA, mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ (1+(n+m:ℕ):ℝ)^m by positivity)])⟩

/-- Only the occupied split contributes to the wave of the physical join. -/
theorem join_fixed_wave (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hg : InRegion x V g)
    (hn : ∀ a, a ≠ n → x.F.wave a f =ᵐ[volume] 0) :
    x.F.wave (n+m) (join hV hf hg) =ᵐ[volume] (symmetrization n 0 m : ℂ) •
      symmetrize (addSlot (x.F.wave n f) (x.F.wave m g)) := by
  let s : Fin (n+m+1) := ⟨n, by omega⟩
  have hParts (a : Fin (n+m+1)) (ha : a ≠ s) (π : Equiv.Perm (Fin (n+m))) :
      let h : a.val + (n+m-a.val) = n+m := Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
      ∀ᵐ k : Shell (n+m) ∂volume,
        x.F.wave a.val f (k ∘ π ∘ fun i => Fin.cast h (Fin.castAdd (n+m-a.val) i)) = 0 := by
    let h : a.val + (n+m-a.val) = n+m := Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
    exact (Measure.quasiMeasurePreserving_fst.comp (shellParts_preserving h π).quasiMeasurePreserving).ae
      (hn a.val (fun he => ha (Fin.ext he)))
  filter_upwards [join_wave hV hf hg (n+m), ae_all_iff.mpr (fun a =>
    ae_all_iff.mpr fun ha : a ≠ s => ae_all_iff.mpr (hParts a ha))] with k hK hk
  funext σ
  rw [hK]
  unfold tensorWave
  rw [Finset.sum_eq_single s]
  · have hSplit (b : ℕ) (hb : b = m) (h : n + b = n + m)
        (π : Equiv.Perm (Fin (n+m))) :
        let head := fun i : Fin n => Fin.cast h (Fin.castAdd b i)
        let tail := fun i : Fin b => Fin.cast h (Fin.natAdd n i)
        x.F.wave n f (k ∘ π ∘ head) (σ ∘ π ∘ head) *
          x.F.wave b g (k ∘ π ∘ tail) (σ ∘ π ∘ tail) =
          addSlot (x.F.wave n f) (x.F.wave m g) (k ∘ π) (σ ∘ π) := by
      subst b
      rfl
    simp only [s, symmetrization_eq_choose, Pi.smul_apply, smul_eq_mul, symmetrize,
      div_eq_mul_inv, mul_assoc]
    rw [mul_comm ((↑(n+m).factorial : ℂ)⁻¹) (∑ π : Equiv.Perm (Fin (n+m)), _)]
    apply congrArg (fun t : ℂ => (Real.sqrt ((n+m).choose n) : ℂ) *
      (t * ((↑(n+m).factorial : ℂ)⁻¹)))
    exact Finset.sum_congr rfl fun π _ => hSplit (n+m-n) (by omega) _ π
  · intro a _ ha
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
    rw [hk a ha π]
    simp
  · simp

private theorem join_read {a : ℝ} (ha : 0 < a)
    (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hg : InRegion x V g)
    (hn : ∀ k, k ≠ n → x.F.wave k f =ᵐ[volume] 0) :
    read x ha (n+m) (join hV hf hg) = (symmetrization n 0 m : ℂ) •
      oneDatePositionSymmetrize (n+m) (oneDateAppend (read x ha n f) (read x ha m g)) := by
  let u := momentumSector (visitSectors x) n f
  let v := momentumSector (visitSectors x) m g
  let p := oneDateAppend u v
  let z : ℂ := symmetrization n 0 m
  have hp : sectorRep p =ᵐ[volume] addSlot (x.F.wave n f) (x.F.wave m g) :=
    (oneDateAppend_rep _ _).trans (append_ae (oneDateSector_rep x n f) (oneDateSector_rep x m g))
  have hs := (oneDatePositionSymmetrize_rep p).trans (oneDateSymmetrize_congr hp)
  have hz : sectorRep (z • oneDatePositionSymmetrize (n+m) p) =ᵐ[volume]
      x.F.wave (n+m) (join hV hf hg) :=
    (sectorRep_smul z _).trans ((hs.const_smul z).trans (join_fixed_wave hV hf hg hn).symm)
  have hPacked := ambient_eq ((oneDateSector_rep x (n+m) (join hV hf hg)).trans hz.symm)
  have hu := oneDateMomentum_mem x ha n f
  have hv := oneDateMomentum_mem x ha m g
  change chart ha (n+m) (momentumSector (visitSectors x) (n+m) (join hV hf hg)) =
    z • oneDatePositionSymmetrize (n+m) (oneDateAppend (chart ha n u) (chart ha m v))
  rw [hPacked, map_smul, oneDateChart_symmetrize ha (oneDateAppend_mem_momentumClosure ha hu hv),
    oneDateChart_append ha hu hv]

/-- The fixed-right-degree symmetrization cost is polynomial and independent of the coefficient dimension. -/
theorem join_test {a : ℝ} (ha : 0 < a) (R : ℝ)
    (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hg : InRegion x V g)
    (hn : ∀ k, k ≠ n → x.F.wave k f =ᵐ[volume] 0) :
    ‖test x ha R (n+m) (join hV hf hg)‖ ≤ (1+(n+m:ℕ):ℝ)^m *
      (‖test x ha R n f‖ * ‖g‖ + ‖f‖ * ‖test x ha R m g‖) := by
  have hRead (k : ℕ) (v : x.H.E) : ‖read x ha k v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (read x ha k).le_of_opNorm_le (read_norm x ha k) v
  change ‖exterior R (n+m) (read x ha (n+m) (join hV hf hg))‖ ≤ _
  rw [join_read ha hV hf hg hn, map_smul, oneDatePositionSymmetrize_exterior, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ symmetrization n 0 m from Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left
    ((oneDatePositionSymmetrize_norm _).trans (oneDateAppend_exterior R _ _)) (Real.sqrt_nonneg _)).trans ?_
  change symmetrization n 0 m * (‖test x ha R n f‖ * ‖read x ha m g‖ +
    ‖read x ha n f‖ * ‖test x ha R m g‖) ≤ _
  gcongr <;> first | exact symmetrization_le _ _ | exact hRead _ _

theorem restore_inRegion (X : Space3) {V : Set Space3} {v : x.H.E}
    (hv : InRegion x V v) : InRegion x V (restore x 0 X v) :=
  PhysicalFillingWindowTransfer.restore_supported x hv X

theorem restore_join (hV : MeasurableSet V) (hf : InRegion x Vᶜ f)
    (hg : InRegion x V g) (X : Space3) :
    restore x 0 X (join hV hf hg) = join hV (restore_inRegion X hf) (restore_inRegion X hg) := by
  apply eq_of_coherent
  intro a ha
  rw [restore_probe, restore_expVec (-X) ha, join_coherent hV hf hg (space_valid _ ha),
    ← restore_expVec (-X) ha, ← restore_probe X, ← restore_probe X,
    join_coherent hV (restore_inRegion X hf) (restore_inRegion X hg) ha]

theorem restore_join_test {a : ℝ} (ha : 0 < a) (R : ℝ) (X : Space3)
    (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hg : InRegion x V g)
    (hn : ∀ k, k ≠ n → x.F.wave k (restore x 0 X f) =ᵐ[volume] 0) :
    ‖test x ha R (n+m) (restore x 0 X (join hV hf hg))‖ ≤ (1+(n+m:ℕ):ℝ)^m *
      (‖test x ha R n (restore x 0 X f)‖ * ‖restore x 0 X g‖ +
        ‖restore x 0 X f‖ * ‖test x ha R m (restore x 0 X g)‖) := by
  rw [restore_join hV hf hg X]
  exact join_test ha R hV (restore_inRegion X hf) (restore_inRegion X hg) hn

end QG.Scalar.Microscopic.PhysicalHighBodyBandTest
