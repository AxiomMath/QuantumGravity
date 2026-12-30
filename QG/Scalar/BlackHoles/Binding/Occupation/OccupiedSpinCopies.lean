import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitCells
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitSinglet

/-! Infinite multiplicities of the occupied rest-spin and scalar parity actions. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base raw
open QG.Canonical.ReserveFibre (spinEntry)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedSpinCopies

open GlobalTableSpectrum (floor)
open MovingAttachmentRotation (restLift sectionRotate sectionRotate_ae signedSpinEntry withMagnetic)
open MovingCellCoefficients (Base Label State raw)
open MovingCellInternal (Allowed basis split split_pair_apply)
open MovingCellSections (curry)
open MovingDigitCode (profile)
open MovingDigitSinglet (profile_rotate)
open MovingDigitSupply (digits digits_pos)
open private zeroSector zeroSector_norm zeroRaw zeroRaw_memLp from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitCode
open private rep pack_rep from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients
open private wave_vacuum_smul boost_vacuum from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitSinglet
open private internalRotate_pair from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
open private attachment_sign attachment_rotation from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedActions

set_option maxHeartbeats 1000000

section Columns

variable {c : Constants} {first N : ℕ} {a : Cell}
  (hmid : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)

private def column (i : Allowed N) : State a c first N :=
  lp.single 2 (0, i) (zeroSector a hmid hfirst hband)

private theorem column_orthonormal :
    Orthonormal ℂ (column (c := c) (N := N) hmid hfirst hband) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold column
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst j
    rw [lp.single_apply_self, inner_self_eq_norm_sq_to_K, zeroSector_norm]
    simp
  · have hne : (0, i) ≠ (0, j) := fun e => h (congrArg Prod.snd e)
    rw [lp.single_apply_ne _ _ _ hne, inner_zero_right, ite_eq_right h]

private theorem column_reads (i k : Allowed N) (l : ℕ) (σ : Spins l) :
    (fun z : Base × Shell l => raw (column (c := c) hmid hfirst hband i) l k.val z.1 z.2 σ)
      =ᵐ[volume] fun z => if l = 0 ∧ k = i then profile a z.1 else 0 := by
  rw [raw, dite_eq_left k.property]
  by_cases h : l = 0 ∧ k = i
  · obtain ⟨hl, hk⟩ := h
    subst l
    subst k
    simp only [and_self, ite_true]
    change (fun z : Base × Shell 0 => rep ((column (c := c) hmid hfirst hband i) (0, i)).val
      z.1 z.2 σ) =ᵐ[volume] _
    rw [column, lp.single_apply_self]
    exact (pack_rep (zeroRaw a) (zeroRaw_memLp a)).mono fun z hz => congrFun hz σ
  · have hne : (l, k) ≠ ((0, i) : Label N) := fun e =>
      h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    rw [column, lp.single_apply_ne _ _ _ hne]
    simp only [ite_eq_right h]
    exact (Lp.coeFn_zero _ _ _).mono fun z hz => congrFun (congrArg WithLp.ofLp hz) σ

variable (x : Realized c)

private theorem column_curry (i : Allowed N) :
    ∀ᵐ z ∂(volume : Measure Base), curry x (column hmid hfirst hband i) z =
      (split x.H N).pair (profile a z • x.F.o) (basis N i) := by
  let v := column (c := c) hmid hfirst hband i
  have hs (k : Allowed N) (l : ℕ) :
      ∀ᵐ z ∂(volume : Measure Base), raw v l k.val z =ᵐ[volume]
        fun _ _ => if l = 0 ∧ k = i then profile a z else 0 := by
    filter_upwards [ae_all_iff.mpr (fun σ : Spins l => Measure.ae_ae_eq_curry_of_prod
      (column_reads (c := c) hmid hfirst hband i k l σ))] with z hz
    exact (ae_all_iff.mpr hz).mono fun _ h => funext h
  filter_upwards [MovingSectionSupport.curry_wave_ae x v,
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => hs k l] with z hw hz
  apply lp.ext
  funext k
  change curry x v z k = (split x.H N).pair (profile a z • x.F.o) (basis N i) k
  rw [split_pair_apply, orthonormal_iff_ite.mp (basis N).orthonormal]
  apply (RowTableSpectrum.sectors x).ext
  intro l
  change x.F.wave l (curry x v z k) =ᵐ[volume] x.F.wave l _
  refine (hw k l).trans ((hz k l).trans ?_)
  by_cases hk : k = i
  · simpa only [hk, and_true, ite_true, one_smul] using (wave_vacuum_smul x (profile a z) l).symm
  · simpa only [hk, and_false, ite_false, ite_self, zero_smul] using (wave_vacuum_smul x 0 l).symm

private theorem sign_vacuum : x.θ.boundary.symmetry.sign x.F.o = x.F.o := by
  unfold Fock.o
  rw [x.θ.boundary.symmetry.onSign 0 QG.Boson.zero_amplitude]
  congr 1
  funext k i
  simp [signAmp]

include x in
private theorem column_sign (i : Allowed N) :
    MovingAttachmentSign.input (column (c := c) hmid hfirst hband i) =
      (-1 : ℂ) ^ a.hardCount • column hmid hfirst hband i := by
  let v := column (c := c) hmid hfirst hband i
  let h : ℂ := (-1) ^ a.hardCount
  apply (curryIsometry x a first N).injective
  change curry x (MovingAttachmentSign.input v) = curry x (h • v)
  rw [map_smul]
  apply Lp.ext
  filter_upwards [MovingAttachmentSign.curry_input x v, column_curry hmid hfirst hband x i,
    Lp.coeFn_smul h (curry x v)] with z hsign hv hz
  change curry x (MovingAttachmentSign.input v) z = (h • curry x v) z
  rw [hz]
  apply lp.ext
  funext k
  have hk := hsign k
  change curry x (MovingAttachmentSign.input v) z k = h • x.θ.boundary.symmetry.sign (curry x v z k) at hk
  change curry x (MovingAttachmentSign.input v) z k = (h • curry x v z) k
  rw [hk, hv]
  simp only [lp.coeFn_smul, Pi.smul_apply, split_pair_apply, map_smul, sign_vacuum]

end Columns

private def spinIndex (N : ℕ) (hN : 0 < N) (q J : ℕ) (m : Fin (2 * J + 1)) : Allowed N :=
  ⟨(0, q, J, m.val), hN, m.isLt⟩

private theorem spinIndex_quotient_injective (N : ℕ) (hN : 0 < N) (J : ℕ)
    (m : Fin (2 * J + 1)) : Function.Injective (fun q => spinIndex N hN q J m) := by
  intro q q' h
  exact congrArg (fun i : Allowed N => i.val.2.1) h

section Attachment

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
  (a : Cell) (hmid : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : floor n ≤ a.scaleIndex) (hband : a.band.Nonempty)

local notation "Nₐ" => digits a.scaleIndex
local notation "idx" => spinIndex Nₐ (digits_pos a.scaleIndex)

private theorem column_rotate (hpos : a.positive = true) (q J : ℕ) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (m : Fin (2 * J + 1)) :
    curry x (∑ k : Fin (2 * J + 1), conj (spinEntry (restLift A hA) J k m) •
      column hmid hfirst hband (idx q J k)) =
    sectionRotate x a A hA Nₐ (curry x (column hmid hfirst hband (idx q J m))) := by
  let u (k : Fin (2 * J + 1)) := curry x (column hmid hfirst hband (idx q J k))
  let w (k : Fin (2 * J + 1)) := conj (spinEntry (restLift A hA) J k m)
  let R := (restLift A hA).momentum.symm
  rw [map_sum]
  simp only [map_smul]
  change (∑ k, w k • u k) = sectionRotate x a A hA Nₐ (u m)
  have hpieces (k : Fin (2 * J + 1)) : ∀ᵐ z ∂(volume : Measure Base),
      (w k • u k) z = w k • (split x.H Nₐ).pair (profile a z • x.F.o) (basis Nₐ (idx q J k)) :=
    (Lp.coeFn_smul (w k) (u k)).trans
      ((column_curry hmid hfirst hband x (idx q J k)).mono fun z hz => congrArg (w k • ·) hz)
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => w k • u k),
    ae_all_iff.mpr hpieces, sectionRotate_ae x a A hA (u m),
    (vacancyIsometryTotals_measurePreserving R).quasiMeasurePreserving.ae
      (column_curry hmid hfirst hband x (idx q J m))] with z hsum hp hr hm
  change (∑ k, w k • u k) z = sectionRotate x a A hA Nₐ (u m) z
  change u m (vacancyIsometryTotals R z) =
    (split x.H Nₐ).pair (profile a (vacancyIsometryTotals R z) • x.F.o) (basis Nₐ (idx q J m)) at hm
  rw [hsum, hr, hm, profile_rotate]
  simp only [Finset.sum_apply]
  calc
    _ = ∑ k, w k • (split x.H Nₐ).pair (profile a z • x.F.o) (basis Nₐ (idx q J k)) :=
      Finset.sum_congr rfl fun k _ => hp k
    _ = _ := by
      symm
      change (MovingAttachmentRotation.internalRotate x a A hA Nₐ
        ((split x.H Nₐ).pair (profile a z • x.F.o) (basis Nₐ (idx q J m))) :
          MovingAttachmentRotation.InternalSpace x Nₐ) = _
      simpa only [w, spinIndex, withMagnetic, signedSpinEntry, hpos, ite_true, map_smul,
        boost_vacuum] using! internalRotate_pair x a A hA (profile a z • x.F.o) (idx q J m)

include D hmid hfirst hband in
/-- An eligible positive cell with an interior midpoint realizes every spin
at the cell's hard scalar parity. -/
theorem copies_in_cell (hpos : a.positive = true) (J : ℕ) :
    ∃ V : ℕ → Fin (2 * J + 1) → x.H.E,
      Orthonormal ℂ (fun q => V q 0) ∧
      (∀ q m, x.θ.boundary.symmetry.sign (V q m) = (-1 : ℂ) ^ a.hardCount • V q m) ∧
      ∀ q (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) m,
        x.F.boost A (V q m) = ∑ k : Fin (2 * J + 1),
          conj (spinEntry (restLift A hA) J k m) • V q k := by
  let T : State a c (floor n) Nₐ →ₗᵢ[ℂ] x.H.E := D.attachment a
  let v (q : ℕ) (m : Fin (2 * J + 1)) := column (c := c) hmid hfirst hband (idx q J m)
  refine ⟨fun q m => T (v q m), ?_, ?_, ?_⟩
  · exact ((column_orthonormal (c := c) (N := Nₐ) hmid hfirst hband).comp _
      (spinIndex_quotient_injective Nₐ (digits_pos a.scaleIndex) J 0)).comp_linearIsometry T
  · intro q m
    calc
      _ = T (MovingAttachmentSign.input (v q m)) := (attachment_sign D a (v q m)).symm
      _ = T ((-1 : ℂ) ^ a.hardCount • v q m) :=
        congrArg T (column_sign hmid hfirst hband x (idx q J m))
      _ = _ := T.map_smul _ _
  · intro q A hA m
    let v' := ∑ k : Fin (2 * J + 1), conj (spinEntry (restLift A hA) J k m) • v q k
    calc
      x.F.boost A (T (v q m)) = T v' :=
        (attachment_rotation D A hA a (v q m) v'
          (column_rotate a hmid hfirst hband hpos q J A hA m)).symm
      _ = ∑ k : Fin (2 * J + 1), T (conj (spinEntry (restLift A hA) J k m) • v q k) :=
        map_sum T.toLinearMap _ _
      _ = _ := Finset.sum_congr rfl fun k _ => T.map_smul _ _

end Attachment

/-- Choose an interior positive cell of the prescribed scalar parity and
use its quotient register for infinitely many copies of the requested spin. -/
theorem exists_spin_copies {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ) (parity : Bool) (J : ℕ) :
    ∃ V : ℕ → Fin (2 * J + 1) → x.H.E,
      Orthonormal ℂ (fun q => V q 0) ∧
      (∀ q m, x.θ.boundary.symmetry.sign (V q m) = (-1 : ℂ) ^ (if parity then 8 else 9 : ℕ) • V q m) ∧
      ∀ q (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) m,
        x.F.boost A (V q m) = ∑ k : Fin (2 * J + 1),
          conj (spinEntry (restLift A hA) J k m) • V q k := by
  obtain ⟨j, hj⟩ := (MovingDigitCells.eventually_eligible (floor n)).exists
  exact copies_in_cell D (MovingDigitCells.cell j true parity) (hj true parity).1
    (hj true parity).2.1 (hj true parity).2.2 rfl J

end QG.Scalar.Binding.OccupiedSpinCopies
