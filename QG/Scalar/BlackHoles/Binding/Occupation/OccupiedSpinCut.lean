import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedExtract
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation

/-! Rest rotation covariance of the travelling cut and the occupied Fourier sections. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedSpinCut

open BindingSourceRotation (spinMix wave_boost_rest)
open MovingAttachmentRotation (enlarged_rotate restLift)
open OccupiedExtract (MeasureAxis)
open OccupiedFourier (Carrier JointMeasure)
open OccupiedSection (sectionMap section_ae)
open private ae_sections from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSection

/-- The travelling recoil cut at the rotated centre intertwines the actual Fock boost. -/
theorem cut_rotate {c : Constants} (x : Realized c) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    OccupiedTravel.cut x a d P (x.F.boost A v) =
      x.F.boost A (OccupiedTravel.cut x a d ((restLift A hA).momentum.symm P) v) := by
  let R := (restLift A hA).momentum
  let K := OccupiedTravel.cut x a d (R.symm P)
  apply (RowTableSpectrum.sectors x).ext
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  filter_upwards [OccupiedTravel.wave x a d P n (x.F.boost A v),
    wave_boost_rest x.F A hA n v, wave_boost_rest x.F A hA n (K v),
    hJ.ae (OccupiedTravel.wave x a d (R.symm P) n v)] with k hcut hboost hboostK hcutK
  have hmask : a.enlarged d (R.symm P) n (J k) c ↔ a.enlarged d P n k c :=
    enlarged_rotate c a R.symm d P n k
  change x.F.wave n (K v) (J k) =
    (if a.enlarged d (R.symm P) n (J k) c then x.F.wave n v (J k) else 0) at hcutK
  change x.F.wave n (OccupiedTravel.cut x a d P (x.F.boost A v)) k =
    x.F.wave n (x.F.boost A (K v)) k
  rw [hcut]
  funext σ
  change ∀ τ, x.F.wave n (x.F.boost A (K v)) k τ = spinMix R (x.F.wave n (K v) (J k)) τ at hboostK
  rw [hboostK σ, hcutK]
  by_cases h : a.enlarged d P n k c
  · rw [ite_eq_left h, ite_eq_left (hmask.mpr h)]
    exact hboost σ
  · have h' : ¬ a.enlarged d (R.symm P) n (J k) c := fun hk => h (hmask.mp hk)
    rw [ite_eq_right h, ite_eq_right h']
    simp [spinMix]

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)

local notation "residual" => (Placement.residual (I.released.placement (r j)))
local notation "baseMeasure" => (volume : Measure (ℝ × Space3))

private theorem right_cut_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (S U : Unitary x.H x.H)
    (hpair : ∀ q t, U ((residual).pair q t) = (residual).pair (S q) (x.F.boost A t))
    (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    (residual).right.pull (OccupiedTravel.cut x a d P) (U v) =
      U ((residual).right.pull (OccupiedTravel.cut x a d ((restLift A hA).momentum.symm P)) v) := by
  let K := (residual).right.pull (OccupiedTravel.cut x a d P)
  let K' := (residual).right.pull (OccupiedTravel.cut x a d ((restLift A hA).momentum.symm P))
  have h : K.comp (unitaryOp U) = (unitaryOp U).comp K' := by
    apply ContinuousLinearMap.ext_on (residual).full
    rintro _ ⟨q, t, rfl⟩
    change K (U ((residual).pair q t)) = U (K' ((residual).pair q t))
    simp only [K, K', hpair, (residual).second, cut_rotate x A hA]
  exact DFunLike.congr_fun h v

/-- The pulled-back base and label coordinates give the rotated occupied section. -/
theorem sectionMap_rotate [SFinite (I.released.placement (r j)).labelMeasure]
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (S U : Unitary x.H x.H)
    (hpair : ∀ q t, U ((residual).pair q t) = (residual).pair (S q) (x.F.boost A t))
    (T : Front.Fine × ℝ → Front.Fine × ℝ)
    (hT : MeasurePreserving T (MeasureAxis I j) (MeasureAxis I j))
    (hdyad : ∀ e, (T e).1.1.1 = e.1.1.1) (hfreq : ∀ e, (T e).2 = e.2)
    (a : Cell) (ha : a.dyad = j) (b : ℝ) (u u' : Carrier I j)
    (hu : ∀ᵐ p : JointIndex ∂JointMeasure I j,
      u' p = U (u ((T (p.1, p.2.2.1)).1, p.2.1, (T (p.1, p.2.2.1)).2,
        (restLift A hA).momentum.symm p.2.2.2))) :
    ∀ᵐ z ∂baseMeasure, ∀ᵐ e ∂MeasureAxis I j,
      sectionMap I j a b u' z e =
        U (sectionMap I j a b u (vacancyIsometryTotals (restLift A hA).momentum.symm z) (T e)) := by
  let R := (restLift A hA).momentum.symm
  let P := vacancyIsometryTotals R
  have hbase := (vacancyIsometryTotals_measurePreserving R).quasiMeasurePreserving
  filter_upwards [section_ae I j a b ha u', hbase.ae (section_ae I j a b ha u), ae_sections I j hu]
    with z hnew hold hjoint
  filter_upwards [hnew, hT.quasiMeasurePreserving.ae hold, hjoint] with e h' h he
  change a.phase b z.1 • sectionMap I j a b u (P z) (T e) =
    (if (T e).1.1.1 = j ∧ a.good z.1 (T e).2 then
      (residual).right.pull (OccupiedTravel.cut x a z.1 (R z.2))
        (u ((T e).1, z.1, (T e).2, R z.2)) else 0) at h
  change u' (e.1, z.1, e.2, z.2) = U (u ((T e).1, z.1, (T e).2, R z.2)) at he
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • sectionMap I j a b u' z e =
    a.phase b z.1 • U (sectionMap I j a b u (P z) (T e))
  rw [← map_smul U, h', h]
  have hmask : ((T e).1.1.1 = j ∧ a.good z.1 (T e).2) ↔ e.1.1.1 = j ∧ a.good z.1 e.2 := by
    rw [hdyad e, hfreq e]
  by_cases hcell : e.1.1.1 = j ∧ a.good z.1 e.2
  · rw [ite_eq_left hcell, ite_eq_left (hmask.mpr hcell), he]
    exact right_cut_rotate I j A hA S U hpair a z.1 z.2 _
  · simp only [ite_eq_right hcell, ite_eq_right (hcell ∘ hmask.mp), map_zero]

end QG.Scalar.Binding.OccupiedSpinCut
