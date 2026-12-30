import QG.Scalar.Measurements.Stations.AngularModes.StationAxesTransfer

/-! Approximation by the same inverse on smooth odd profiles restricted
to a finite degree band, on the full list and the passive selection. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationSources
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b C η : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
  {I : Band} {S : Finset ℕ} {ι : Type} [Fintype ι]

/-- Both norms in the comparison are equatorial. The witness is an actual
profile on the original layer, before transport and dilation. -/
def stationDegreeList (V : Canonical.Null.Inverse H D true C) (I : Band) (S : Finset ℕ)
    (η : ℝ) (f : ι → Bool → Amp) : Prop :=
  ∀ (a : ι → Bool → ℝ) (g : Amp), (∑ i, ∑ s, a i s • f i s) =ᵐ[volume] g →
    ∃ F : Profile, energyDomain true D.B F ∧
      (∀ m, ContDiff ℝ ∞ (F m) ∧ tsupport (F m) ⊆ I.range) ∧
      (∀ m, m.type ≠ .odd ∨ m.degree ∉ S → F m = 0) ∧
      Amplitude (V.f F) ∧ axisError b 1 (η * Real.sqrt (∑ i, ∑ s, (a i s)^2)) g (V.f F)

theorem stationDegreeList.axis {V : Canonical.Null.Inverse H D true C} {f : ι → Bool → Amp}
    (h : stationDegreeList V I S η f) (i : ι) (s : Bool) :
    ∃ F : Profile, energyDomain true D.B F ∧
      (∀ m, ContDiff ℝ ∞ (F m) ∧ tsupport (F m) ⊆ I.range) ∧
      (∀ m, m.type ≠ .odd ∨ m.degree ∉ S → F m = 0) ∧
      Amplitude (V.f F) ∧ axisError b 1 η (f i s) (V.f F) := by
  classical
  let a := fun (j : ι) (t : Bool) => if j = i ∧ t = s then (1:ℝ) else 0
  have he : (∑ j, ∑ t, a j t • f j t) = f i s := by
    simp [a,ite_smul,ite_and]
  have hq : (∑ j, ∑ t, (a j t)^2) = 1 := by
    simp [a,ite_and]
  simpa only [hq,Real.sqrt_one,mul_one] using h a (f i s) (he ▸ Filter.EventuallyEq.rfl)

variable {χ : Test} {P : Prior e χ b H} {N : ℕ} {k : Scale N}

/-- The orthogonal layout introduces no loss even at the level of the
omitted error. The inverse is the same one used in the physical slots. -/
theorem stationDegreeList.selected (A : Slots P k) (θ : P.box)
    (h : stationDegreeList (P.right θ.val θ.property) P.layer S η
      (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) :
    stationDegreeList (P.right θ.val θ.property) P.layer S η
      (fun i s => (P.right θ.val θ.property).f (A.sample θ i s)) := by
  intro a g hg
  let f := fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
  let u := fun i s => (P.right θ.val θ.property).f (A.sample θ i s)
  have he (i s) : u i s =ᵐ[volume] ∑ j, stationArrayMixMatrix A.layout j i • f j s := by
    rw [stationArrayMixMatrix_selected]
    exact stationEquatorialSelected_ae A θ i s
  simpa only [stationArrayMixCoefficients_sq] using h (stationArrayMixCoefficients A.layout a) g
    ((stationArrayMix_synthesis A.layout he a).symm.trans hg)

end QG.Scalar.Measurements.Stations
