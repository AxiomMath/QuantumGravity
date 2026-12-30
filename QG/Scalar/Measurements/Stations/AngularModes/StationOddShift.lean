import QG.Scalar.Measurements.Stations.AngularModes.StationOddSlots
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles

/-! The canonical shift on the original incident amplitudes, before
and after the common passive change of radial row. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {χ : Test} {b : ℝ} {N : ℕ} {k : Scale N} {P : Prior e χ b Barriers.modes}
  {A : Layout k} (M : StationOddMenu k P.disks)
  (f : P.box → Fin A.rows → Bool → ℝ → ℝ)

private theorem stationOdd_face_shift (θ : P.box)
    (hd : ∀ i j, i ≠ j → ∀ s t, Disjoint (tsupport (f θ i s)) (tsupport (f θ j t)))
    (hp : ∀ i, -(∫ t in (0:ℝ)..(P.D θ.val).B, f θ i false t * deriv (f θ i true) t -
      deriv (f θ i false) t * f θ i true t) = 1)
    (i j : A.Ports) :
    let Y := M.row (A := A) (f θ)
    let B := (P.D θ.val).B
    (∀ s, faceSigma B (Y i s) (Y j s) = 0) ∧
      faceSigma B (Y i false) (Y j true) = if i = j then 1 else 0 := by
  intro Y B
  by_cases hij : i.1.1 = j.1.1
  · constructor
    · intro s
      rw [M.skew (A := A) _ P.apart,hij]
      simp only [mul_comm (f θ j.1.1 s _),sub_self,intervalIntegral.integral_zero,neg_zero,mul_zero]
    · rw [M.skew (A := A) _ P.apart,hij,hp,mul_one]
      simp only [Prod.ext_iff,hij,true_and]
  have hz (s t : Bool) : faceSigma B (Y i s) (Y j t) = 0 :=
    stationColumnProfile_disjoint _ _ (hd _ _ hij s t) B
  have hne : i ≠ j := fun h => hij (congrArg (fun z : A.Ports => z.1.1) h)
  exact ⟨fun s => hz s s,(hz false true).trans (ite_eq_right hne).symm⟩

/-- The single angular normalization and the signed radial skew one give
the required factor two in the imaginary part of the amplitude pairing. -/
theorem StationOddMenu.shift
    (hf : ∀ θ i s, ContDiff ℝ ∞ (f θ i s) ∧ tsupport (f θ i s) ⊆ P.layer.range)
    (θ : P.box)
    (hd : ∀ i j, i ≠ j → ∀ s t, Disjoint (tsupport (f θ i s)) (tsupport (f θ j t)))
    (hp : ∀ i, -(∫ t in (0:ℝ)..(P.D θ.val).B, f θ i false t * deriv (f θ i true) t -
      deriv (f θ i false) t * f θ i true t) = 1) :
    let V := P.right θ.val θ.property
    let Y := M.row (A := A) (f θ)
    Shift (fun i => V.f (Y i false)) (fun i => V.f (Y i true)) := by
  intro V Y
  have hE (i : A.Ports) (s : Bool) : energyDomain true (P.D θ.val).B (Y i s) :=
    (M.row_admitted (A := A) f hf θ i s).2.1
  have hForm (i j : A.Ports) (s t : Bool) :
      2 * (pairAmp (V.f (Y i s)) (V.f (Y j t))).im =
        faceSigma (P.D θ.val).B (Y i s) (Y j t) := by
    apply mul_left_cancel₀ c.quantum.ne'
    rw [← mul_assoc,mul_comm c.hbar]
    exact V.form _ _ (hE i s) (hE j t)
  have ham (i : A.Ports) (s : Bool) := (V.norm _ (hE i s).1).1
  refine ⟨fun i => ⟨ham i false,ham i true⟩,fun i j => ?_⟩
  have h := stationOdd_face_shift (A := A) M f θ hd hp i j
  have h0 (s : Bool) := (hForm i j s s).trans (h.1 s)
  have hqp := (hForm i j false true).trans h.2
  exact ⟨(mul_eq_zero.mp (h0 false)).resolve_left two_ne_zero,
    (mul_eq_zero.mp (h0 true)).resolve_left two_ne_zero,by
      by_cases hij : i = j <;> simpa only [hij, ↓reduceIte] using hqp⟩

/-- The selected ports inherit the shift for the very same inverse. -/
theorem stationSlots_selected_shift (S : Slots P k) (θ : P.box)
    (h : Shift (fun i => (P.right θ.val θ.property).f (S.rowSample θ i false))
      (fun i => (P.right θ.val θ.property).f (S.rowSample θ i true))) :
    Shift (fun i => (P.right θ.val θ.property).f (S.sample θ i false))
      (fun i => (P.right θ.val θ.property).f (S.sample θ i true)) := by
  apply stationArrayMix_shift S.layout
    (f := fun i s => (P.right θ.val θ.property).f (S.rowSample θ i s))
    (g := fun i s => (P.right θ.val θ.property).f (S.sample θ i s)) h
  intro i s
  rw [stationArrayMixMatrix_selected]
  exact stationEquatorialSelected_ae S θ i s

end QG.Scalar.Measurements.Stations
