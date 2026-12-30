import QG.Scalar.Laboratory.Dials.LabCircleFourierPropagation
import QG.Scalar.Laboratory.Dials.LabLowWaitComparison

/-! The same addressed stock controls both orders of the physical
wait, including the return after a reached opening. -/

noncomputable section
open Filter NormedSpace Set
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing ContinuousLinearMap
open ScalarModel.Lab (Ordinary Means Step)

open private labCircle_rescale_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircleComparison

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

local instance labSignedWaitRationalAlgebra : NormedAlgebra ℚ (Op x.H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

local instance labSignedWaitPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

private theorem labClippedUnitary_reverse {d : Op x.H} (hd : IsSelfAdjoint d)
    (a : ℝ) (v : x.H.E) :
    faceClippedUnitary d hd (-a) (faceClippedUnitary d hd a v) = v := by
  simp only [faceClippedUnitary_apply, faceClippedEvolution]
  change (exp ((-a) • (Complex.I • d)) * exp (a • (Complex.I • d))) v = v
  rw [← exp_add_of_commute (((Commute.refl (Complex.I • d)).smul_left (-a)).smul_right a),
    ← add_smul, neg_add_cancel, zero_smul, exp_zero, one_apply_eq_self]

/-- Both signs of a wait on the same bank, using the two prescribed
Haar L² defects for the actual profile of this branch. -/
theorem labCircle_liftPacket_signed_of_stock {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (s : Preset) {v : ℝ → x.H.E} (hv : Continuous v)
    {r : ℕ} {η : ℝ}
    (hFourier : ∀ z : Icc (-S) (4*S), let f := labCircleProfileLp P hS hv z
      ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f - f‖ ≤ η) :
    ∀ (B : DialBank x r) (d : Op x.H)
      (_hd : blockClock B C d s) (hD : IsSelfAdjoint d),
      (∀ z : Icc (-S) (4*S), let f := labCircleProfileLp P hS hv z; ‖f - B.Q.compLp f‖ ≤ η) →
      ∀ (a b : ℝ), a ∈ Icc (-S) (4*S) → b ∈ Icc (-S) (4*S) →
        let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
        ‖faceClippedUnitary ((-S⁻¹ : ℝ) • d)
          (labCircle_rescale_selfAdjoint hD _) (b-a) (u a) - u b‖ ≤
            8 * ‖labCirclePotentialMap C‖ * η * |b-a| / (S * C.weight r) := by
  intro B d hd hD hStock a b ha hb
  have hr := labCircle_liftPacket_of_stock P hS s hv hFourier
  let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
  let K := (-S⁻¹ : ℝ) • d
  let hK : IsSelfAdjoint K := labCircle_rescale_selfAdjoint hD _
  change ‖faceClippedUnitary K hK (b-a) (u a) - u b‖ ≤ _
  rcases le_total a b with hab | hba
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hr B d hd hD hStock a b ha.1 hb.2 hab
  · have he := hr B d hd hD hStock b a hb.1 ha.2 hba
    change ‖u a - faceClippedUnitary K hK (a-b) (u b)‖ ≤ _ at he
    rw [← (faceClippedUnitary K hK (b-a)).norm_map
          (u a - faceClippedUnitary K hK (a-b) (u b)),
        map_sub, show b-a = -(a-b) by ring, labClippedUnitary_reverse] at he
    simpa only [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] using he

/-- Each ordered comparison on a closed interval gives the same norm
error in the reverse direction, with the actual negative elapsed time. -/
theorem labCircle_liftPacket_signed_eventually_of_stock {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (s : Preset) {v : ℝ → x.H.E} (hv : Continuous v)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ (B : DialBank x r) (d : Op x.H)
      (_hd : blockClock B C d s) (hD : IsSelfAdjoint d),
      (∀ z : Icc (-S) (4*S), let f := labCircleProfileLp P hS hv z; ‖f - B.Q.compLp f‖ ≤ η) →
      ∀ (a b : ℝ), a ∈ Icc (-S) (4*S) → b ∈ Icc (-S) (4*S) →
        let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
        ‖faceClippedUnitary ((-S⁻¹ : ℝ) • d)
          (labCircle_rescale_selfAdjoint hD _) (b-a) (u a) - u b‖ ≤
            8 * ‖labCirclePotentialMap C‖ * η * |b-a| / (S * C.weight r) := by
  filter_upwards [labCircleProfile_fourier_eventually P hS hv hη] with r hr
  exact labCircle_liftPacket_signed_of_stock P hS s hv (fun z => (hr z).le)

end QG.Scalar.Laboratory
