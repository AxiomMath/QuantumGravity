import QG.Scalar.Scattering.Reserves.FieldPolarBundle
import QG.Scalar.Scattering.Reserves.FieldPolarDefect
import QG.Scalar.Scattering.Transport.FieldReserveFibre
import QG.Scalar.Scattering.Reserves.PhysicalDirectionInstalledMap

/-! The two opposite reserve support identities on the actual fitted count cut. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering
open RadialDelay UpperClock LogMass
open BindingSourceBundle (InternalFibre)
open QG.Scalar.Integration (upperCountClass)
open private PolarBundleRep PolarBundleRep.of_restrict PolarBundleRep.mul
  from QG.Scalar.Scattering.Reserves.FieldPolarBundle
open private toPhysicalMomentum toPhysicalMomentum_positive
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite
open private withoutVacuum from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame

local notation "K" => internalFibreHilbert

variable {c : Constants} {x : Realized c}
  {A D : Op x.H} {F H : Space3 → Op K}

private theorem polarRep_positive (hA : Commute A (x.F.number.P {(0 : ℝ)}))
    (h : ∀ v, trialPositiveBundle x (trialPositiveRestrict x A hA v) =ᵐ[volume]
      fun P => F P (trialPositiveBundle x v P)) : PolarBundleRep x A F := by
  intro v
  have hv : withoutVacuum (A v) = trialPositiveRestrict x A hA (withoutVacuum v) := by
    apply Subtype.ext
    let N := x.F.number.P {(0 : ℝ)}
    change A v - N (A v) = A (v - N v)
    rw [map_sub, show N (A v) = A (N v) from DFunLike.congr_fun hA.symm.eq v]
  change ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x (withoutVacuum (A v)) P =
    F P (trialPositiveBundle x (withoutVacuum v) P)
  rw [hv]
  exact h (withoutVacuum v)

private theorem polarRep_sub (hA : PolarBundleRep x A F) (hD : PolarBundleRep x D H) :
    PolarBundleRep x (A - D) (fun P => F P - H P) := by
  intro v
  let J := toPhysicalMomentum x
  have hv : J ((A-D) v) = J (A v) - J (D v) := map_sub _ _ _
  filter_upwards [hA v, hD v, Lp.coeFn_sub (J (A v)) (J (D v))] with P ha hd hp
  rw [hv, hp, Pi.sub_apply, ha, hd, sub_apply]

private theorem polarRep_eq (hA : PolarBundleRep x A F) (hD : PolarBundleRep x D H)
    (ha : x.F.number.P {(0 : ℝ)} * A = 0) (hd : x.F.number.P {(0 : ℝ)} * D = 0)
    (he : F =ᵐ[volume] H) : A = D := by
  apply ContinuousLinearMap.ext
  intro v
  let u : trialPositive x := ⟨A v, DFunLike.congr_fun ha v⟩
  let w : trialPositive x := ⟨D v, DFunLike.congr_fun hd v⟩
  suffices h : trialPositiveBundle x u = trialPositiveBundle x w from
    congrArg Subtype.val ((trialPositiveBundle x).injective h)
  rw [← toPhysicalMomentum_positive, ← toPhysicalMomentum_positive]
  apply Lp.ext
  filter_upwards [hA v, hD v, he] with P h₁ h₂ hP
  exact h₁.trans ((congrArg (fun T : Op K => T (toPhysicalMomentum x v P)) hP).trans h₂.symm)

set_option maxHeartbeats 1300000 in
/-- The discarded column of the installed splice lands in the specified
radial lane. On the good cut the deviation from the full polar factors
through the original reserve projection on the input. -/
theorem fieldPhysicalPolar (x : Realized c) {M : UpperMesh} (d : Design c M)
    (C : CellReserve.Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres)
    (A : CellRegion.Data x d.windows C.a C.trialPower) (J : Spectral x.H Four)
    (j : ℕ) (m : Option ℕ) (hj : C.active j)
    (hm : m.elim True (fun n => (C.d j)^8 < (n : ℝ))) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (W : Op x.H) (hW : InstalledFittedPolar d (physicalReserveData x C ϑ hres) A J j m a W) :
    let V := physicalReserveData x C ϑ hres
    let T := fittedProjection d V A * upperCountClass x C j m * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x C j m * cellProjection x M j
    ∀ (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U),
      let Q := goodOverlap T U hT hU a
      let B := fittedPartial T U hT hU a
      let S := m.elim (V.R4 j) (V.Rlarge j)
      S * (W * (T - Q)) = W * (T - Q) ∧ (W * Q - B) * V.R j = W * Q - B := by
  intro V T U hT hU Q B S
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let N := x.F.number.P {(0 : ℝ)}
  obtain ⟨G,X,Z,L,Q₀,B₀,_,_,_,_,hw,hClasses,hTN,hUN,hWN,_,_,hu,hProj,hX,hZ,hG,_⟩ := hW
  obtain ⟨Y,hSN,_,hs,hY,hLane⟩ := exists_fieldReserveFibre x C ϑ hres j m hj hm
  obtain ⟨hQN,hBN,q,b,hq,hb,hPolar⟩ := fieldPolarBundle x T U hT hU hTN hUN X Z hProj hX hZ ha
  have hDefect : ∀ᵐ P : Space3 ∂volume,
      Y P * (G P * (X P - q P)) = G P * (X P - q P) ∧
      (G P * q P - b P) * Y P = G P * q P - b P := by
    filter_upwards [hLane, hClasses, hPolar] with P hL hC hP
    obtain ⟨hx,hz,eq,eb⟩ := hP
    rw [eq,eb]
    apply fieldPolarDefect P _ _ _ _ hx hz hL.1 ha
    intro s odd D
    obtain ⟨hp,hg,hl,_,_,_,hgq,hr⟩ := hC s odd
    exact ⟨_,Q₀ s odd P,B₀ s odd P,L s odd P,hL.2 s odd,hp,hg,hl,hgq,hr⟩
  change Commute S N at hSN
  change S * V.R j = S at hs
  have hNW : N * W = 0 := hWN.symm.eq.trans hw
  have hNU : N * U = 0 := hUN.symm.eq.trans hu
  have hNB : N * B = 0 := by
    have huB : U * B = B := fittedPartial_final_le T U hT hU a
    rw [← huB, ← mul_assoc, hNU, zero_mul]
  have hs' : PolarBundleRep x S Y := PolarBundleRep.of_restrict S hSN Y hY
  have ht' : PolarBundleRep x T X := PolarBundleRep.of_restrict T hTN X hX
  have hw' : PolarBundleRep x W G := polarRep_positive hWN hG
  have hq' : PolarBundleRep x Q q := polarRep_positive hQN hq
  have hb' : PolarBundleRep x B b := polarRep_positive hBN hb
  have hDiscard := PolarBundleRep.mul hw' (polarRep_sub ht' hq')
  have hError := polarRep_sub (PolarBundleRep.mul hw' hq') hb'
  constructor
  · have hz : N * (W * (T - Q)) = 0 := by rw [← mul_assoc, hNW, zero_mul]
    exact polarRep_eq (PolarBundleRep.mul hs' hDiscard) hDiscard
      (by rw [← mul_assoc, hSN.symm.eq, mul_assoc, hz, mul_zero]) hz (hDefect.mono fun _ h => h.1)
  · have hz : N * (W * Q - B) = 0 := by rw [mul_sub, ← mul_assoc, hNW, zero_mul, hNB, sub_self]
    have hr : (W * Q - B) * S = W * Q - B := polarRep_eq (PolarBundleRep.mul hError hs') hError
      (by rw [← mul_assoc, hz, zero_mul]) hz (hDefect.mono fun _ h => h.2)
    calc
      _ = (W * Q - B) * S * V.R j := congrArg (· * V.R j) hr.symm
      _ = _ := by rw [mul_assoc, hs, hr]

end QG.Scalar.Scattering
