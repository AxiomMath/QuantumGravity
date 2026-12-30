import QG.Scalar.Scattering.Reserves.FieldPolarClass
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite

/-! The exact overlap cut and polar in the positive physical momentum bundle. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Recognition QG.Scalar.Binding
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering

open UpperClock
open BindingSourceBundle (InternalFibre MomentumBundle)
open private toPhysicalMomentum toPhysicalMomentum_positive
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite
open private withoutVacuum from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
open private overlapDiskHom overlapDiskHom_continuous overlapDiskHom_tendsto from QG.Scalar.Scattering.Reserves.FieldPolarClass
open private Disk fitTest from QG.Scalar.Scattering.Reserves.MeasuredOverlapPolar
open private overlapResolution overlapResolution_coordinate overlapInverseRoot overlapInverseRoot_bb
  overlap_selfAdjoint overlapEvent from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar

variable {c : Constants} {x : Realized c}

private abbrev FibreOp := Op internalFibreHilbert

private def PolarBundleRep (x : Realized c) (A : Op x.H) (B : Space3 → FibreOp) : Prop :=
  ∀ v : x.H.E, ∀ᵐ P : Space3 ∂volume,
    toPhysicalMomentum x (A v) P = B P (toPhysicalMomentum x v P)

private theorem PolarBundleRep.of_restrict (A : Op x.H)
    (hA : Commute A (x.F.number.P {(0 : ℝ)})) (B : Space3 → FibreOp)
    (hrep : ∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x A hA) w
      =ᵐ[volume] fun P => B P (w P)) : PolarBundleRep x A B := by
  intro v
  let N := x.F.number.P {(0 : ℝ)}
  have h : withoutVacuum (A v) = trialPositiveRestrict x A hA (withoutVacuum v) := by
    apply Subtype.ext
    change A v - N (A v) = A (v - N v)
    have he : N (A v) = A (N v) := DFunLike.congr_fun hA.symm.eq v
    rw [map_sub, he]
  change ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x (withoutVacuum (A v)) P =
    B P (toPhysicalMomentum x v P)
  rw [h, ← trialBundleLift_apply]
  exact hrep (toPhysicalMomentum x v)

private theorem PolarBundleRep.one : PolarBundleRep x 1 (fun _ => 1) := by
  intro v
  exact ae_of_all _ fun P => by rw [one_apply_eq_self, one_apply_eq_self]

private theorem PolarBundleRep.smul (z : ℂ) {A : Op x.H} {B : Space3 → FibreOp}
    (hA : PolarBundleRep x A B) : PolarBundleRep x (z • A) (fun P => z • B P) := by
  intro v
  let w := toPhysicalMomentum x (A v)
  have hw : toPhysicalMomentum x ((z • A) v) = z • w := map_smul _ z _
  filter_upwards [hA v, Lp.coeFn_smul z w] with P hP hs
  rw [hw, hs, Pi.smul_apply, hP, smul_apply]

private theorem PolarBundleRep.add {A S : Op x.H} {B D : Space3 → FibreOp}
    (hA : PolarBundleRep x A B) (hS : PolarBundleRep x S D) :
    PolarBundleRep x (A + S) (fun P => B P + D P) := by
  intro v
  let J := toPhysicalMomentum x
  have hv : J ((A + S) v) = J (A v) + J (S v) := map_add _ _ _
  filter_upwards [hA v, hS v, Lp.coeFn_add (J (A v)) (J (S v))] with P ha hs hP
  rw [hv, hP, Pi.add_apply, ha, hs, add_apply]

private theorem PolarBundleRep.mul {A S : Op x.H} {B D : Space3 → FibreOp}
    (hA : PolarBundleRep x A B) (hS : PolarBundleRep x S D) :
    PolarBundleRep x (A * S) (fun P => B P * D P) := by
  intro v
  filter_upwards [hA (S v), hS v] with P ha hs
  change toPhysicalMomentum x (A (S v)) P = B P (D P (toPhysicalMomentum x v P))
  rw [ha, hs]

private theorem PolarBundleRep.tendsto {A : ℕ → Op x.H} {B : ℕ → Space3 → FibreOp}
    {S : Op x.H} {D : Space3 → FibreOp} (hrep : ∀ n, PolarBundleRep x (A n) (B n))
    (hA : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (S v)))
    (hB : ∀ P w, Tendsto (fun n => B n P w) atTop (𝓝 (D P w))) :
    PolarBundleRep x S D := by
  intro v
  let J := toPhysicalMomentum x
  have hJ := (J.continuous.tendsto (S v)).comp (hA v)
  obtain ⟨σ, hσ, hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
  filter_upwards [hPoint, ae_all_iff.mpr (fun n => hrep (σ n) v)] with P hp he
  exact tendsto_nhds_unique_of_forall hp ((hB P (J v P)).comp hσ.tendsto_atTop) he

private theorem overlapDiskHom_bundle (T U : Op x.H) (X Z : Space3 → FibreOp)
    (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U)
    (hX : ∀ P, CellFrame.IsProjection (X P)) (hZ : ∀ P, CellFrame.IsProjection (Z P))
    (hTrep : PolarBundleRep x T X) (hUrep : PolarBundleRep x U Z) (f : C(Disk, ℂ)) :
    PolarBundleRep x (overlapDiskHom T U hT hU f) (fun P => overlapDiskHom (X P) (Z P) (hX P) (hZ P) f) := by
  let A := overlapDiskHom T U hT hU
  let B (P : Space3) := overlapDiskHom (X P) (Z P) (hX P) (hZ P)
  have hCoordA : A (.restrict Disk (.id ℂ)) = T * U * T := overlapResolution_coordinate T U hT hU
  have hCoordB (P : Space3) : B P (.restrict Disk (.id ℂ)) = X P * Z P * X P :=
    overlapResolution_coordinate (X P) (Z P) (hX P) (hZ P)
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hClosed : IsClosed {g | PolarBundleRep x (A g) (fun P => B P g)} := by
    apply isSeqClosed_iff_isClosed.mp
    intro g f hg hgf
    refine PolarBundleRep.tendsto (fun n => hg n) (fun v => ?_) (fun P w => ?_)
    · exact (((ContinuousLinearMap.apply ℂ x.H.E v).continuous.comp
        (overlapDiskHom_continuous T U hT hU)).tendsto f).comp hgf
    · exact (((ContinuousLinearMap.apply ℂ InternalFibre w).continuous.comp
        (overlapDiskHom_continuous (X P) (Z P) (hX P) (hZ P))).tendsto f).comp hgf
  have h (g : C(Disk, ℂ)) : PolarBundleRep x (A g) (fun P => B P g) := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const z =>
      change PolarBundleRep x (A (algebraMap ℂ _ z)) (fun P => B P (algebraMap ℂ _ z))
      simp only [AlgHomClass.commutes]
      simpa only [Algebra.algebraMap_eq_smul_one] using (PolarBundleRep.one (x := x)).smul z
    | id => simpa only [hCoordA, hCoordB] using (hTrep.mul hUrep).mul hTrep
    | star_id =>
      simpa only [map_star, hCoordA, hCoordB, (overlap_selfAdjoint T U hT hU).star_eq,
        fun P => (overlap_selfAdjoint (X P) (Z P) (hX P) (hZ P)).star_eq]
        using (hTrep.mul hUrep).mul hTrep
    | add g f hg hf => simpa only [map_add] using hg.add hf
    | mul g f hg hf => simpa only [map_mul] using hg.mul hf
    | frequently _ hf => exact hClosed.mem_of_frequently_of_tendsto hf tendsto_id
  exact h f

private def overlapRoot {H : Hilbert} (T U : Op H) (hT : CellFrame.IsProjection T)
    (hU : CellFrame.IsProjection U) (a : ℝ) : Op H :=
  (overlapResolution T U hT hU).bounded (overlapInverseRoot a)

private theorem overlapRoot_selfAdjoint {H : Hilbert} (T U : Op H)
    (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U) {a : ℝ} (ha : 0 < a) :
    star (overlapRoot T U hT hU a) = overlapRoot T U hT hU a := by
  change (overlapRoot T U hT hU a).adjoint = _
  unfold overlapRoot
  rw [boundedAdj _ (overlapInverseRoot_bb ha)]
  congr 1
  funext z
  change conj (overlapInverseRoot a z) = overlapInverseRoot a z
  by_cases h : z ∈ overlapEvent a
  · rw [overlapInverseRoot, ite_eq_left h, Complex.conj_ofReal]
  · rw [overlapInverseRoot, ite_eq_right h, map_zero]

private theorem goodOverlap_root_product {H : Hilbert} (T U : Op H)
    (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U) {a : ℝ} (ha : 0 < a) :
    goodOverlap T U hT hU a =
      overlapRoot T U hT hU a * (T * U * T) * overlapRoot T U hT hU a := by
  let C := overlapRoot T U hT hU a
  rw [← fittedPartial_initial T U hT hU ha]
  change star (U * T * C) * (U * T * C) = C * (T * U * T) * C
  have hC : star C = C := overlapRoot_selfAdjoint T U hT hU ha
  rw [star_mul, star_mul, hC, hT.1.star_eq, hU.1.star_eq]
  calc
    _ = C * (T * (U * U) * T) * C := by simp only [mul_assoc]
    _ = _ := by rw [hU.2]

private theorem overlap_bundle (T U : Op x.H) (X Z : Space3 → FibreOp)
    (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U)
    (hX : ∀ P, CellFrame.IsProjection (X P)) (hZ : ∀ P, CellFrame.IsProjection (Z P))
    (hTrep : PolarBundleRep x T X) (hUrep : PolarBundleRep x U Z) {a : ℝ} (ha : 0 < a) :
    PolarBundleRep x (goodOverlap T U hT hU a) (fun P => goodOverlap (X P) (Z P) (hX P) (hZ P) a) ∧
      PolarBundleRep x (fittedPartial T U hT hU a) (fun P => fittedPartial (X P) (Z P) (hX P) (hZ P) a) := by
  have hRoot : PolarBundleRep x (overlapRoot T U hT hU a)
      (fun P => overlapRoot (X P) (Z P) (hX P) (hZ P) a) :=
    PolarBundleRep.tendsto (fun n => overlapDiskHom_bundle T U X Z hT hU hX hZ hTrep hUrep (fitTest a ha n))
      (overlapDiskHom_tendsto T U hT hU ha)
      (fun P => overlapDiskHom_tendsto (X P) (Z P) (hX P) (hZ P) ha)
  refine ⟨?_, (hUrep.mul hTrep).mul hRoot⟩
  simpa only [goodOverlap_root_product T U hT hU ha,
    fun P => goodOverlap_root_product (X P) (Z P) (hX P) (hZ P) ha] using
    (hRoot.mul ((hTrep.mul hUrep).mul hTrep)).mul hRoot

set_option maxHeartbeats 1000000 in
/-- Disintegrate the exact overlap cut and partial isometry on the positive
physical Fock bundle. The field representatives need only act almost everywhere. -/
theorem fieldPolarBundle (x : Realized c) (T U : Op x.H)
    (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U)
    (hTN : Commute T (x.F.number.P {(0 : ℝ)})) (hUN : Commute U (x.F.number.P {(0 : ℝ)}))
    (X Z : Space3 → Op internalFibreHilbert)
    (hProj : ∀ᵐ P : Space3 ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P))
    (hXrep : ∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hTN) w
      =ᵐ[volume] fun P => X P (w P))
    (hZrep : ∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x U hUN) w
      =ᵐ[volume] fun P => Z P (w P)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let Q := goodOverlap T U hT hU a
    let B := fittedPartial T U hT hU a
    ∃ (hQ : Commute Q (x.F.number.P {(0 : ℝ)})) (hB : Commute B (x.F.number.P {(0 : ℝ)})),
      ∃ q b : Space3 → Op internalFibreHilbert,
        (∀ v : trialPositive x, trialPositiveBundle x (trialPositiveRestrict x Q hQ v) =ᵐ[volume]
          fun P => q P (trialPositiveBundle x v P)) ∧
        (∀ v : trialPositive x, trialPositiveBundle x (trialPositiveRestrict x B hB v) =ᵐ[volume]
          fun P => b P (trialPositiveBundle x v P)) ∧
        ∀ᵐ P : Space3 ∂volume,
          ∃ (hX : CellFrame.IsProjection (X P)) (hZ : CellFrame.IsProjection (Z P)),
            q P = goodOverlap (X P) (Z P) hX hZ a ∧
            b P = fittedPartial (X P) (Z P) hX hZ a := by
  let N := x.F.number.P {(0 : ℝ)}
  let Q := goodOverlap T U hT hU a
  let B := fittedPartial T U hT hU a
  have hm := measurableSet_singleton (0 : ℝ)
  have hN : IsStarProjection N := by
    refine ⟨?_, x.F.number.symm _ hm⟩
    change x.F.number.P {(0 : ℝ)} * x.F.number.P {(0 : ℝ)} = x.F.number.P {(0 : ℝ)}
    rw [← x.F.number.inter _ _ hm hm, inter_self]
  obtain ⟨hQ, hB⟩ := fittedPartial_commutes_class T U hT hU N hN hTN hUN ha.1
  refine ⟨hQ, hB, ?_⟩
  let normalize (F : Space3 → FibreOp) (P : Space3) := if IsStarProjection (F P) then F P else 0
  have hn (F : Space3 → FibreOp) (P : Space3) : CellFrame.IsProjection (normalize F P) := by
    by_cases h : IsStarProjection (F P)
    · simpa only [normalize, ite_eq_left h] using (show CellFrame.IsProjection (F P) from ⟨h.2, h.1.eq⟩)
    · have hz := IsStarProjection.zero FibreOp
      simpa only [normalize, ite_eq_right h] using (show CellFrame.IsProjection (0 : FibreOp) from ⟨hz.2, hz.1.eq⟩)
  have hNormRep {A : Op x.H} {F : Space3 → FibreOp} (hRep : PolarBundleRep x A F)
      (hF : ∀ᵐ P : Space3 ∂volume, IsStarProjection (F P)) : PolarBundleRep x A (normalize F) := by
    intro v
    filter_upwards [hRep v, hF] with P hv hp
    rwa [show normalize F P = F P from ite_eq_left hp]
  have hT' := hNormRep (PolarBundleRep.of_restrict T hTN X hXrep) (hProj.mono fun _ h => h.1)
  have hU' := hNormRep (PolarBundleRep.of_restrict U hUN Z hZrep) (hProj.mono fun _ h => h.2)
  obtain ⟨hq, hb⟩ :=
    overlap_bundle T U (normalize X) (normalize Z) hT hU (hn X) (hn Z) hT' hU' ha.1
  have hp {A : Op x.H} (hA : Commute A N) {F : Space3 → FibreOp} (h : PolarBundleRep x A F)
      (v : trialPositive x) : trialPositiveBundle x (trialPositiveRestrict x A hA v) =ᵐ[volume]
        fun P => F P (trialPositiveBundle x v P) := by
    have hval : toPhysicalMomentum x (A v.val) = trialPositiveBundle x (trialPositiveRestrict x A hA v) :=
      toPhysicalMomentum_positive (trialPositiveRestrict x A hA v)
    filter_upwards [h v.val] with P hP
    rwa [hval, toPhysicalMomentum_positive v] at hP
  refine ⟨_, _, hp hQ hq, hp hB hb, ?_⟩
  filter_upwards [hProj] with P hp
  let hX : CellFrame.IsProjection (X P) := ⟨hp.1.2, hp.1.1.eq⟩
  let hZ : CellFrame.IsProjection (Z P) := ⟨hp.2.2, hp.2.1.eq⟩
  have hEq (A U A' U' : FibreOp) (hA : CellFrame.IsProjection A) (hU : CellFrame.IsProjection U)
      (hA' : CellFrame.IsProjection A') (hU' : CellFrame.IsProjection U')
      (heA : A = A') (heU : U = U') :
      goodOverlap A U hA hU a = goodOverlap A' U' hA' hU' a ∧
        fittedPartial A U hA hU a = fittedPartial A' U' hA' hU' a := by
    subst A'
    subst U'
    exact ⟨rfl, rfl⟩
  exact ⟨hX, hZ, hEq _ _ _ _ (hn X P) (hn Z P) hX hZ (ite_eq_left hp.1) (ite_eq_left hp.2)⟩

end QG.Scalar.Scattering
