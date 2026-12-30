import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarMove
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesGraph

/-! The ordered Komar endpoint identity for the actual signed Green moves on the seed cone. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param movePoints lie)
open QG.Canonical.Null (polarGauge)
open QG.Canonical.ProperChange (RegularOn)
open QG.Scalar.Integration (SmoothSpatialCurrentDirection)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
open private seedStokes_signedRegular seedStokes_metric_entries seedStokes_ADM seedStokes_signedEuler
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedKomar_move_sub (g : Metric4) (φ : Function4) (u : Source) (X : Four → Four) :
    movePoints g φ u X - u = movePoints g φ (0,0) X := by
  apply Prod.ext
  · funext p
    change (u.1 p + lie g X p) - u.1 p = 0 + lie g X p
    abel
  · funext p
    change u.2 p + fderiv ℝ φ p (X p) - u.2 p = 0 + fderiv ℝ φ p (X p)
    abel

/-- The graph data can be taken directly from `stokes_upperGraph` or `signedGreen_puncturedStokes`.
Each perturbation and its polar move are the literal signed Green fields in Cartesian ADM coordinates.
The common orientation factor can be taken to be one for the Stokes graph integral. -/
theorem SeedDiamondRawInputs.signedGreen_twoGauges_graph_endpoints
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source},
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∀ {Xs Xc : Four → Four},
      let u := A₁ - R₁
      let v := A₂ - R₂
      let u' := movePoints D.g D.field u Xs
      let v' := movePoints D.g D.field v Xc
      polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
      ∀ {V : Set ℝ} {T : ℝ → ℝ}, IsOpen V → Icc 0 b ⊆ V → ContDiffOn ℝ 2 T V →
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ b → ∀ ε : ℝ,
        let f : Function3 := fun y => T ‖y‖
        let ann := ball (0 : Space3) b \ ball 0 δ
        let flux (a d : Source) := ε * (∫ y in ann,
          seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c D.g D.field a d) y)
        let charge (a : Source) (X : Four → Four) :=
          let K := faceKomarCutDensity c D.g D.field a X
          ε * seedKomarGraphCharge f K b - ε * seedKomarGraphCharge f K δ
        flux u' v' = flux u v + charge u Xc - charge v' Xs := by
  intro D J₁ J₂ R₁ R₂ A₁ A₂ hR₁ hA₁ hR₂ hA₂ Xs Xc u v u' v' hs hc V T hV hI hT hGraph δ hδ hδb ε
  let S := seedRicciPhysicalPatch D
  let B : Set Four := Prod.fst ⁻¹' D.slab
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hgeom := P.seedRicciPhysicalPatch_geometry hχ hz
  have hB : IsOpen B := D.regular.1.preimage continuous_fst
  have hSub : S ⊆ B := by
    intro p hp
    obtain ⟨a,ha,n,_,rfl⟩ := (hgeom p).mp hp
    have h := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha)
    exact P.date a ⟨h.1,h.2.1⟩
  have hReg : RegularOn (D.g,D.field) S :=
    ⟨fun i j n => ((wardBackground_smooth D i j).mono hSub).of_le (by simp),
      fun n => ((QG.Scalar.Measurements.Stations.station_scalar_smooth D).mono hSub).of_le (by simp),
      fun p hp => ⟨original_symm (D := D) p (hSub hp),
        (seedStokes_ADM D p (hSub hp)).1,
        QG.Scalar.Measurements.Stations.station_metric_det D p (hSub hp)⟩⟩
  have hU : SmoothSpatialCurrentDirection u S := by
    obtain ⟨hM,hφ,hSym⟩ := seedStokes_signedRegular D hR₁ hA₁
    exact ⟨fun i j => (seedStokes_metric_entries hB hM i j).mono hSub, hφ.mono hSub,
      fun p hp => hSym p (hSub hp)⟩
  have hW : SmoothSpatialCurrentDirection v S := by
    obtain ⟨hM,hφ,hSym⟩ := seedStokes_signedRegular D hR₂ hA₂
    exact ⟨fun i j => (seedStokes_metric_entries hB hM i j).mono hSub, hφ.mono hSub,
      fun p hp => hSym p (hSub hp)⟩
  obtain ⟨_,_,_,hUM,hUφ,hUSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR₁ hA₁ hs
  obtain ⟨_,_,_,hVM,hVφ,hVSym,hVE⟩ := P.signedGreen_bondiEuler hχ hz hR₂ hA₂ hc
  have hU' : SmoothSpatialCurrentDirection u' S := ⟨hUM,hUφ,hUSym⟩
  have hV' : SmoothSpatialCurrentDirection v' S := ⟨hVM,hVφ,hVSym⟩
  have hX {X : Four → Four} {w : Source} (h : polarGauge D.q D.patch X w) :
      ContDiffOn ℝ ∞ X S := by
    apply contDiffOn_infty.mpr
    intro n p hp
    obtain ⟨a,ha,k,hk,rfl⟩ := (hgeom p).mp hp
    exact (h.1 a ha k hk n).contDiffWithinAt
  have hBand (y : Space3) (hy : y ∈ closedBall (0 : Space3) b \ ball 0 δ) : (T ‖y‖,y) ∈ S := by
    have hyLow : δ ≤ ‖y‖ := le_of_not_gt fun h => hy.2 (by simpa only [mem_ball,dist_zero_right] using h)
    obtain ⟨s,hs,hq⟩ := (hGraph ‖y‖ ⟨norm_nonneg _,mem_closedBall_zero_iff.mp hy.1⟩).2
    have hs' : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h => ?_
      subst s
      have hZero : ‖y‖ = 0 := (congrArg Prod.snd hq).symm.trans (congrArg Prod.snd P.tip)
      exact hδ.not_ge (hZero ▸ hyLow)
    change (T ‖y‖, ‖y‖) ∈ D.q '' D.patch
    exact ⟨(0,s),show (0,s) ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ⟨P.zero_u,P.arc hs,hs'⟩,hq⟩
  have hPoint (y : Space3) (hy : y ∈ ball (0 : Space3) b \ ball 0 δ) : (T ‖y‖,y) ∈ S :=
    hBand y ⟨ball_subset_closedBall hy.1,hy.2⟩
  have hSol (y : Space3) (hy : y ∈ ball (0 : Space3) b \ ball 0 δ) :
      fieldEq c D.g D.field (T ‖y‖,y) = 0 := facePast_originalFieldEq (D := D) (hSub (hPoint y hy))
  have hLinU (y : Space3) (hy : y ∈ ball (0 : Space3) b \ ball 0 δ) :
      (covariantEulerVariation c D.g D.field u).1 (T ‖y‖,y) = 0 :=
    congrArg Prod.fst (seedStokes_signedEuler D hR₁ hA₁ (hSub (hPoint y hy))).deriv
  have hLinV' (y : Space3) (hy : y ∈ ball (0 : Space3) b \ ball 0 δ) :
      (covariantEulerVariation c D.g D.field v').1 (T ‖y‖,y) = 0 :=
    congrArg Prod.fst (hVE (T ‖y‖,y) (hPoint y hy)).1.deriv
  have hMove (w : Source) (X : Four → Four) :
      EqOn (movePoints D.g D.field w X - w).1 (movePoints D.g D.field (0,0) X).1 S ∧
      EqOn (movePoints D.g D.field w X - w).2 (movePoints D.g D.field (0,0) X).2 S := by
    rw [seedKomar_move_sub]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact seedLagrangeCurrent_twoGauges_graph_endpoints hS hReg hU hW hU' hV' (hX hc) (hX hs)
    (hMove v Xc) (hMove u Xs) hV hT hδ hδb (fun _ hr => hI ⟨hδ.le.trans hr.1,hr.2⟩)
    hBand hSol hLinU hLinV' ε

end QG.Scalar.Laboratory
