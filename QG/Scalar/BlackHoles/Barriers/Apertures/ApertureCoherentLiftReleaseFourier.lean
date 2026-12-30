import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftReleased
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentTransfersCutoff

/-! Opening and released Fourier columns on the canonical system interfaces. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open QG.Canonical.ReleasedColumn
open scoped Classical

namespace QG.Scalar.Barriers.ApertureCoherentLift

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {e : ℝ}
  {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
  {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
  {sample : Bool → ℝ → Measure Front.Fine}
  (A : OnSystem B e input vac promptShape rows sample)
  (R : ℝ) (hR : 0 < R) (t : ℝ)

/-- On every valid release label, the specified pair action determines the
positive release field on the complete carrier. -/
theorem system_releasedFibre (q : Front.Fine) (u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X)) :
    let l := atAge q t u X
    (A.releasedField R hR t true).fibre (q,u,X) =
      releasedFibre A.incident X ((A.placement R).travel l.1)
        ((A.row R hR l hl q.2.2).modulated u) (analyse_surjective_of_releasedOn X A R hR t q u hl) := by
  dsimp only
  let lhs := (A.releasedField R hR t true).fibre (q,u,X)
  let rhs := releasedFibre A.incident X ((A.placement R).travel (atAge q t u X).1)
    ((A.row R hR (atAge q t u X) hl q.2.2).modulated u)
    (analyse_surjective_of_releasedOn X A R hR t q u hl)
  have he : lhs.toContinuousLinearMap = rhs.toContinuousLinearMap := by
    apply onTotal (QG.Witness.pairTotal (A.placement R).residual)
    rintro ⟨a,z⟩
    exact (A.releasedOn R hR t q u X hl a z).trans
      (releasedFibre_onPair A.incident X ((A.placement R).travel (atAge q t u X).1)
        ((A.row R hR (atAge q t u X) hl q.2.2).modulated u)
        (analyse_surjective_of_releasedOn X A R hR t q u hl) a z).symm
  change lhs = rhs
  apply LinearIsometry.ext
  intro v
  exact DFunLike.congr_fun he v

/-- If the row uses these arms, its actual opening column equals the
canonical frozen operator on every incident vector. -/
theorem system_openingColumn (q : Front.Fine) (u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X))
    {P : Hilbert} {spare : Channel x.H P}
    (W : PhysicalSplit (A.row R hR (atAge q t u X) hl q.2.2).flight.arms spare) :
    openingColumn W A.incident (A.row R hR (atAge q t u X) hl q.2.2) rfl =
      A.frozen (QG.Canonical.SpatialInput.oldLabel q) := by
  apply LinearIsometry.ext
  intro v
  let row := A.row R hR (atAge q t u X) hl q.2.2
  let age := IdleLaw.opens (IdleLaw.key (atAge q t u X))
  let v₀ := (A.incident.identify X).symm v
  have h : openingColumn W A.incident row rfl (A.incident.identify X v₀) =
      row.phase age • row.flight.applyConverted (promptShape (atAge q t u X) q.2.2) age v₀ :=
    openingColumn_identify W A.incident row rfl v₀
  have hv : row.phase age • row.flight.applyConverted (promptShape (atAge q t u X) q.2.2) age v₀ =
      A.frozen (QG.Canonical.SpatialInput.oldLabel q) (A.incident.identify X v₀) :=
    A.frozenAt R hR q t u X hl v₀
  have he : A.incident.identify X v₀ = v := (A.incident.identify X).apply_symm_apply v
  rw [he] at h hv
  exact h.trans hv

/-- On compact positive sections, the completed whole map is literally the
prescribed window and centre Fourier transform of the released section. -/
theorem system_whole_compact {g : ReleaseIndex → x.H.E}
    (hg : MemLp g 2 ((A.placement R).labelMeasure.prod volume)) (N : ℕ)
    (hN : ∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → g (q,u,X) = 0) :
    A.whole R hR t true (hg.toLp g) =ᵐ[(A.placement R).labelMeasure.prod volume]
      releaseFourier A.bump (A.placement R).shear (fun p => (A.releasedField R hR t true).fibre p (g p)) := by
  let W := A.releasedField R hR t true
  let ν := (A.placement R).labelMeasure.prod (volume : Measure (ℝ × Space3))
  let q := fun p => W.fibre p (g p)
  have hq : MemLp q 2 ν := W.apply_memLp hg
  have he : W.lift ν (hg.toLp g) = hq.toLp q :=
    Lp.ext ((W.lift_section hg).trans hq.coeFn_toLp.symm)
  change A.fourier R true (W.lift ν (hg.toLp g)) =ᵐ[_] releaseFourier A.bump (A.placement R).shear q
  rw [he]
  apply A.fourierCompact R q hq N
  intro p u X h
  change W.fibre (p,u,X) (g (p,u,X)) = 0
  rw [hN p u X h, map_zero]

end QG.Scalar.Barriers.ApertureCoherentLift
