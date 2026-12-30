import QG.Scalar.Scattering.LowerClock.LowerGainOrdinary
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketDeflection
import QG.Scalar.Scattering.Radial.RadialOrdinaryJump

/-! The large-count reserve is a degree budget imposed before the
smooth fixed point and the final exit widths. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- All four prices are available for the same installed packets. -/
structure RadialReserves {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} (h : FullCollisionCoreBounds p A) : Prop where
  ordinary : OrdinaryBandReserve p A
  frozen : UpperFrozenReserve p A
  rows : LowerOrdinaryRows h.fullSignedPackets A
  gain : LowerGainOrdinaryRows h.fullSignedPackets A

theorem exists_smoothRadialCollision (c : Constants) (T₀ L : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      ∃ T < T₀, ∃ D : SmoothMixedCollision c A T,
        let B := adjusted A D.adjustment
        OrderedChargeEquation c B ∧ ∀ {x : Realized c} (p : Packets x),
          ∃ h : FullCollisionCoreBounds p B, RadialReserves h ∧
            IdentityInjections h.fullSignedRealization ∧
            GeneratorLaw h.fullSignedPackets B true ∧ Ceilings h.fullSignedPackets B ∧
            WindowSeparation B c ∧ DeflectionLaw h.fullSignedPackets B := by
  obtain ⟨R₀,_,hpos₀,hcap₀,hgain⟩ := exists_lowerGainOrdinaryRows_ceiling budget hb
  obtain ⟨R,_,hpos,hcap,hf⟩ := exists_upperFrozenReserve R₀ hpos₀
  obtain ⟨A,hχ,ha,hc,hg',hbump,hzero,hr,hR,hL',T,hT,⟨D⟩⟩ :=
    exists_smoothMixedCollision c T₀ L hT₀ hL R hpos μ contact g hμ hg
  refine ⟨A,hχ,ha,hc,hg',hbump,hzero,hr,fun i => (hR i).trans_le ((hcap i).trans (hcap₀ i)),
    hL',T,hT,D,(D.solution.preparation D.adjustment).2.1,?_⟩
  intro x p
  obtain ⟨_,_,_,ho,hl,h,hi,_⟩ := D.installation p
  exact ⟨h,⟨ho,hf _ (fun i => (hR i).le) p,hl,
    hgain _ (fun i => (hR i).le.trans (hcap i)) h.fullSignedPackets⟩,hi,D.physical_collision h⟩

end QG.Scalar.Scattering
