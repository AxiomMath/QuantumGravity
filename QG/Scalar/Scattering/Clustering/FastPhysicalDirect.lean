import QG.Scalar.Scattering.Clustering.FastDirect
import QG.Scalar.Scattering.Radial.FastDirectError
import QG.Scalar.Scattering.Clustering.FastShiftInsertion
import QG.Scalar.Scattering.Clustering.FastShiftTrial
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow
import QG.Scalar.Scattering.DatedPackets.FastLowerTest

/-! The direct five-leg estimate on the registered energy map. The sign
of each derivative comes from its own scaled clock. Exchanging the free
origins before conjugation gives the reverse experiment. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w}

set_option maxHeartbeats 1500000 in
theorem Calibrated.fastDirect (h : Calibrated p A f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hgain : LowerGainOrdinaryRows p A) (m : Ends z) : FastFiveDirect m := by
  intro P Q hard F G hF hG hs hg a t ht ε hε
  obtain ⟨D,hD,M,hM,hbound⟩ := fastTrial_window p hard hF hG
  obtain ⟨δ,hδ,htrial⟩ := fastShift_trial p hard hF hG hs hg
  obtain ⟨η,hη,C,hC,hlower⟩ :=
    fastShift_insertion R.low hp h.core h.generator hgain hM
  have hB := R.low.shifts.small.1
  have hthird : 0 < ε / 3 := by positivity
  have hcap : 0 < min η (min (c.mass * R.M.B / 2) 1) :=
    lt_min hη (lt_min (half_pos hB) zero_lt_one)
  have hsmall := fastTrial_scale c hD hδ hcap hthird hC
  obtain ⟨htIn,htOut⟩ := fastDates_both ht
  have hin := fastFive_insert_limit R.low hard hF hG hs hg (t := fun n => (t n).incoming)
    ht.1 false htIn _ hthird
  have hout := fastFive_insert_limit R.low hard hF hG hs hg (t := fun n => (t n).outgoing)
    ht.1 true htOut _ hthird
  have hpos : ∀ᶠ n in atTop, 0 < a n := ht.1.eventually self_mem_nhdsWithin
  filter_upwards [hpos,ht.1.eventually htrial,ht.1.eventually hsmall,hin,hout]
    with n ha hc hscale hi ho u hu v hv
  obtain ⟨b,hb,hb₁,hbD,hη',hr,herror⟩ := hscale
  obtain ⟨heu,hev,hmu,hmv⟩ := hbound (a n) ha u hu v hv
  obtain ⟨hnu,hnv,hsu,hsv,hv'⟩ := hc u hu v hv
  have hlimit := hη'.trans (min_le_right _ _)
  have hlow := (hlimit.trans (min_le_left _ _)).trans_lt (half_lt_self hB)
  have hone := hlimit.trans (min_le_right _ _)
  have hf := fastLower_tested m R h he (rescalePacket (a n) u) (rescalePacket (a n) v)
    (t n) hone hlow heu hev
  have hr' := fastLower_tested m R h he (rescalePacket (a n) v) (rescalePacket (a n) u)
    (t n) hone hlow hev heu
  have hsmall' := hη'.trans (min_le_left _ _)
  rw [← hbD] at heu hev hr hsmall'
  have hshift := hlower hb hb₁ hsmall' hr heu hev hmu hmv hnu hnv hsu hsv hv'
  obtain ⟨y,_,hy,_,hi',_⟩ := hi u hu v hv
  obtain ⟨z,_,hz,_,ho',_⟩ := ho u hu v hv
  have hu' := (hF.1 u hu).2.1
  have hv'' := (hG.1 v hv).2.1
  refine fastDirect_error m u v (a n) (t n) _ _
    (fastTrial_orthogonal p hu' hv'' ha) hi' ho' ?_ ?_
  · rw [hf]
    exact (hshift _ _ _ _ hy hz).trans_lt herror
  · rw [hr', inner_conj_symm]
    exact (hshift _ _ _ _ hz hy).trans_lt herror

end QG.Scalar.Scattering.RadialRegistration
