import QG.Scalar.Scattering.PairComparison.PairClockSplice
import QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
import QG.Scalar.Scattering.Radial.RadialMotionLower
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Finite entries and radial covariance of the pair lower clock. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialForms LowerClock

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {w : ℕ → Option ℝ} {d : ActiveBands.Data} {B : ℝ}

theorem PairClockCorrection.entries (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {g : GeneratorLaw p A false}
    {T : Carrier x ϑ w} (R : PairClockCorrection g T d B) (hT : star T.op = -T.op) :
    (pairClockFlow p A hA T hT B R.V R.skew).entries (pairClockSplice p A ϑ d B T.op) := by
  intro N D u v y hu hv hNu hNv hy
  let u' : collisionCoreSubmodule x := ⟨u, N, D, hu, hNu⟩
  let v' : collisionCoreSubmodule x := ⟨v, N, D, hv, hNv⟩
  have hU : (gateCore B u' : x.H.E) = cut x B N u :=
    (cut_eq_gate_of_finiteCount x B hNu).symm
  have hV : (gateCore B v' : x.H.E) = cut x B N v :=
    (cut_eq_gate_of_finiteCount x B hNv).symm
  have hall := totalAction_entry g T B u' v'
  have hin : totalEntry x (totalRadial T B) (cut x B N u) (cut x B N v)
      ⟪(gateCore B v' : x.H.E), totalAction g T B (gateCore B u')⟫_ℂ := by
    nth_rewrite 1 [← hU, ← hV]
    exact totalAction_entry g T B (gateCore B u') (gateCore B v')
  let entry := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ x.H.E u)
  have hsum : HasSum (fun b => band p A ϑ d (2*b+1) N (cut x B N u) (cut x B N v))
      ⟪v, R.bands.op u⟫_ℂ :=
    (entry.hasSum R.bands.hasSum).congr_fun fun b => (R.bands.entry b N u' v' hNu hNv).symm
  refine ⟨_, _, _, hall, hin, ?_, hsum, ?_⟩
  · intro b
    exact lowerClock_allBandDomain p d A hA hS hrows ϑ R.bands.energy (2*b+1) N u v
  · rw [hy.unique (pairClockFlow_derivative p A hA g T hT B R.V R.skew u'), R.value]
    change ⟪v, totalAction g T B u' + (R.bands.op u -
      gate x B (totalAction g T B (gateCore B u')))⟫_ℂ = _
    rw [inner_add_right, inner_sub_right, ← (gate x B).adjoint_inner_left,
      (gate_isSelfAdjoint x B).adjoint_eq]
    rfl

namespace RadialMotion

variable (S : RadialMotion)

private theorem pairClock_band_motion (j N : ℕ) {u v : x.H.E}
    (h : bandDomain p A ϑ d j N u v)
    (h' : bandDomain p A ϑ d j N (S.act x u) (S.act x v)) :
    band p A ϑ d j N (S.act x u) (S.act x v) = S.scalar (band p A ϑ d j N u v) := by
  simp only [band, map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have hr : 2 ≤ a-n := by omega
  have hs : 2 ≤ b-n := by omega
  have hK : S.EntryInvariant p (ActiveBands.block d A c j (a-n) (b-n)) :=
    S.entry_sum p hr hs _ (activeBlock_reflections d A c j _ _)
      (fun R hR k l => activeBlock_rotation d A c j R hR k l hr hs)
      (activeBands_offPairPoles p _ _ hr hs)
  exact S.lifted_motion (active_invariant hK hr hs ϑ
    (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j))
    (h a ha b hb n hn) (h' a ha b hb n hn)

private theorem pairClock_splice_motion
    (hK : ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y))
    (T : Carrier x ϑ w) (N : ℕ) {u v : x.H.E} {a b : ℂ}
    (ha : pairClockSplice p A ϑ d B T.op N u v a)
    (hb : pairClockSplice p A ϑ d B T.op N (S.act x u) (S.act x v) b) :
    b = S.scalar a := by
  have hl : Function.Commute (low x B) (S.act x) := S.energy_commute measurableSet_Ioo
  have ht : Function.Commute T.op (S.act x) := S.carrier_commute T
  have hd : Function.Commute (totalRadial T B) (S.act x) := (hl.comp_left ht).comp_left hl
  dsimp only [pairClockSplice] at ha hb
  rw [S.cut_commute x B N u, S.cut_commute x B N v] at hb
  obtain ⟨all, inside, original, hall, hin, hdom, hsum, rfl⟩ := ha
  obtain ⟨all', inside', original', hall', hin', hdom', hsum', rfl⟩ := hb
  have he : original' = S.scalar original :=
    hsum'.unique ((S.scalar_sum hsum).congr_fun fun b =>
      S.pairClock_band_motion (2*b+1) N (hdom b) (hdom' b))
  rw [S.totalEntry_motion hK hd hall hall', S.totalEntry_motion hK hd hin hin', he, map_add, map_sub]

theorem pairClock_commute
    (hK : ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y))
    (T : Carrier x ϑ w) (F : RadialGroup.Flow x)
    (he : F.entries (pairClockSplice p A ϑ d B T.op)) (t : ℝ) (v : x.H.E) :
    F.run t (S.act x v) = S.act x (F.run t v) :=
  S.flow_commute F he (fun N _ _ _ _ _ _ _ _ _ => S.pairClock_splice_motion hK T N) t v

end RadialMotion

end QG.Scalar.Scattering
