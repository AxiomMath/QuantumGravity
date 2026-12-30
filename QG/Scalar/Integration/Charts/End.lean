import QG.Scalar.Integration.Charts.Frames
import QG.Recognition.Operators

/-! Action at the end. The installed end action preserves the vacuum, transports the full
charge resolution, and composes with the Poincaré law. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

private theorem lorentzCharacter (hbar : ℝ) (g : Lorentz) (a p : Four) :
    character hbar a (g.L p) = character hbar (g.L.symm a) p := by
  have h := congrArg Neg.neg (g.metric (g.L.symm a) p)
  rw [g.L.apply_symm_apply] at h
  change -minkowski a (g.L p) = -minkowski (g.L.symm a) p at h
  simp only [minkowski, neg_add, neg_mul, neg_neg, ← sub_eq_add_neg] at h
  rw [character, character, h]

private def frameMomentum (g : Lorentz) : Four ≃ᵐ Four :=
  g.L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

variable {c : Constants} (x : Realized c)

theorem boostTranslation (g : Lorentz) (b : Four) (v : x.H.E) :
    x.Q.boosts g (x.C.V b v) = x.C.V (g.L b) (x.Q.boosts g v) := by
  apply x.energyMap.injective
  rw [boosted, translated, translated, boosted, Sectors.boost_translates]

theorem endTranslation (a : Four) (g : Lorentz) (b : Four) (v : x.H.E) :
    Transport.endMove x a g (x.C.V b v) = x.C.V (g.L b) (Transport.endMove x a g v) := by
  change x.C.V a (x.Q.boosts g (x.C.V b v)) = x.C.V (g.L b) (x.C.V a (x.Q.boosts g v))
  rw [boostTranslation, x.C.groupLaw, x.C.groupLaw, add_comm a]

/-- Every vector law is pushed forward by the given Lorentz map. This
uses the full family of installed translations on the same carrier. -/
theorem endChargeLaw (a : Four) (g : Lorentz) (v : x.H.E) :
    x.C.charge.law (Transport.endMove x a g v) = (x.C.charge.law v).map g.L := by
  let U := Transport.endMove x a g
  let μ := x.C.charge.law v
  let _ := x.C.charge.finite v
  let _ := x.C.charge.finite (U v)
  have hm : Measurable g.L := (frameMomentum g).measurable
  apply charDetermines c.quantum
  intro b
  rw [integral_map (μ := μ) hm.aemeasurable (charBB _ b).1.aestronglyMeasurable]
  simp_rw [lorentzCharacter]
  rw [← boundedDiag _ (charBB _ b), ← boundedDiag _ (charBB _ (g.L.symm b)),
    ← x.C.translates, ← x.C.translates]
  have ht := endTranslation x a g (g.L.symm b) v
  rw [g.L.apply_symm_apply] at ht
  rw [← ht, U.inner_map_map]

/-- Pull a bounded Borel charge test back by the same Lorentz map that
moves the vector law. -/
theorem endChargeBounded (a : Four) (g : Lorentz) {f : Four → ℂ} (hf : IsBoundedBorel f)
    (v : x.H.E) :
    Transport.endMove x a g (x.C.charge.bounded (fun p => f (g.L p)) v) =
      x.C.charge.bounded f (Transport.endMove x a g v) := by
  let U := Transport.endMove x a g
  have hm : Measurable g.L := (frameMomentum g).measurable
  have hf' : IsBoundedBorel (fun p => f (g.L p)) := by
    obtain ⟨M, hM⟩ := hf.2
    exact ⟨hf.1.comp hm, M, fun p => hM (g.L p)⟩
  have hEq : carry U (x.C.charge.bounded fun p => f (g.L p)) = x.C.charge.bounded f := by
    apply operatorDiag
    intro w
    obtain ⟨u, rfl⟩ := U.surjective w
    rw [carryAt, U.inner_map_map, boundedDiag _ hf', boundedDiag _ hf, endChargeLaw x a g u,
      integral_map hm.aemeasurable hf.1.aestronglyMeasurable]
  exact (carryAt U _ v).symm.trans (DFunLike.congr_fun hEq (U v))

/-- Charge covariance is an identity of the entire Borel resolution,
including continuous parts of the joint energy and momentum spectrum. -/
theorem endChargeProjection (a : Four) (g : Lorentz) (S : Set Four) (hS : MeasurableSet S)
    (v : x.H.E) :
    Transport.endMove x a g (x.C.charge.P S v) =
      x.C.charge.P (g.L '' S) (Transport.endMove x a g v) := by
  have hImage : MeasurableSet (g.L '' S) := (frameMomentum g).measurableSet_image.mpr hS
  have he : (fun p => ind (g.L '' S) (g.L p)) = ind S := by
    funext p
    have hm : g.L p ∈ g.L '' S ↔ p ∈ S := by
      constructor
      · rintro ⟨q, hq, hh⟩
        exact g.L.injective hh ▸ hq
      · exact Set.mem_image_of_mem g.L
    by_cases hp : p ∈ S
    · simp only [ind, Set.indicator_of_mem hp, Set.indicator_of_mem (hm.mpr hp), Pi.one_apply]
    · simp only [ind, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hm.mp hp)]
  have h := endChargeBounded x a g (indBB hImage) v
  rwa [he, boundedInd _ hS, boundedInd _ hImage] at h

/-- The same action transports both directions of the maximal graph of
a measurable joint charge test. -/
theorem endChargeGraph (a : Four) (g : Lorentz) {f : Four → ℂ} (hf : Measurable f)
    (v w : x.H.E) :
    Graph (x.C.charge.mult fun p => f (g.L p)) v w ↔
      Graph (x.C.charge.mult f) (Transport.endMove x a g v) (Transport.endMove x a g w) := by
  let U := Transport.endMove x a g
  have hm : Measurable g.L := (frameMomentum g).measurable
  have hTerm (n : ℕ) : U (x.C.charge.bounded (cut (fun p => f (g.L p)) n) v) =
      x.C.charge.bounded (cut f n) (U v) :=
    endChargeBounded x a g (cutBB hf n) v
  have hf' : Measurable (fun p => f (g.L p)) := hf.comp hm
  rw [graphCuts _ hf', graphCuts _ hf]
  constructor
  · intro h
    exact ((U.continuous.tendsto w).comp h).congr hTerm
  · intro h
    change Tendsto (fun n => x.C.charge.bounded (cut f n) (U v)) atTop (𝓝 (U w)) at h
    have he (n : ℕ) : U.symm (x.C.charge.bounded (cut f n) (U v)) =
        x.C.charge.bounded (cut (fun p => f (g.L p)) n) v := by
      rw [← hTerm n, U.symm_apply_apply]
    simpa only [Function.comp_def, he, U.symm_apply_apply] using
      (U.symm.continuous.tendsto (U w)).comp h

private theorem spectralVacuumLine :
    ∃ s : ℂ, x.energyMap x.o = s • x.F.o := by
  have hEnergy : Transported x.C.D.energy x.F.energy x.energyMap := by
    intro S hS v
    rw [x.C.energy S hS, x.F.totalEnergy S hS]
    exact x.Q.charges _ (measurable_fst hS) v
  have hz := (Spectral.transportGraph hEnergy freqMeas x.o 0).mp x.C.D.zero
  rw [map_zero] at hz
  exact energy_unique x.F c.quantum _ hz

theorem endVacuum (a : Four) (g : Lorentz) : Transport.endMove x a g x.o = x.o := by
  obtain ⟨s, hs⟩ := spectralVacuumLine x
  have hBoost : x.F.boost g x.F.o = x.F.o := by
    rw [Fock.o, x.F.helicity g 0 zero_amplitude]
    have hz : transformAmp g 0 = 0 := by
      funext k i
      rcases i with i | i <;> simp [transformAmp]
    rw [hz]
  have hv : x.Q.boosts g x.o = x.o := by
    apply x.energyMap.injective
    rw [x.Q.action, x.energyMap.apply_symm_apply, hs, map_smul, hBoost]
  change x.C.V a (x.Q.boosts g x.o) = x.o
  rw [hv]
  apply x.energyMap.injective
  rw [x.C.translates, Spectral.transportBounded x.Q.charges (charBB _ _),
    hs, map_smul, vacuum_character]

private theorem lorentzEq {g h : Lorentz} (e : ∀ z, g.L z = h.L z) : g = h := by
  have he : g.L = h.L := LinearEquiv.ext e
  cases g
  cases h
  cases he
  rfl

theorem endCompose (a b : Four) (g h k : Lorentz)
    (hk : ∀ z, k.L z = g.L (h.L z)) :
    (Transport.endMove x b h).trans (Transport.endMove x a g) =
      Transport.endMove x (a + g.L b) k := by
  have he : k = composeBoost g h := lorentzEq hk
  subst k
  exact LinearIsometryEquiv.ext (spacetime x g h a b)

theorem endAction : Transport.endAction x := by
  intro a g
  exact ⟨normalExperiments _, endVacuum x a g, endChargeProjection x a g,
    fun b h k hk => endCompose x a b g h k hk⟩

end QG.Scalar.Integration
