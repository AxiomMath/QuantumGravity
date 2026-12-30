import QG.Boson.Motion.Continuity
import QG.Spectral.Forms
import QG.Witness.Apparatus
import QG.Witness.Frames
import QG.Recognition.Uniform
import QG.ScalarModel.FrameChanges

/-! Volume V · Relabel the entire instrument, together with its output event, and transport
the signed and absolute spectral prices. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace QG.Scalar.Integration
open ScalarModel Boson Recognition Witness ScalarModel.Transport

section EndMotion
variable {H : Hilbert} {h : ℝ} (F : Fock H h)

private def asSectors : Sectors H := ⟨F.wave,F.valid,F.inner,F.full⟩

private theorem expFromWaves {f : Amp} (hf : Amplitude f) :
    F.expVec f = (asSectors F).expVec f :=
  (asSectors F).ext fun n =>
    (F.exponential f hf n).trans ((asSectors F).exponential hf n).symm

private theorem boostFromWaves (A : Lorentz) : F.boost A = (asSectors F).boost A := by
  apply unitaryOnTotal (asSectors F).total
  rintro ⟨f,hf⟩
  change F.boost A ((asSectors F).expVec f) = (asSectors F).boost A ((asSectors F).expVec f)
  rw [(asSectors F).helicity A f hf, ← expFromWaves F hf, F.helicity A _ hf,
    expFromWaves F (transform_valid A hf)]

variable {c : Constants} (x : Realized c)

private theorem transportedSectors :
    Transported x.C.charge ((asSectors x.F).fock c.hbar).charge x.energyMap := by
  intro s hs v
  refine (x.Q.charges s hs v).trans ?_
  apply (asSectors x.F).ext
  intro n
  filter_upwards [x.F.particles s hs n (x.energyMap v),
    ((asSectors x.F).fock c.hbar).particles s hs n (x.energyMap v)] with k h₁ h₂
  exact h₁.trans h₂.symm

theorem translated (a : Four) (v : x.H.E) :
    x.energyMap (x.C.V a v) =
      (freeOrbit ((asSectors x.F).fock c.hbar) c.quantum).V a (x.energyMap v) := by
  rw [x.C.translates, Construction.FreeOrbit.spectral]
  exact Spectral.transportBounded (transportedSectors x) (charBB _ _) v

theorem boosted (A : Lorentz) (v : x.H.E) :
    x.energyMap (x.Q.boosts A v) = (asSectors x.F).boost A (x.energyMap v) := by
  rw [x.Q.action]
  change x.energyMap (x.energyMap.symm (x.F.boost A (x.energyMap v))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,boostFromWaves]

theorem spacetime (A B : Lorentz) (a b : Four) (v : x.H.E) :
    x.C.V a (x.Q.boosts A (x.C.V b (x.Q.boosts B v))) =
      x.C.V (a + A.L b) (x.Q.boosts (composeBoost A B) v) := by
  rw [← x.C.groupLaw]
  apply congrArg (x.C.V a)
  apply x.energyMap.injective
  rw [boosted,translated,boosted,translated,boosted,Sectors.boost_translates,
    Sectors.boost_compose]

private theorem continuousFrame {X : Type} [TopologicalSpace X] {A : X → Lorentz}
    (hA : Continuous (boostMatrix ∘ A)) {a : X → Four} (ha : Continuous a)
    {v : X → x.H.E} (hv : Continuous v) :
    Continuous fun y => x.C.V (a y) (x.Q.boosts (A y) (v y)) := by
  apply continuousAction (fun y => x.C.V (a y)) (fun w => (x.C.stronglyContinuous w).comp ha)
  apply continuousAction (fun y => x.Q.boosts (A y)) _ hv
  intro w
  have he (y : X) : x.Q.boosts (A y) w =
      x.energyMap.symm ((asSectors x.F).boost (A y) (x.energyMap w)) := by
    rw [← boosted,LinearIsometryEquiv.symm_apply_apply]
  simp only [he]
  exact x.energyMap.symm.continuous.comp
    ((asSectors x.F).boost_continuous hA (x.energyMap w))

end EndMotion

variable {H K : Hilbert}

private theorem absLaw (A : Spectrum H) (ρ : State H) :
    absoluteMoment ρ A = ∫⁻ e, ENNReal.ofReal |e| ∂stateLaw ρ A :=
  (lintegral_sum_measure _ _).symm

private theorem signedLaw {A : Spectrum H} {ρ : State H} (h : absoluteMoment ρ A ≠ ⊤) :
    signedPrice ρ A = ∫ e, e ∂stateLaw ρ A := by
  rw [absLaw] at h
  have ht : Integrable (fun e => e) (stateLaw ρ A) := by
    apply (integrable_norm_iff measurable_id.aestronglyMeasurable).mp
    rw [← lintegral_ofReal_ne_top_iff_integrable measurable_id.norm.aestronglyMeasurable
      (.of_forall fun _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs, id] using h
  exact (integral_sum_measure ht).symm

theorem priceIdentities (U : Unitary H H) : movesPrices U := by
  intro A
  let B (t) := (carriedPVM U (A t)).spectral
  refine ⟨B,fun t => ⟨priceTransport U _,Spectral.transportForm (carried U _)⟩,?_⟩
  intro ρ σ hp
  have same (s t) : absoluteMoment (ρ s) (A t) = absoluteMoment (σ s) (B t) ∧
      (absoluteMoment (ρ s) (A t) ≠ ⊤ → signedPrice (ρ s) (A t) = signedPrice (σ s) (B t)) := by
    have hl : stateLaw (ρ s) (A t) = stateLaw (σ s) (B t) := priceLaw (carried U _) (hp s)
    have ha : absoluteMoment (ρ s) (A t) = absoluteMoment (σ s) (B t) := by
      rw [absLaw,absLaw,hl]
    refine ⟨ha,fun h => ?_⟩
    rw [signedLaw h,signedLaw (ha ▸ h : absoluteMoment (σ s) (B t) ≠ ⊤),hl]
  refine ⟨same,fun h => ?_⟩
  funext t
  have germ : (fun r => signedPrice (ρ t) (A r)) =ᶠ[𝓝 t]
      (fun r => signedPrice (σ t) (B r)) :=
    (h t).mono fun r hr => (same t r).2 hr
  exact congrArg (fun y : ℝ => |y|) germ.deriv_eq

variable {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
  [StandardBorelSpace S] [StandardBorelSpace Y]

private def relabelled (f : S ≃ᵐ S) (g : Y ≃ᵐ Y) (I : Instrument H K S Y) :
    Instrument H K S Y where
  event s D := I.event (f.symm s) (g ⁻¹' D)
  total s := by simp [I.total]
  countable s D hd ha ρ B := by
    rw [Set.preimage_iUnion]
    exact I.countable _ _ (fun j => g.measurable (hd j))
      (fun i j h => (ha h).preimage g) ρ B
  settings D hd ρ T := (I.settings _ (g.measurable hd) ρ T).comp f.symm.measurable

private theorem markedReading {U : Unitary H H} {V : Unitary K K} {f : S ≃ᵐ S} {g : Y ≃ᵐ Y}
    {I J : Instrument H K S Y}
    (h : ∀ s D, MeasurableSet D → ∀ B,
      (J.event (f s) D).pull B = pulled U V (I.event s (g ⁻¹' D)).pull B) :
    marked U V f g I J := by
  intro s D hd
  let M := I.event s (g ⁻¹' D)
  let N := J.event (f s) D
  refine ⟨h s D hd,fun ρ σ hp => ?_⟩
  have he (T) : σ.read (N.pull T) = ρ.read (M.pull (pullOp V T)) := by
    rw [show N.pull T = (rotateEvent U V M).pull T from
      (h s D hd T).trans (rotatedPull U V M T).symm]
    exact rotatedRead U V hp M T
  have hw : N.probability σ = M.probability ρ := by
    rw [Operation.probability, he, unitPull, Operation.probability]
  refine ⟨hw,fun τ ht => ⟨_,pushed V τ,?_⟩⟩
  change N.conditionalState _ _
  rw [Operation.conditionalState,hw]
  refine ⟨ht.1,fun T => ?_⟩
  rw [he, ht.2, pushed V τ _]

theorem markedComposition (U : Unitary H H) : movesRecords U := by
  intro K S Y _ _ _ _ V f g I
  let J := reframe U V (relabelled f g I)
  have h (s D) (_ : MeasurableSet D) (T) :
      (J.event (f s) D).pull T = pulled U V (I.event s (g ⁻¹' D)).pull T := by
    change (rotateEvent U V (I.event (f.symm (f s)) (g ⁻¹' D))).pull T = _
    rw [f.symm_apply_apply,rotatedPull]
  refine ⟨J,markedReading h,?_⟩
  intro U' V' f' g' L k
  refine markedReading fun s D hd T => ?_
  change (L.event (f' (f s)) D).pull T = _
  rw [(k (f s) D hd).1 T]
  change pullOp U'.symm ((J.event (f s) (g' ⁻¹' D)).pull (pullOp V' T)) = _
  rw [h _ _ (g'.measurable hd)]
  rfl

theorem allFrames (U : Unitary H H) : carries U := by
  refine ⟨markedComposition U,priceIdentities U,?_⟩
  intro R P J V
  let g := fun z : H.E × R.E => J.pair (U z.1) (V z.2)
  have hg : Total g := by
    apply (totalSpan g).mpr
    apply ((totalSpan _).mp (pairTotal J)).mono
    apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨(U.symm z.1,V.symm z.2),by simp [g]⟩
  obtain ⟨W,hW⟩ := totalEquiv (pairTotal J) hg (by
    ext i j
    simp only [g,Matrix.gram_apply,J.inner,U.inner_map_map,V.inner_map_map])
  exact ⟨W,fun v z => hW (v,z),markedComposition W,priceIdentities W⟩

open Boson in
private theorem boostLimit {g : ℕ → Lorentz} {b : Lorentz}
    (hg : ∀ p, Tendsto (fun n => (g n).L p) atTop (𝓝 (b.L p))) :
    Tendsto (boostMatrix ∘ g) atTop (𝓝 (boostMatrix b)) := by
  let E : (Four →L[ℝ] Four) →ₗ[ℝ] (Four → Four) :=
    ⟨⟨fun M => M,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hinj : Function.Injective E := fun M N h => ContinuousLinearMap.ext (congrFun h)
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact he.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hg)

open Boson in
set_option maxHeartbeats 600000 in
theorem transportedFromSolution {c : Constants} (x : Realized c) : transported x := by
  refine ⟨?_,fun _ _ => allFrames _,allFrames _⟩
  intro u g a b hu hg v
  let _ : TopologicalSpace Lorentz := TopologicalSpace.induced boostMatrix inferInstance
  have hi : Topology.IsInducing boostMatrix := ⟨rfl⟩
  have hh : Tendsto g atTop (𝓝 b) := hi.tendsto_nhds_iff.mpr (boostLimit hg)
  have hc := continuousFrame x (X := Four × Lorentz) (A := Prod.snd)
    (hi.continuous.comp continuous_snd) continuous_fst (v := fun _ => v) continuous_const
  exact (hc.tendsto (a,b)).comp (hu.prodMk_nhds hh)


end QG.Scalar.Integration
