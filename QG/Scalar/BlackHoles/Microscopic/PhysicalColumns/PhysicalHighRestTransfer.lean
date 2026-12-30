import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRest
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilPrecutSupport
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Exact high rest support on the joint Fourier field and original packed keys. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening RecoilSpace RecoilTransform fieldContinued)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalHighRestTransfer

open QG.Boson (WaveIndex waveMeasure)
open PhysicalOrderedLowResidual (recoilKey_fixed)
open PhysicalPackedCoefficientSynthesis (JointContinuation keyIntegral recoilKey recoilKey_memLp)
open PhysicalPolygonJointWave (waveClass waveClass_ae)
open PhysicalPolygonResidualSupport (recoil_commute_compLp)
open PhysicalRecoilPrecutSupport (recoilKey_totalMomentum_of_precut)
open private guarded from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def sectors (x : Realized c) : QG.Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def supportedSpace (x : Realized c) (test : ∀ n, Shell n → Spins n → Prop) :
    Submodule ℂ x.H.E where
  carrier := {u | BodyPlacement.Supported x u test}
  zero_mem' := by
    intro n
    filter_upwards [QG.Scalar.Fields.wave_zero (sectors x) n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  add_mem' := by
    intro u v hu hv n
    filter_upwards [(sectors x).wave_add n u v, hu n, hv n] with k hAdd hU hV σ hne
    by_contra h
    have hu₀ : x.F.wave n u k σ = 0 := by
      by_contra hn
      exact h (hU σ hn)
    have hv₀ : x.F.wave n v k σ = 0 := by
      by_contra hn
      exact h (hV σ hn)
    exact hne (by simpa only [sectors, Pi.add_apply, hu₀, hv₀, add_zero] using congrFun hAdd σ)
  smul_mem' := by
    intro a u hu n
    filter_upwards [(sectors x).wave_smul n a u, hu n] with k hSmul hU σ hne
    apply hU σ
    intro h0
    exact hne (by simpa only [sectors, Pi.smul_apply, h0, smul_zero] using congrFun hSmul σ)

private theorem supportedSpace_closed (test : ∀ n, Shell n → Spins n → Prop) :
    IsClosed (supportedSpace x test : Set x.H.E) := by
  apply IsSeqClosed.isClosed
  intro u v hu huv n
  apply ae_all_iff.mpr
  intro σ
  let i : WaveIndex := ⟨n, σ⟩
  let A := waveClass x.F i
  have hLim : Tendsto (fun j => A (u j)) atTop (𝓝 (A v)) :=
    A.continuous.continuousAt.tendsto.comp huv
  obtain ⟨sub, _, hSub⟩ := (tendstoInMeasure_of_tendsto_Lp hLim).exists_seq_tendsto_ae
  have hRepr : ∀ᵐ k ∂waveMeasure i, ∀ j, A (u (sub j)) k = x.F.wave n (u (sub j)) k σ :=
    ae_all_iff.mpr fun j => waveClass_ae x.F i (u (sub j))
  have hEvery : ∀ᵐ k ∂waveMeasure i, ∀ j, x.F.wave n (u (sub j)) k σ ≠ 0 → test n k σ :=
    ae_all_iff.mpr fun j =>
      ((show BodyPlacement.Supported x (u (sub j)) test from hu (sub j)) n).mono fun _ h => h σ
  filter_upwards [hSub, waveClass_ae x.F i v, hRepr, hEvery] with k hLimk hV hR hU hne
  by_contra hBad
  have hz (j : ℕ) : A (u (sub j)) k = 0 := by
    rw [hR j]
    by_contra hn
    exact hBad (hU j hn)
  have hZero : Tendsto (fun j : ℕ => A (u (sub j)) k) atTop (𝓝 0) := by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  exact hne (hV.symm.trans (tendsto_nhds_unique hLimk hZero))

private instance supportedSpace_complete (test : ∀ n, Shell n → Spins n → Prop) :
    CompleteSpace (supportedSpace x test) :=
  (supportedSpace_closed test).completeSpace_coe

private def supportProjection (test : ∀ n, Shell n → Spins n → Prop) : Op x.H :=
  (supportedSpace x test).starProjection

private theorem supportProjection_eq_self (test : ∀ n, Shell n → Spins n → Prop) (u : x.H.E) :
    supportProjection test u = u ↔ BodyPlacement.Supported x u test :=
  Submodule.starProjection_eq_self_iff

private theorem recoil_supported (T : RecoilTransform x.H) (u : RecoilSpace x.H)
    (test : ∀ n, Shell n → Spins n → Prop)
    (h : ∀ᵐ q ∂volume, BodyPlacement.Supported x (u q) test) :
    ∀ᵐ q ∂volume, BodyPlacement.Supported x (T.fourier u q) test := by
  let L := supportProjection (x := x) test
  have hFixed : L.compLp u = u := Lp.ext (by
    filter_upwards [L.coeFn_compLp u, h] with q hq hs
    rw [hq, (supportProjection_eq_self test _).mpr hs])
  have hFourier := recoil_commute_compLp T L u
  rw [hFixed] at hFourier
  filter_upwards [L.coeFn_compLp (T.fourier u)] with q hq
  exact (supportProjection_eq_self test _).mp
    (hq.symm.trans (congrArg (fun U : RecoilSpace x.H => U q) hFourier.symm))

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {radius : Radius} {p : Body.Calibration radius}

private theorem transform_supported (G : Feed p P) {v : x.H.E} {z : QG.ScalarModel.BH.IdleLaw.Slot}
    (U : JointContinuation G v z) (a : PartnerFrame.Signs)
    (test : ∀ n, Shell n → Spins n → Prop)
    (h : ∀ g q, BodyPlacement.Supported x (fieldContinued G v g a z q) test) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), BodyPlacement.Supported x (U.transform a q) test := by
  borelize x.H.E
  let L := supportProjection (x := x) test
  let hM := (U.square a).aestronglyMeasurable
  let W := hM.mk (U.transform a)
  have hae : U.transform a =ᵐ[P.frame.μ.prod (volume : Measure Four)] W := hM.ae_eq_mk
  have hMeas : MeasurableSet {q | L (W q) = W q} :=
    measurableSet_eq_fun (L.continuous.measurable.comp hM.stronglyMeasurable_mk.measurable)
      hM.stronglyMeasurable_mk.measurable
  have hFixed : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), L (W q) = W q := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
    filter_upwards [U.section_ae, U.transform_ae, Measure.ae_ae_of_ae_prod hae] with g hIn hT hW
    have hInput : ∀ᵐ q : Four ∂volume, BodyPlacement.Supported x (U.input g a q) test :=
      (hIn a).mono fun q hq => hq ▸ h g q
    filter_upwards [recoil_supported G.recoil (U.input g a) test hInput, hT a, hW] with q hR hTq hWq
    rw [← hWq, hTq]
    exact (supportProjection_eq_self test _).mpr hR
  filter_upwards [hae, hFixed] with q hq hqFixed
  exact (supportProjection_eq_self test _).mp (hq ▸ hqFixed)

variable (G : Feed p P) {v : x.H.E} {m : ℕ}

/-- The original transformed joint class retains the actual high occupied and travelling cuts. -/
theorem transform_highRest (a : Fin 2) (k : Fin (dimension P.d m))
    (hm : 0 < m) (hHigh : threshold s < mass s m) (D : LargeBodyReads.Separation s (mass s m) G.bodies.C)
    (U : JointContinuation G v (.resident a m k.val)) (e : PartnerFrame.Signs) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), BodyPlacement.Supported x (U.transform e q)
      (fun _ k σ => EmissionRest.High c p s P.d.partner (mass s m) G.bodies.τ G.bodies.C k σ) :=
  transform_supported G U e _ (PhysicalHighRest.fieldContinued_high_supported G a k hm hHigh D v · e ·)

/-- Every guarded radial key retains the high rest predicate on the same particle labels. -/
theorem recoilKey_highRest (a : Fin 2) (k : Fin (dimension P.d m))
    (hm : 0 < m) (hHigh : threshold s < mass s m) (D : LargeBodyReads.Separation s (mass s m) G.bodies.C)
    (U : JointContinuation G v (.resident a m k.val)) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (hk : MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Space3), BodyPlacement.Supported x (recoilKey P (U.transform e) j q)
      (fun _ k σ => EmissionRest.High c p s P.d.partner (mass s m) G.bodies.τ G.bodies.C k σ) := by
  let test : ∀ n, Shell n → Spins n → Prop := fun _ k σ =>
    EmissionRest.High c p s P.d.partner (mass s m) G.bodies.τ G.bodies.C k σ
  have hFixed := recoilKey_fixed (fun _ => supportProjection test) (U.square e)
    ((transform_highRest G a k hm hHigh D U e).mono fun _ hq => (supportProjection_eq_self test _).mpr hq)
    j (hk.restrict _)
  exact hFixed.mono fun _ hq => (supportProjection_eq_self test _).mp hq

/-- The original high key lies in the residual enclosure with its literal
rest predicate, carrier guard and total momentum bound. -/
theorem recoilKey_highResidual_of_precut (a : Fin 2) (k : Fin (dimension P.d m))
    (hm : 0 < m) (hTop : m ≤ P.initial) (hHigh : threshold s < mass s m)
    (D : LargeBodyReads.Separation s (mass s m) G.bodies.C)
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u))
    (hRadius : r s.1 ^ (1 / 4 : ℝ) ≤ 0.02 * r s.1)
    (U : JointContinuation G v (.resident a m k.val)) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (hk : MemLp (P.packed.key j) 2 volume) :
    EmissionSpace.Residual x p s P.frame.μ P.initial P.d.partner G.bodies.τ G.bodies.C
      (recoilKey P (U.transform e) j) := by
  refine ⟨recoilKey_memLp P (U.square e) j (hk.restrict _), ?_⟩
  filter_upwards [recoilKey_highRest G a k hm hHigh D U e j hk,
    recoilKey_totalMomentum_of_precut G hJoin hRadius U e j hk] with q hRest hMomentum
  by_cases hGuard : ‖q.2‖ ≤ r s.1 ^ (3 / 4 : ℝ)
  · intro n
    filter_upwards [hRest n, hMomentum n] with u hR hM σ hne
    exact ⟨hGuard, hM σ hne, Or.inr ⟨m, hTop, hHigh, hR σ hne⟩⟩
  · have hZero : recoilKey P (U.transform e) j q = 0 := by
      simp only [recoilKey, keyIntegral, guarded, hGuard, ite_false, smul_zero, integral_zero]
    change BodyPlacement.Supported x (recoilKey P (U.transform e) j q) _
    rw [hZero]
    intro n
    filter_upwards [QG.Scalar.Fields.wave_zero (sectors x) n] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

end QG.Scalar.Microscopic.PhysicalHighRestTransfer
