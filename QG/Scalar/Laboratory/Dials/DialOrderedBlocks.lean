import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Laboratory.Dials.DialTensorSmoothing
import QG.Scalar.Laboratory.Dials.DialRadialPackets

/-! The same one-leg map acts on the original ordered radial blocks. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private AmbientSector sectorRep from QG.Boson.Completion
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

section Mask

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X} {S : Set X} (hS : MeasurableSet S)

private def maskValue (f : Lp E 2 μ) : Lp E 2 μ :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)

omit [NormedSpace ℂ E] in
private theorem maskValue_ae (f : Lp E 2 μ) : maskValue hS f =ᵐ[μ] S.indicator f :=
  MemLp.coeFn_toLp _

private def maskCLM : Lp E 2 μ →L[ℂ] Lp E 2 μ := by
  let T : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ :=
    { toFun := maskValue hS
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [maskValue_ae hS (f+g), maskValue_ae hS f, maskValue_ae hS g,
          Lp.coeFn_add f g, Lp.coeFn_add (maskValue hS f) (maskValue hS g)] with y hfg hf hg ha hb
        change maskValue hS (f + g) y = (maskValue hS f + maskValue hS g) y
        rw [hfg, hb, Pi.add_apply, hf, hg]
        by_cases hy : y ∈ S
        · simpa only [indicator_of_mem hy, Pi.add_apply] using ha
        · simp only [indicator_of_notMem hy, add_zero]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [maskValue_ae hS (a • f), maskValue_ae hS f,
          Lp.coeFn_smul a f, Lp.coeFn_smul a (maskValue hS f)] with y haf hf ha hb
        change maskValue hS (a • f) y = (a • maskValue hS f) y
        rw [haf, hb, Pi.smul_apply, hf]
        by_cases hy : y ∈ S
        · simpa only [indicator_of_mem hy, Pi.smul_apply] using ha
        · simp only [indicator_of_notMem hy, smul_zero] }
  refine T.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [maskValue_ae hS f] with y hy
  change ‖maskValue hS f y‖ ≤ ‖f y‖
  rw [hy]
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _

end Mask

/-- Physical one-particle restriction by a measurable momentum window. -/
def dialScreenMask {S : Set Space3} (hS : MeasurableSet S) : dialScreen →L[ℂ] dialScreen :=
  ((maskCLM hS).comp dialScreen.subtypeL).codRestrict dialScreen fun v => by
    change ∀ᵐ k ∂volume, Screen k (frameRep (maskValue hS (v : RealFrameAmbient)) k)
    filter_upwards [maskValue_ae hS (v : RealFrameAmbient), v.property] with k hF hScreen
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk] at hF
      rw [show frameRep (maskValue hS (v : RealFrameAmbient)) k = frameRep v k from
        congrArg WithLp.ofLp hF]
      exact hScreen
    · rw [indicator_of_notMem hk] at hF
      rw [show frameRep (maskValue hS (v : RealFrameAmbient)) k = 0 from
        congrArg WithLp.ofLp hF]
      exact screen_zero k

theorem dialScreenMask_rep {S : Set Space3} (hS : MeasurableSet S) (v : dialScreen) :
    frameRep (dialScreenMask hS v : RealFrameAmbient) =ᵐ[volume]
      S.indicator (frameRep (v : RealFrameAmbient)) := by
  filter_upwards [maskValue_ae hS (v : RealFrameAmbient)] with k hk
  by_cases hm : k ∈ S
  · rw [indicator_of_mem hm] at hk ⊢
    exact congrArg WithLp.ofLp hk
  · rw [indicator_of_notMem hm] at hk ⊢
    exact congrArg WithLp.ofLp hk

/-- Their ordered product is the corresponding multiplication operator on physical waves. -/
def dialOrderedMask {n : ℕ} {S : Fin n → Set Space3} (hS : ∀ i, MeasurableSet (S i)) :
    dialOrderedSpace n →L[ℂ] dialOrderedSpace n :=
  let hP := MeasurableSet.univ_pi hS
  ((maskCLM hP).comp (dialOrderedSpace n).subtypeL).codRestrict (dialOrderedSpace n) fun v => by
    change ∀ᵐ k ∂volume, ∀ i j, Screen (k j)
      fun a => sectorRep (maskValue hP (v : AmbientSector n)) k (Function.update i j a)
    filter_upwards [maskValue_ae hP (v : AmbientSector n), v.property] with k hF hScreen i j
    by_cases hk : k ∈ univ.pi S
    · rw [indicator_of_mem hk] at hF
      rw [show sectorRep (maskValue hP (v : AmbientSector n)) k = sectorRep v k from
        congrArg WithLp.ofLp hF]
      exact hScreen i j
    · rw [indicator_of_notMem hk] at hF
      rw [show sectorRep (maskValue hP (v : AmbientSector n)) k = 0 from
        congrArg WithLp.ofLp hF]
      exact screen_zero (k j)

theorem dialOrderedMask_rep {n : ℕ} {S : Fin n → Set Space3} (hS : ∀ i, MeasurableSet (S i))
    (v : dialOrderedSpace n) :
    sectorRep (dialOrderedMask hS v : AmbientSector n) =ᵐ[volume]
      (univ.pi S).indicator (sectorRep (v : AmbientSector n)) := by
  filter_upwards [maskValue_ae (MeasurableSet.univ_pi hS) (v : AmbientSector n)] with k hk
  by_cases hm : k ∈ univ.pi S
  · rw [indicator_of_mem hm] at hk ⊢
    exact congrArg WithLp.ofLp hk
  · rw [indicator_of_notMem hm] at hk ⊢
    exact congrArg WithLp.ofLp hk

theorem dialOrderedMask_point {n : ℕ} {S : Fin n → Set Space3} (hS : ∀ i, MeasurableSet (S i))
    (f : Fin n → dialScreen) :
    dialOrderedMask hS (dialOrderedPoint n f) =
      dialOrderedPoint n (fun i => dialScreenMask (hS i) (f i)) := by
  let g (i : Fin n) := dialScreenMask (hS i) (f i)
  have hg (i : Fin n) : ∀ᵐ k : Shell n ∂volume,
      frameRep (g i : RealFrameAmbient) (k i) =
        (S i).indicator (frameRep (f i : RealFrameAmbient)) (k i) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae
      (dialScreenMask_rep (hS i) (f i))
  apply Subtype.ext
  apply ambient_eq
  filter_upwards [dialOrderedMask_rep hS (dialOrderedPoint n f), dialOrderedPoint_rep n f,
    dialOrderedPoint_rep n g, ae_all_iff.mpr hg] with k hM hf hg hLeg
  change sectorRep (dialOrderedMask hS (dialOrderedPoint n f) : AmbientSector n) k =
    sectorRep (dialOrderedPoint n g : AmbientSector n) k
  rw [hM, hg]
  funext σ
  by_cases hk : k ∈ univ.pi S
  · rw [indicator_of_mem hk, hf]
    apply Finset.prod_congr rfl
    intro i _
    have he := hLeg i
    rw [indicator_of_mem (hk i (mem_univ i))] at he
    exact (congrFun he (σ i)).symm
  · rw [indicator_of_notMem hk]
    simp only [mem_univ_pi, not_forall] at hk
    obtain ⟨i, hi⟩ := hk
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have he := hLeg i
    rw [indicator_of_notMem hi] at he
    exact congrFun he (σ i)

/-- The repeated one-body operator transported to the exact ordered wave coordinates. -/
def dialOrderedMap (A : dialScreen →L[ℂ] dialScreen) (n : ℕ) :
    dialOrderedSpace n →L[ℂ] dialOrderedSpace n :=
  let U := dialOrderedChart n
  U.toLinearIsometry.toContinuousLinearMap.comp
    ((dialTensorMap A n).comp U.symm.toLinearIsometry.toContinuousLinearMap)

theorem dialOrderedMap_point (A : dialScreen →L[ℂ] dialScreen) (n : ℕ)
    (f : Fin n → dialScreen) : dialOrderedMap A n (dialOrderedPoint n f) =
      dialOrderedPoint n (A ∘ f) := by
  let U := dialOrderedChart n
  let T := dialTensorMap A n
  have hInv : U.symm (dialOrderedPoint n f) = dialTensorPoint n f :=
    (congrArg (fun x : dialOrderedSpace n => U.symm x) (dialOrderedChart_point n f)).symm.trans
      (U.symm_apply_apply (dialTensorPoint n f))
  change U (T (U.symm (dialOrderedPoint n f))) = _
  calc
    _ = U (T (dialTensorPoint n f)) := congrArg (fun x : DialTensorPower dialScreen n => U (T x)) hInv
    _ = U (dialTensorPoint n (A ∘ f)) := congrArg (fun x : DialTensorPower dialScreen n => U x)
      (dialTensorMap_point A n f)
    _ = _ := dialOrderedChart_point n (A ∘ f)

/-- If a one-leg operator preserves the window cuts, its tensor power preserves the
corresponding ordered product of windows on every original sector wave. -/
theorem dialOrderedMap_mask {n : ℕ} {S : Fin n → Set Space3} (hS : ∀ i, MeasurableSet (S i))
    (A : dialScreen →L[ℂ] dialScreen)
    (hA : ∀ i v, A (dialScreenMask (hS i) v) = dialScreenMask (hS i) (A v)) :
    (dialOrderedMap A n).comp (dialOrderedMask hS) =
      (dialOrderedMask hS).comp (dialOrderedMap A n) := by
  apply onTotal (dialOrderedPoint_total n)
  intro f
  simp only [ContinuousLinearMap.comp_apply, dialOrderedMask_point, dialOrderedMap_point]
  congr 1
  exact funext fun i => hA i (f i)

/-- The physical wave vanishes almost everywhere outside a block exactly when
its product-window mask fixes it. -/
theorem dialOrderedMask_fixed_iff {n : ℕ} {S : Fin n → Set Space3}
    (hS : ∀ i, MeasurableSet (S i)) (v : dialOrderedSpace n) :
    dialOrderedMask hS v = v ↔ ∀ᵐ k ∂volume, k ∉ univ.pi S →
      sectorRep (v : AmbientSector n) k = 0 := by
  constructor
  · intro h
    have he := dialOrderedMask_rep hS v
    rw [h] at he
    filter_upwards [he] with k hk hOut
    rwa [indicator_of_notMem hOut] at hk
  · intro h
    apply Subtype.ext
    apply ambient_eq
    filter_upwards [dialOrderedMask_rep hS v, h] with k hk hOut
    rw [hk]
    by_cases hIn : k ∈ univ.pi S
    · rw [indicator_of_mem hIn]
    · rw [indicator_of_notMem hIn, hOut hIn]

/-- Advancing the same operator on every leg preserves the exact ordered block
support, in particular when each window is one open radial band. -/
theorem dialOrderedMap_preserves_block {n : ℕ} {S : Fin n → Set Space3}
    (hS : ∀ i, MeasurableSet (S i)) (A : dialScreen →L[ℂ] dialScreen)
    (hA : ∀ i v, A (dialScreenMask (hS i) v) = dialScreenMask (hS i) (A v))
    (v : dialOrderedSpace n)
    (hSupport : ∀ᵐ k ∂volume, k ∉ univ.pi S → sectorRep (v : AmbientSector n) k = 0) :
    ∀ᵐ k ∂volume, k ∉ univ.pi S →
      sectorRep (dialOrderedMap A n v : AmbientSector n) k = 0 := by
  apply (dialOrderedMask_fixed_iff hS (dialOrderedMap A n v)).mp
  have h := DFunLike.congr_fun (dialOrderedMap_mask hS A hA) v
  change dialOrderedMap A n (dialOrderedMask hS v) = dialOrderedMask hS (dialOrderedMap A n v) at h
  rw [(dialOrderedMask_fixed_iff hS v).mpr hSupport] at h
  exact h.symm

end QG.Scalar.Laboratory
