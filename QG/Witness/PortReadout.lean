import QG.Witness.PortError
import QG.Witness.Stock

/-! The binary instrument is the common port measurement applied to
the isometry, on all reference blocks. Keep the outcome available to
a further adaptive experiment. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Recognition

variable {F H K : Hilbert} {R : Type} [Countable R]
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

def keepPort (K H : Hilbert) : Op (ports K H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K.E H.E).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℂ K.E H.E).prod 0)

def losePort (K H : Hilbert) : Op (ports K H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K.E H.E).symm.toContinuousLinearMap.comp
    ((0 : Between (ports K H) K).prod (WithLp.sndL 2 ℂ K.E H.E))

def portPointer (K H : Hilbert) : Instrument (ports K H) (ports K H) Unit Bool :=
  binaryInstrument (keepPort K H) (losePort K H) fun v => by
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change (‖v.fst‖ ^ 2 + ‖(0 : H.E)‖ ^ 2) + (‖(0 : K.E)‖ ^ 2 + ‖v.snd‖ ^ 2) = _
    simp

private theorem selectComp (V : Between H K) (J : Iso F H) (b : Bool) (D : Set Bool)
    (T : Op K) :
    sandwich (selected (V.comp J.toContinuousLinearMap) b D) T =
      sandwich J.toContinuousLinearMap (sandwich (selected V b D) T) := by
  apply operatorDiag
  intro v
  by_cases hb : b ∈ D
  · simp only [selected,hb,ite_true,sandwichEntry,ContinuousLinearMap.comp_apply]
  simp [selected,hb,sandwichZero]

theorem readout (L : Between H K) (hl : ‖L‖ ≤ 1) (D : Set Bool) (T : Op (ports K H)) :
    ((portInstrument L hl).event () D).pull T =
      sandwich (portColumn L hl).toContinuousLinearMap (((portPointer K H).event () D).pull T) := by
  have hk : kept L = (keepPort K H).comp (portColumn L hl).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf : lost L = (losePort K H).comp (portColumn L hl).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ => rfl
  simp only [portInstrument,portPointer,binaryInstrument,twoBranch,add_apply,map_add,hk,hf]
  exact congrArg₂ (· + ·) (selectComp _ (portColumn L hl) true D T)
    (selectComp _ (portColumn L hl) false D T)

theorem extendAfterIso (J : Iso F H) {M : Operation F K} {N : Operation H K}
    (he : ∀ B, M.pull B = sandwich J.toContinuousLinearMap (N.pull B))
    (ρ : Density (Idle F R)) (T : Op (joint K R)) :
    ρ.read ((extendOp R M).pull T) =
      (includeDensity J ρ).read ((extendOp R N).pull T) := by
  have hb (i j : R) (B : Op K) :
      block ρ i j (M.pull B) = block (includeDensity J ρ) i j (N.pull B) := by
    rw [he]
    exact (includeBlocks J ρ i j (N.pull B)).symm
  apply tendsto_nhds_unique (sliceLimit M ρ T).1
  apply (sliceLimit N (includeDensity J ρ) T).1.congr
  intro s
  simp only [sliceRead,hb]

/-- Applies to the whole record after the first event. The hypothesis
is an equality of pullbacks on the original spaces. -/
theorem firstAfterIso (J : Iso F H) {I : Instrument F K X Y} {P : Instrument H K X Y}
    (s : X) (he : ∀ D, MeasurableSet D →
      ∀ B, (I.event s D).pull B = sandwich J.toContinuousLinearMap ((P.event s D).pull B))
    (ρ : Density (Idle F R)) (A : X × Y → Op (joint K R)) :
    (advance (initial s ρ) (extendInstrument R I)).evaluate A =
      (advance (initial s (includeDensity J ρ)) (extendInstrument R P)).evaluate A := by
  let V := advance (initial s ρ) (extendInstrument R I)
  let W := advance (initial s (includeDensity J ρ)) (extendInstrument R P)
  have ht (D) (hd : MeasurableSet D) (T) : V.read D T = W.read D T := by
    simp only [V,W,advanceRead _ _ hd,initial,integral_dirac]
    exact extendAfterIso J (he _ ((measurable_const.prodMk measurable_id) hd)) ρ T
  obtain ⟨hl,hs⟩ := Ensemble.sameOfReadings ht
  change V.evaluate A = W.evaluate A
  rw [Ensemble.evaluate,Ensemble.evaluate,← hl]
  exact integral_congr_ae (hs.mono fun x hx => hx _)

variable {L M : Between H K} (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1)

theorem portRecords (ρ : Density (Idle H R)) :
    ReadingBound (advance (initial () ρ) (extendInstrument R (portInstrument L hl)))
      (advance (initial () ρ) (extendInstrument R (portInstrument M hm)))
      (2 * (‖L - M‖ + Real.sqrt (2 * ‖L - M‖))) := by
  let J := portColumn L hl
  let Z := portColumn M hm
  have hi : predual (includeDensity J ρ) (includeDensity Z ρ) ≤
      2 * (‖L - M‖ + Real.sqrt (2 * ‖L - M‖)) := by
    apply csSup_le (Set.nonempty_of_mem (zeroReading _ _))
    rintro _ ⟨T,_,ht,rfl⟩
    rw [pushReading J ρ,pushReading Z ρ]
    exact (idleOutput J.norm_toContinuousLinearMap_le Z.norm_toContinuousLinearMap_le ρ ht).trans
      (mul_le_mul_of_nonneg_left (completedError hl hm) zero_le_two)
  intro A ha hb
  rw [firstAfterIso J (P := portPointer K H) () (fun D _ => readout L hl D),
    firstAfterIso Z (P := portPointer K H) () (fun D _ => readout M hm D)]
  exact ((ReadingBound.initialBound (H := joint (ports K H) R) () hi).next
    (extendInstrument R (portPointer K H))) A ha hb

variable {c : Constants} {x : Realized c} {g s n d m : ℕ} {Mask : Type} [Finite Mask]
    {G : ℕ → Hilbert} {S : Set (Fin n → ℝ)} {b : OrthonormalBasis (Fin d) ℂ (G 0).E}
    {level : Mask → SettingAt x g s → Level}
    {U : Mask → SettingAt x g s → (Fin n → ℝ) → Stages G}
    {V : Mask → (Fin n → ℝ) → Stages G}

/-- Both whole runs may lose mass. One rectangle works for every
registered input, idle, common processor and adaptive continuation
after adding the two actual defect columns. -/
theorem portsOnAssignment (h : MixedCounts x) (hl : ∀ k, Eligible (level k))
    (hS : IsCompact S) (ht : ReachedTests x b m S level U V) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : SettingAt x g s, N ≤ a.g → N ≤ a.s →
      ∀ k, ∀ t ∈ S, ∀ hu : ContractiveUntil (U k a t) m, ∀ hv : ContractiveUntil (V k t) m,
      let J := portColumn _ (runBound _ hu)
      let Z := portColumn _ (runBound _ hv)
      ∃ δ, 0 ≤ δ ∧ δ < ε ∧
        (∀ (F : Hilbert) (P : Channel (ports (G m) (G 0)) F),
          JointComparison (process P J) (process P Z) δ ∧
          ∀ promise, completeError (process P J) (process P Z) promise ≤ δ) ∧
        ∀ (R : Type) [Countable R] (ρ : Density (Idle (G 0) R)),
          ReadingBound
            (advance (initial () ρ) (extendInstrument R (portInstrument _ (runBound _ hu))))
            (advance (initial () ρ) (extendInstrument R (portInstrument _ (runBound _ hv)))) δ := by
  apply Setting.eventually_removal.mp
  apply eventually_all.mpr
  intro k
  let E (p : SettingAt x g s × (Fin n → ℝ)) := 2 * reachedCost (U k p.1 p.2) (V k p.2) b m
  have he : Tendsto E ((Setting.removal g s x.Q.cutoff.series.threshold) ×ˢ 𝓟 S) (𝓝 0) :=
    costLimit (reachedOnAssignment h hl hS ht k)
  have hz := he.add (he.sqrt.const_mul 2)
  rw [Real.sqrt_zero,mul_zero,zero_add] at hz
  filter_upwards [eventually_prod_principal_iff.mp (hz.eventually (gt_mem_nhds hε))]
    with a ha t ht' hu hv
  let J := portColumn _ (runBound _ hu)
  let Z := portColumn _ (runBound _ hv)
  let e := ‖runTo (U k a t) m - runTo (V k t) m‖
  have hd : 2 * ‖J.toContinuousLinearMap - Z.toContinuousLinearMap‖ ≤ 2 * (e + Real.sqrt (2 * e)) :=
    mul_le_mul_of_nonneg_left (completedError (runBound _ hu) (runBound _ hv)) zero_le_two
  refine ⟨2 * (e + Real.sqrt (2 * e)),by unfold e; positivity,?_,fun F P => ?_,
    fun R _ ρ => portRecords _ _ ρ⟩
  · have hr := runEstimate _ (V k t) b hu
    apply lt_of_le_of_lt _ (ha t ht')
    rw [mul_add]
    have hcost := mul_le_mul_of_nonneg_left hr zero_le_two
    exact add_le_add hcost (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcost) zero_le_two)
  exact ⟨processedJoint P J Z hd,fun r => (processedDistance P J Z r).trans hd⟩

end QG.Witness
