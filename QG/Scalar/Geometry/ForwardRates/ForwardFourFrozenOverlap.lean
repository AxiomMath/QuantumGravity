import QG.Scalar.Geometry.ForwardRates.ForwardPrimalOverlap

/-! Frozen overlap of the represented order-four stationary root with the literal slab solve. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open private freezeAuxiliaryMultipliers_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private baseRates_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction
open private lpNorm_prodMk_le from QG.Scalar.Geometry.MassVariation.MassRayHomogeneousNorm

private theorem frozen_value_decompose (Y : Amp) (a b : Aux) (x : Space3) :
    (baseDensityValues units Y (freezeAuxiliaryMultipliers a b) x).coords =
      (forwardMetricValue Y b x, ((baseDensityValues units Y a x).coords).2) := by
  simp only [baseDensityValues, densityValues, DensityValues.coords, forwardMetricValue,
    Energy.metric_data]
  rfl

private theorem frozen_rate_decompose (Y : Amp) (a b : Aux) (x : Space3) :
    (baseDensityRates units Y (freezeAuxiliaryMultipliers a b) x).coords =
      ((forwardPrimalRate Y b x).1,
        (forwardPrimalRate Y b x).2, ((baseDensityRates units Y a x).coords).2.2) := by
  simp only [baseDensityRates, densityRates, DensityRates.coords, forwardPrimalRate,
    Energy.metric_data, Energy.momentum_data]
  rfl

/-- On each accepted date, compare the lower root and the literal
order-six slab solver. Smallness of the actual full metric in the
uniform norm and of the full metric-gradient and momentum in spatial
Lebesgue L³ suffices for the upper endpoint. The scalar and multiplier
parts of the frozen test are supplied by the lower root. -/
theorem radial_forward_orderFour_overlap_of_primal_close
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ v > (0 : ℝ), ∃ k > (0 : ℝ), ∀ t ∈ K,
      ∀ {I : Set ℝ} {f : ℝ → Amp} {d : ℝ} {B : ℕ → ℝ},
      t ∈ I → slab I A.y d f A.solve →
      Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t) →
      ∀ (a : Aux) (z : AuxiliarySlot → ScalarCompletion 4),
      Energy.RegularPoint units (f t) a → (∀ u ∈ auxFields a, ContDiff ℝ 2 u) →
      (∀ w : TestAux, compactAux w → weakVariation units (f t) a (testAux w) = 0) →
      (∀ q x, dirichletValue 2 (z q) x = auxiliarySlot a q x) →
      let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
      let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
      let V (x : Space3) := (baseDensityValues units (f t) a x).coords
      let D (x : Space3) := (baseDensityRates units (f t) a x).coords
      let H := forwardMetricValue (f t) (A.solve t (f t))
      let H₀ := forwardMetricValue (A.y t) (A.a t)
      let R := forwardPrimalRate (f t) (A.solve t (f t)) - forwardPrimalRate (A.y t) (A.a t)
      (∀ x, ‖V x - V₀ x‖ < v ∧ ‖H x - H₀ x‖ < v) →
      MemLp (D - D₀) 3 volume → lpNorm (D - D₀) 3 volume < k →
      MemLp R 3 volume → lpNorm R 3 volume < k →
      a = A.solve t (f t) := by
  obtain ⟨v,hv,k,hk,hUnique⟩ := radial_lowerStationary_eq_of_frozenPrimal_close_on_compact A hK 1
  refine ⟨v,hv,k/4,by positivity,fun t ht I f d B hIn hSlab hChart a z ha hAs hA₀ hz => ?_⟩
  intro V₀ D₀ V D H H₀ R hV hDLp hD hRLp hR
  let Y := f t
  let b := A.solve t Y
  let F := freezeAuxiliaryMultipliers a b
  let VF (x : Space3) := (baseDensityValues units Y F x).coords
  let DF (x : Space3) := (baseDensityRates units Y F x).coords
  have hY := (hSlab.2 t hIn).1.1
  have hNear := (hSlab.2 t hIn).1.2
  have hb : Energy.Stationary units Y 0 b := (hSlab.2 t hIn).2.1
  have hbr := Energy.regularPoint_of_stationary hb hY
  have hBs (u : Function3) (hu : u ∈ auxFields b) := (hb.regular u hu).1 2
  choose w _ hw using fun q => radial_chart_auxiliary_representative (s := 2) (j := 6) (by decide)
    hChart hY hNear q
  have hReg {c : Aux} (hp : Energy.RegularPoint units Y c)
      (hs : ∀ u ∈ auxFields c, ContDiff ℝ 2 u) :
      Continuous (fun x => (baseDensityValues units Y c x).coords) ∧
        Continuous (fun x => (baseDensityRates units Y c x).coords) := by
    obtain ⟨hM,hP,hPi,hPhi,hN,hShift⟩ := baseRates_continuous hp hY hs
    exact ⟨(continuous_pi fun i => continuous_pi fun j => (hp.metric i j).continuous).prodMk
      (hp.n.continuous.prodMk (continuous_pi fun i => (hp.v i).continuous)),
      (continuous_pi fun k => continuous_pi fun i => continuous_pi fun j => hM k i j).prodMk
        ((continuous_pi fun i => continuous_pi fun j => hP i j).prodMk
          (hPi.prodMk ((continuous_pi hPhi).prodMk ((continuous_pi hN).prodMk
            (continuous_pi fun i => continuous_pi fun j => hShift i j)))))⟩
  have hVa := hReg ha hAs
  obtain ⟨hf,hFs⟩ := freezeAuxiliaryMultipliers_two hY ha hbr hAs hBs
  have hVf := hReg hf hFs
  have hRate0 : MemLp D₀ 3 volume := (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hRateA : MemLp D 3 volume := by
    simpa only [sub_add_cancel] using hDLp.add hRate0
  let r₁ (x : Space3) := (R x).1
  let r₂ (x : Space3) := (R x).2
  let r₃ (x : Space3) := ((D-D₀) x).2.2
  have h₁ : MemLp r₁ 3 volume := hRLp.fst
  have h₂ : MemLp r₂ 3 volume := hRLp.snd
  have h₃ : MemLp r₃ 3 volume := hDLp.snd.snd
  have hEq : DF-D₀ = fun x => (r₁ x,r₂ x,r₃ x) := by
    funext x
    change DF x - D₀ x = _
    rw [show DF x = (forwardPrimalRate Y b x |>.1, forwardPrimalRate Y b x |>.2, (D x).2.2)
      from frozen_rate_decompose Y a b x]
    simp only [r₁,r₂,r₃,R,D₀,baseDensityRates,densityRates,DensityRates.coords,
      Energy.metric_data,Energy.momentum_data,forwardPrimalRate,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,Y,b]
    rfl
  have h₂₃ : MemLp (fun x => (r₂ x,r₃ x)) 3 volume := MemLp.of_fst_snd ⟨h₂,h₃⟩
  have hRateFSub : MemLp (DF-D₀) 3 volume := by rw [hEq]; exact MemLp.of_fst_snd ⟨h₁,h₂₃⟩
  have hRateF : MemLp DF 3 volume := by
    simpa only [sub_add_cancel] using hRateFSub.add hRate0
  have h₁b : lpNorm r₁ 3 volume ≤ lpNorm R 3 volume := by
    simpa only [lpNorm_norm hRLp.aestronglyMeasurable] using
      lpNorm_mono_real hRLp.norm (f := r₁) (fun x => norm_fst_le (R x))
  have h₂b : lpNorm r₂ 3 volume ≤ lpNorm R 3 volume := by
    simpa only [lpNorm_norm hRLp.aestronglyMeasurable] using
      lpNorm_mono_real hRLp.norm (f := r₂) (fun x => norm_snd_le (R x))
  have h₃b : lpNorm r₃ 3 volume ≤ lpNorm (D-D₀) 3 volume := by
    simpa only [lpNorm_norm hDLp.aestronglyMeasurable] using
      lpNorm_mono_real hDLp.norm (f := r₃)
        (fun x => (norm_snd_le ((D-D₀) x).2).trans (norm_snd_le ((D-D₀) x)))
  have hFb : lpNorm (DF-D₀) 3 volume < k := by
    rw [hEq]
    have hSum := (lpNorm_prodMk_le h₁ h₂₃).trans
      (add_le_add le_rfl (lpNorm_prodMk_le h₂ h₃))
    linarith
  refine hUnique t ht Y a b hY ha hbr hAs hBs hA₀
    (stationary_compact_weak_zero hb hY) z w hz hw
    ⟨hVa.1,hVf.1,hVa.2,hVf.2,hRateA,hRateF⟩ ?_ ⟨by linarith,hFb⟩
  intro x
  have hTail := (norm_snd_le (V x - V₀ x)).trans_lt (hV x).1
  refine ⟨(hV x).1, ?_⟩
  change ‖VF x - V₀ x‖ < v
  rw [show VF x = (forwardMetricValue Y b x,(V x).2) from frozen_value_decompose Y a b x]
  apply max_lt_iff.mpr
  refine ⟨?_, hTail⟩
  simp only [V₀,baseDensityValues,densityValues,DensityValues.coords,Energy.metric_data,Prod.fst_sub]
  exact (hV x).2

/-- If the continuous primal test is below the uniform neighbourhood margin,
the order-four stationary root equals the literal order-six solve when the
lower root itself satisfies the frozen value and rate tests. -/
theorem radial_forward_orderFour_overlap_of_primal_test
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ r > (0 : ℝ), ∀ t ∈ K,
      ∀ {I : Set ℝ} {f : ℝ → Amp} {d : ℝ} {B : ℕ → ℝ},
      t ∈ I → slab I A.y d f A.solve →
      Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t) →
      ∀ (a : Aux) (z : AuxiliarySlot → ScalarCompletion 4),
      Energy.RegularPoint units (f t) a → (∀ u ∈ auxFields a, ContDiff ℝ 2 u) →
      (∀ w : TestAux, compactAux w → weakVariation units (f t) a (testAux w) = 0) →
      (∀ q x, dirichletValue 2 (z q) x = auxiliarySlot a q x) →
      let b := A.solve t (f t)
      let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
      let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
      let V (x : Space3) := (baseDensityValues units (f t) a x).coords
      let D (x : Space3) := (baseDensityRates units (f t) a x).coords
      (∀ x, ‖V x - V₀ x‖ < r) → MemLp (D - D₀) 3 volume → lpNorm (D - D₀) 3 volume < r →
      (∃ C : ℝ,
        ForwardPrimalSlices ({0} : Set ℝ) (fun _ => spatialMetric units (f t) b)
          (fun _ => spatialMomentum units (f t) b) C ∧
        ForwardPrimalSlices ({0} : Set ℝ) (fun _ => spatialMetric units (A.y t) (A.a t))
          (fun _ => spatialMomentum units (A.y t) (A.a t)) C) →
      forwardPrimalTest (f t) (A.y t) b (A.a t) < r →
      a = b := by
  obtain ⟨v, hv, k, hk, hOverlap⟩ := radial_forward_orderFour_overlap_of_primal_close A hK
  let r := min v k
  refine ⟨r, lt_min hv hk, fun t ht I f d B htI hSlab hChart a z ha hReg hZero hz => ?_⟩
  intro b V₀ D₀ V D hVal hMem hRate hSlices hTest
  obtain ⟨_, hActual, hCentre⟩ := hSlices
  obtain ⟨hMetric, hRateMem, hRateBound⟩ := forward_primal_test_bounds hActual hCentre
  exact hOverlap t ht htI hSlab hChart a z ha hReg hZero hz
    (fun x => ⟨(hVal x).trans_le (min_le_left v k),
      ((hMetric x).trans_lt hTest).trans_le (min_le_left v k)⟩)
    hMem (hRate.trans_le (min_le_right v k)) hRateMem
    ((hRateBound.trans_lt hTest).trans_le (min_le_right v k))

/-- A single entrance radius and a single frozen neighbourhood work on the
installed buffered slab. At each admissible fixed launch the primal test is
continuous, and every date passing the tests identifies the lower root. -/
theorem radial_forward_buffered_orderFour_overlap_of_primal_test
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t₀ ∈ K, ∀ Y₀, admissible (A.y t₀) ε Y₀ →
      let Y (t : ℝ) := A.flow t₀ t Y₀
      let b (t : ℝ) := A.solve t (Y t)
      let test (t : ℝ) := forwardPrimalTest (Y t) (A.y t) (b t) (A.a t)
      ContinuousOn test K ∧ ∀ t ∈ K, ∀ (a : Aux) (z : AuxiliarySlot → ScalarCompletion 4),
        Energy.RegularPoint units (Y t) a → (∀ u ∈ auxFields a, ContDiff ℝ 2 u) →
        (∀ w : TestAux, compactAux w → weakVariation units (Y t) a (testAux w) = 0) →
        (∀ q x, dirichletValue 2 (z q) x = auxiliarySlot a q x) →
        (∀ x, ‖(baseDensityValues units (Y t) a x).coords -
          (baseDensityValues units (A.y t) (A.a t) x).coords‖ < r) →
        let D := (fun x => (baseDensityRates units (Y t) a x).coords) -
          (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords)
        MemLp D 3 volume → lpNorm D 3 volume < r → test t < r → a = b t := by
  obtain ⟨I,_,_,hKI,_,_,_,d,_,ε₁,hε₁,_,⟨B,hChart⟩,_,_,hMove⟩ := A.moves K hK
  obtain ⟨ε₂,hε₂,hIncrements⟩ := radial_forward_buffered_primal_increments A hK hc
  obtain ⟨ε₃,hε₃,hContinuous⟩ := radial_forward_buffered_primal_test_continuous A hK hc
  obtain ⟨r,hr,hOverlap⟩ := radial_forward_orderFour_overlap_of_primal_test A hK
  let ε := min ε₁ (min ε₂ ε₃)
  refine ⟨ε,lt_min hε₁ (lt_min hε₂ hε₃),r,hr,fun t₀ ht₀ Y₀ hY₀ => ?_⟩
  have hAdmissible {ε' : ℝ} (h : ε ≤ ε') : admissible (A.y t₀) ε' Y₀ :=
    ⟨hY₀.1,hY₀.2.trans_le h⟩
  have hSlab := ((hMove t₀ ht₀).2.2.2.1 Y₀ (hAdmissible (min_le_left _ _))).2
  have hInc := hIncrements t₀ ht₀ Y₀
    (hAdmissible ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C,hC,hActual,_⟩ := hInc false
  obtain ⟨D,hD,hCentre,_⟩ := hInc true
  intro Y b test
  refine ⟨hContinuous t₀ ht₀ Y₀ (hAdmissible ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
  intro t ht a z ha hReg hZero hz hVal dRate hRateMem hRate hTest
  refine hOverlap t ht (hKI ht) hSlab (hChart t (hKI ht)) a z ha hReg hZero hz hVal
    hRateMem hRate ⟨C+D, ?_, ?_⟩ hTest
  · intro _ _ i j
    obtain ⟨hValue,hEntries⟩ := hActual t ht i j
    exact ⟨fun x => (hValue x).trans (le_add_of_nonneg_right hD),hEntries⟩
  · intro _ _ i j
    obtain ⟨hValue,hEntries⟩ := hCentre t ht i j
    exact ⟨fun x => (hValue x).trans (le_add_of_nonneg_left hC),hEntries⟩

end QG.Scalar.Geometry.Dirichlet
