import QG.Scalar.Scattering.DatedPackets.DatedShearTensor
import QG.Scalar.Scattering.Products.SingleRange
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedColumnL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Recover the one-particle wave from a screened test on the two-daughter plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields

private theorem datedJoinWave_indicator (d : Component) {s : Set Space3}
    (hs : MeasurableSet s) (hfin : volume s < ⊤) :
    Amplitude (fun k => s.indicator (fun _ => (1 : ℂ)) k • screenCoordinate d k) := by
  refine ⟨fun a => ?_, ae_of_all _ fun k => screen_smul _ (screenCoordinate_screen d k)⟩
  let _ : IsFiniteMeasure ((volume : Measure Space3).restrict s) := ⟨by simpa using hfin⟩
  have he : (fun k => (s.indicator (fun _ => (1 : ℂ)) k • screenCoordinate d k) a) =
      s.indicator (fun k => screenCoordinate d k a) := by
    funext k
    by_cases hk : k ∈ s <;> simp [hk]
  rw [he, memLp_indicator_iff_restrict hs.nullMeasurableSet]
  exact MemLp.of_bound (measurable_screenCoordinate d a).aestronglyMeasurable 6
    (ae_of_all _ (trial_screenCoordinate_norm_le d a))

private def datedJoinWave_split : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv z := Prod.ext (by simp) rfl
  right_inv z := Prod.ext rfl (by simp)
  measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst

private theorem datedJoinWave_split_preserving :
    MeasurePreserving datedJoinWave_split
      ((volume : Measure Space3).prod volume) volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_prod_sub_swap _ _

private theorem datedJoinWave_trim (F : Space3 × Space3 → ℂ) {s : Set Space3}
    (hs : MeasurableSet s)
    (h : Integrable (fun z => F z * conj (s.indicator (fun _ => (1 : ℂ)) (z.1 + z.2)))) :
    Integrable (fun z : Space3 × Space3 => F (z.2, z.1-z.2))
      ((volume.restrict s).prod volume) ∧
      (∫ z, F z * conj (s.indicator (fun _ => (1 : ℂ)) (z.1 + z.2))) =
        ∫ k in s, ∫ y, F (y,k-y) := by
  let K (z : Space3 × Space3) := F (z.2, z.1-z.2)
  let J (z : Space3 × Space3) := F z * conj (s.indicator (fun _ => (1 : ℂ)) (z.1 + z.2))
  have hPoint (z : Space3 × Space3) :
      J (datedJoinWave_split z) = (s ×ˢ univ).indicator K z := by
    have hSum : z.2 + (z.1-z.2) = z.1 := by abel
    change K z * conj (s.indicator (fun _ => (1 : ℂ)) (z.2 + (z.1-z.2))) = _
    rw [hSum]
    by_cases hz : z.1 ∈ s <;> simp [hz]
  have hMeas : MeasurableSet (s ×ˢ (univ : Set Space3)) := hs.prod MeasurableSet.univ
  have hIndicator : Integrable ((s ×ˢ univ).indicator K) ((volume : Measure Space3).prod volume) :=
    (datedJoinWave_split_preserving.integrable_comp_of_integrable (g := J) h).congr
      (ae_of_all _ hPoint)
  have hK : Integrable K ((volume.restrict s).prod volume) := by
    have hk := (integrable_indicator_iff hMeas).mp hIndicator
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hk
  refine ⟨hK, ?_⟩
  calc
    _ = ∫ z, J (datedJoinWave_split z) ∂(volume : Measure Space3).prod volume :=
      (datedJoinWave_split_preserving.integral_comp' J).symm
    _ = ∫ z in s ×ˢ univ, K z ∂(volume : Measure Space3).prod volume := by
      rw [← integral_indicator hMeas]
      exact integral_congr_ae (ae_of_all _ hPoint)
    _ = _ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod K hK]

private theorem datedJoinWave_fibre_integrable (F : Space3 × Space3 → ℂ)
    (hF : ∀ s : Set Space3, MeasurableSet s → volume s < ⊤ →
      Integrable (fun z : Space3 × Space3 => F (z.2,z.1-z.2)) ((volume.restrict s).prod volume)) :
    ∀ᵐ k : Space3 ∂volume, Integrable (fun y => F (y,k-y)) := by
  let μ : Measure Space3 := volume
  have hAll : ∀ᵐ k ∂μ, ∀ n : ℕ, k ∈ spanningSets μ n →
      Integrable (fun y => F (y,k-y)) := by
    apply ae_all_iff.mpr
    intro n
    have hs := measurableSet_spanningSets μ n
    exact (ae_restrict_iff' hs).mp ((hF _ hs (measure_spanningSets_lt_top μ n)).prod_right_ae)
  filter_upwards [hAll] with k hk
  exact hk _ (mem_spanningSetsIndex μ k)

/-- The screened one-particle test pairing determines the corresponding
wave component almost everywhere by integration at fixed total momentum. -/
theorem datedJoinWave_of_screened_pairing {c : Constants} {x : Realized c}
    (p : Packets x) (v : x.H.E) (d : Component) (F : Space3 × Space3 → ℂ)
    (hPair : ∀ h : Space3 → ℂ, Amplitude (fun k => h k • screenCoordinate d k) →
      ⟪p.single (fun k => h k • screenCoordinate d k), v⟫_ℂ =
        (∫ z, F z * conj (h (z.1+z.2))) ∧
      Integrable (fun z => F z * conj (h (z.1+z.2)))) :
    ∀ᵐ q : Shell 1 ∂volume, x.F.wave 1 v q (fun _ => d) = ∫ y, F (y,q 0-y) := by
  let P := x.F.number.P ({1} : Set ℝ)
  have hMeas : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hProj : P (P v) = P v := by
    change x.F.number.P {1} (x.F.number.P {1} v) = x.F.number.P {1} v
    rw [← mul_apply_eq_comp, ← x.F.number.inter _ _ hMeas hMeas, inter_self]
  obtain ⟨g, hg, hG⟩ := (single_range p (P v)).mp hProj
  have hAdj : P.adjoint = P := (x.F.number.symm _ hMeas).adjoint_eq
  have hWave : x.F.wave 1 v =ᵐ[volume] oneBody g := by
    have hCount : x.F.wave 1 (P v) =ᵐ[volume] x.F.wave 1 v := by
      change ∀ᵐ q : Shell 1 ∂volume, x.F.wave 1 (P v) q = x.F.wave 1 v q
      simpa only [P, Nat.cast_one, mem_singleton_iff, ite_true] using x.F.count {1} hMeas 1 v
    rw [hG] at hCount
    exact hCount.symm.trans (single_wave p hg)
  have hInner (h : Space3 → ℂ) (hu : Amplitude (fun k => h k • screenCoordinate d k)) :
      ⟪p.single (fun k => h k • screenCoordinate d k), v⟫_ℂ =
        ∫ k, conj (h k) * g k d := by
    let u : Amp := fun k => h k • screenCoordinate d k
    have hFix : P (p.single u) = p.single u := (single_range p _).mpr ⟨u, hu, rfl⟩
    change ⟪p.single u, v⟫_ℂ = _
    calc
      _ = ⟪p.single u, P v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hAdj, hFix]
      _ = _ := by
        rw [hG, single_inner p hu hg, pairAmp]
        apply integral_congr_ae
        filter_upwards [hg.2, ae_momentum_ne_zero] with k hk hne
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          screenCoordinate_pair hne hk d]
  have hLocal (s : Set Space3) (hs : MeasurableSet s) (hfin : volume s < ⊤) :
      Integrable (fun z : Space3 × Space3 => F (z.2,z.1-z.2)) ((volume.restrict s).prod volume) ∧
        (∫ k in s, g k d) = ∫ k in s, ∫ y, F (y,k-y) := by
    let h := s.indicator (fun _ => (1 : ℂ))
    have hu := datedJoinWave_indicator d hs hfin
    have hTest := hPair h hu
    obtain ⟨hInt, hEq⟩ := datedJoinWave_trim F hs hTest.2
    refine ⟨hInt, ?_⟩
    have hInd : (∫ k, conj (h k) * g k d) = ∫ k in s, g k d := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact ae_of_all _ fun k => by by_cases hk : k ∈ s <;> simp [h, hk]
    exact (hInd.symm.trans (hInner h hu).symm).trans (hTest.1.trans hEq)
  have hFibre : (fun k => g k d) =ᵐ[volume] (fun k => ∫ y, F (y,k-y)) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_
      (fun s hs hfin => (hLocal s hs hfin).1.integral_prod_left)
      (fun s hs hfin => (hLocal s hs hfin).2)
    intro s _ hfin
    let _ : IsFiniteMeasure ((volume : Measure Space3).restrict s) := ⟨by simpa using hfin⟩
    exact ((hg.1 d).restrict s).integrable (by norm_num)
  have hEval : MeasurePreserving (fun q : Shell 1 => q 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  filter_upwards [hWave, hEval.quasiMeasurePreserving.ae hFibre] with q hq hq'
  rw [hq]
  exact hq'

/-- The tensor join wave on the original carrier, with absolutely integrable
relative-momentum fibres for each of the two daughter spin labels. -/
theorem datedShear_tensor_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hfTT : TensorOnly f) (hgTT : TensorOnly g)
    (d : Axis × Axis) :
    let v := (orderedOpening S T).adjoint (orderedPure (p.single f) (p.single g))
    let K (a b : Axis × Axis) (z : Space3 × Space3) :=
      (rareShearFilter A.cut 1 z : ℂ) * fastTensorShear c a b d z *
        f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2)
    ∀ᵐ q : Shell 1 ∂volume,
      x.F.wave 1 v q (fun _ => tt d.1 d.2) =
        6 / (c.hbar : ℂ) * ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ y, K a b (y,q 0-y) ∧
      ∀ a b : Axis × Axis, Integrable (fun y => K a b (y,q 0-y)) := by
  intro v K
  let coeff : ℂ := 6 / (c.hbar : ℂ)
  let F (z : Space3 × Space3) := coeff * ∑ a : Axis × Axis, ∑ b : Axis × Axis, K a b z
  have hPair (h : Space3 → ℂ)
      (hu : Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k)) :
      ⟪p.single (fun k => h k • screenCoordinate (tt d.1 d.2) k), v⟫_ℂ =
        (∫ z, F z * conj (h (z.1+z.2))) ∧
      Integrable (fun z => F z * conj (h (z.1+z.2))) := by
    obtain ⟨hMatrix, hInt⟩ := datedShear_tensor p hT hF hf hg hfTT hgTT d h hu
    have hFactor (z : Space3 × Space3) : F z * conj (h (z.1+z.2)) =
        coeff * ∑ a : Axis × Axis, ∑ b : Axis × Axis, K a b z * conj (h (z.1+z.2)) := by
      simp only [F, mul_assoc, Finset.sum_mul]
    constructor
    · refine hMatrix.trans ?_
      change coeff * (∑ a : Axis × Axis, ∑ b : Axis × Axis,
        ∫ z, K a b z * conj (h (z.1+z.2))) = _
      have hRow (a : Axis × Axis) :
          (∑ b : Axis × Axis, ∫ z, K a b z * conj (h (z.1+z.2))) =
            ∫ z, ∑ b : Axis × Axis, K a b z * conj (h (z.1+z.2)) :=
        (integral_finsetSum _ (fun b _ => hInt a b)).symm
      simp_rw [hRow]
      rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hInt a b)),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => (hFactor z).symm)
    · simp_rw [hFactor]
      exact (integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hInt a b))).const_mul coeff
  have hInt (a b : Axis × Axis) : ∀ᵐ k : Space3 ∂volume, Integrable (fun y => K a b (y,k-y)) := by
    apply datedJoinWave_fibre_integrable
    intro s hs hfin
    have hu := datedJoinWave_indicator (tt d.1 d.2) hs hfin
    obtain ⟨_, hI⟩ := datedShear_tensor p hT hF hf hg hfTT hgTT d _ hu
    exact (datedJoinWave_trim (K a b) hs (hI a b)).1
  have hEval : MeasurePreserving (fun q : Shell 1 => q 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have hTerms := hEval.quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hInt a b)
  filter_upwards [datedJoinWave_of_screened_pairing p v (tt d.1 d.2) F hPair, hTerms]
    with q hq hqInt
  refine ⟨?_, hqInt⟩
  rw [hq]
  symm
  have hRow (a : Axis × Axis) :
      (∑ b : Axis × Axis, ∫ y, K a b (y,q 0-y)) =
        ∫ y, ∑ b : Axis × Axis, K a b (y,q 0-y) :=
    (integral_finsetSum _ (fun b _ => hqInt a b)).symm
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hqInt a b)),
    ← integral_const_mul]

end QG.Scalar.Scattering
