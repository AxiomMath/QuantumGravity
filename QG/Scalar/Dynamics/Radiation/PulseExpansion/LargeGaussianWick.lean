import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeTangentFock

/-! The limiting real-pairing fields have the Gaussian joint law on the
same Fock vacuum, including for a singular covariance. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry.Gauge
open private continuous_dot4 dot4_sum dot4_smul_left from QG.Scalar.Fields.Returns.Laws.MomentLimit
open private characteristic_hilbert dot4_coord continuous_chargeCoord coord_quantum jump_integrable
  from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private displacement_vacuum_vertical from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeTangentFock

private theorem dot4_add_left (u v p : Four) : dot4 (u+v) p = dot4 u p + dot4 v p := by
  simp only [dot4, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

private theorem dot4_add_right (u v p : Four) : dot4 u (v+p) = dot4 u v + dot4 u p := by
  simp only [dot4, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private theorem cis_add' (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp only [cis,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem chargeCharacters_determine : Determines (fun u p : Four => cis (dot4 u p)) := by
  intro μ ν _ _ h
  let t := MeasurableEquiv.toLp 2 Four
  apply t.map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext u
  change charFun (μ.map (WithLp.toLp 2)) u = charFun (ν.map (WithLp.toLp 2)) u
  rw [characteristic_hilbert,characteristic_hilbert]
  exact h (WithLp.ofLp u)

private def chargeAmpLinear (c : Constants) (r : Amp) : Four →ₗ[ℝ] Amp where
  toFun u := weightedAmp r fun k => dot4 u (quantum c k)
  map_add' u v := by
    funext k
    simp only [weightedAmp,dot4_add_left,Pi.add_apply,add_smul]
  map_smul' b u := by
    funext k
    simp only [RingHom.id_apply,weightedAmp,dot4_smul_left,Pi.smul_apply,mul_smul]

private def packCharge (a : Index → ℝ) : Four := (a 0, WithLp.toLp 2 fun j : Axis => a j.succ)

private theorem at4_packCharge (a : Index → ℝ) (i : Index) : at4 (packCharge a) i = a i :=
  Fin.cases rfl (fun _ => rfl) i

/-- The smooth return wave supplies the directional one-particle charge
labels used in the Gaussian resolution. -/
theorem chargeGaussian_label_valid (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (u : Four) :
    Amplitude (weightedAmp r fun k => dot4 u (quantum c k)) := by
  let g (i : Index) := weightedAmp r fun k => at4 (quantum c k) i
  have hg (i : Index) : Amplitude (g i) := by
    refine ⟨fun a => ?_,?_⟩
    · have hmeas : AEStronglyMeasurable (fun k => g i k a) volume := by
        change AEStronglyMeasurable (fun k => at4 (quantum c k) i • r k a) volume
        exact (coord_quantum c i).aestronglyMeasurable.smul (hr.1 a).aestronglyMeasurable
      apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
      apply (jump_integrable c hr he i 2).mono' (hmeas.norm.pow 2)
      exact ae_of_all _ fun k => by
        change ‖‖at4 (quantum c k) i • r k a‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _),norm_smul,mul_pow]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (s := Finset.univ)
          (f := fun j => ‖r k j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)) (sq_nonneg _)
    · filter_upwards [hr.2] with k hk
      exact screen_smul (at4 (quantum c k) i : ℂ) hk
  have hSum (s : Finset Index) : Amplitude (∑ i ∈ s, at4 u i • g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero_amplitude
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact amplitude_add (line_valid (hg i) _) ih
  have hEq : weightedAmp r (fun k => dot4 u (quantum c k)) = ∑ i, at4 u i • g i := by
    funext k
    simp only [weightedAmp,dot4_sum,Finset.sum_smul,Finset.sum_apply,Pi.smul_apply,g,mul_smul]
  rw [hEq]
  exact hSum Finset.univ

/-- The limiting directional Weyl lines arise from one joint resolution.
Its vacuum law is the charge Gaussian, with no nonsingularity assumption. -/
theorem chargeGaussian_fock_resolution {H : Hilbert} (S : Sectors H)
    (c : Constants) (r : Amp)
    (hValid : ∀ u : Four, Amplitude (weightedAmp r fun k => dot4 u (quantum c k)))
    {ν : Measure Four} [IsProbabilityMeasure ν]
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) :
    ∃ A : Spectral H Four, A.law S.vac = ν ∧ ∀ (u : Four) (v : H.E),
      S.displacement (Complex.I • weightedAmp r (fun k => dot4 u (quantum c k))) v =
        A.bounded (fun p => cis (dot4 u p)) v := by
  let g := chargeAmpLinear c r
  have hg (u : Four) : Amplitude (g u) := hValid u
  let G : Four →ₗ[ℝ] RealFrameAmbient :=
    { toFun u := ampLp (g u)
      map_add' u v := by rw [map_add,ampLp_add (hg u) (hg v)]
      map_smul' a u := by
        rw [map_smul]
        exact (ampLp_smul (a : ℂ) (hg u)) }
  let V (u : Four) := S.displacement (Complex.I • g u)
  have hCov (u v : Four) : pairAmp (g u) (g v) =
      ((∫ k, dot4 u (quantum c k) * dot4 v (quantum c k) * sq r k : ℝ) : ℂ) :=
    charge_label_pairing r _ _
  have hv₀ (u : Four) : ⟪S.vac,V u S.vac⟫_ℂ = (Real.exp (-quadCharge c r u / 2) : ℂ) := by
    have hQ : pairAmp (g u) (g u) = (quadCharge c r u : ℂ) := by
      rw [hCov,quadCharge]
      simp only [pow_two]
    dsimp only [V]
    rw [displacement_vacuum_vertical S (hg u),hQ,Complex.ofReal_exp]
    push_cast
    rfl
  let ℓ (f : ValidAmp) : Four →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp
      (((innerSL ℂ (ampLp f.val)).restrictScalars ℝ).toLinearMap.comp G)
  let D (f : ValidAmp) := packCharge (fun i => 2 * ℓ f (unit4 i))
  have hℓ (f : ValidAmp) (u : Four) : ℓ f u = (pairAmp (g u) f.val).re := by
    change (⟪ampLp f.val,ampLp (g u)⟫_ℂ).re = _
    rw [ampLp_inner f.property (hg u),← pair_conj (g u) f.val,Complex.conj_re]
  have hD (f : ValidAmp) (u : Four) : dot4 u (D f) = 2 * (pairAmp (g u) f.val).re := by
    rw [dot4_sum,← hℓ]
    simp only [D,at4_packCharge]
    calc
      _ = 2 * ∑ i, at4 u i * ℓ f (unit4 i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 2 * ℓ f (∑ i, at4 u i • unit4 i) := by simp only [map_sum,map_smul,smul_eq_mul]
      _ = _ := by rw [unit_expansion]
  let μ (f : ValidAmp) := ν.map fun p => p + D f
  have hp (u : Four) : IsBoundedBorel (fun p => cis (dot4 u p)) := by
    refine ⟨?_,1,fun p => (cis_unit _).le⟩
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (continuous_dot4 u).measurable))
  have hDiag (f : ValidAmp) (u : Four) :
      ⟪S.displacement f.val S.vac,V u (S.displacement f.val S.vac)⟫_ℂ =
        ∫ p, cis (dot4 u p) ∂μ f := by
    have hPhase : (pairAmp (Complex.I • g u) f.val).im = -(pairAmp (g u) f.val).re := by
      rw [pair_smul_left,Complex.conj_I]
      simp [Complex.mul_im]
    have hE : Complex.exp (-2 * Complex.I * ((pairAmp (Complex.I • g u) f.val).im : ℝ)) =
        cis (dot4 u (D f)) := by
      rw [hPhase,hD,cis]
      push_cast
      congr 1
      ring
    rw [show V u (S.displacement f.val S.vac) =
      Complex.exp (-2 * Complex.I * (pairAmp (Complex.I • g u) f.val).im) •
        S.displacement f.val (V u S.vac) from
          S.displacement_swap (amplitude_smul _ (hg u)) f.property S.vac,
      inner_smul_right,(S.displacement f.val).inner_map_map,hE,hv₀]
    have hc : Continuous (fun p : Four => cis (dot4 u p)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_dot4 u)))
    rw [show μ f = ν.map (fun p => p + D f) from rfl,
      integral_map (by fun_prop) hc.aestronglyMeasurable]
    calc
      _ = cis (dot4 u (D f)) * ∫ p, cis (dot4 u p) ∂ν := by rw [← characteristic,hν]
      _ = ∫ p, cis (dot4 u (D f)) * cis (dot4 u p) ∂ν := (integral_const_mul ..).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => by
          change cis (dot4 u (D f)) * cis (dot4 u p) = cis (dot4 u (p + D f))
          rw [dot4_add_right,cis_add',mul_comm]
  obtain ⟨A,hA,hVA⟩ := spectralOfCharacters (fun u p : Four => cis (dot4 u p)) hp
    (by funext p; simp [dot4,cis])
    (by intro u v; funext p; simp only [dot4_add_left,cis_add',Pi.mul_apply])
    (by intro u; funext p
        rw [← neg_one_smul ℝ u,dot4_smul_left,neg_mul,one_mul]
        change cis (-dot4 u p) = conj (cis (dot4 u p))
        rw [cis,cis, ← Complex.exp_conj]
        simp only [Complex.ofReal_neg,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,mul_neg])
    chargeCharacters_determine V (fun u v ψ => by
      have hP : (pairAmp (Complex.I • g u) (Complex.I • g v)).im = 0 := by
        rw [pair_smul_left,pair_smul_right,Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,
          neg_neg,one_mul,hCov,Complex.ofReal_im]
      dsimp only [V]
      rw [S.displacement_mul (amplitude_smul _ (hg u)) (amplitude_smul _ (hg v)),
        ordinaryPhase,hP,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,map_add,smul_add])
    S.translate_total (μ := μ) (fun f => inferInstance) hDiag
  refine ⟨A,?_,hVA⟩
  have hzero := hA ⟨0,zero_amplitude⟩
  rw [S.displacement_zero] at hzero
  have hDz : D ⟨0,zero_amplitude⟩ = 0 := by
    have hZero i : ℓ ⟨0,zero_amplitude⟩ (unit4 i) = 0 := by rw [hℓ]; simp [pairAmp]
    simp only [D,hZero,mul_zero,packCharge]
    rfl
  change A.law S.vac = ν.map (fun p => p + D ⟨0,zero_amplitude⟩) at hzero
  simpa only [hDz,add_zero,Measure.map_id'] using hzero

/-- Every Gaussian mixed moment is the Wick contraction of the limiting
one-particle charge labels on the same vacuum. -/
theorem chargeGaussian_word_wick {H : Hilbert} (S : Sectors H) (c : Constants) (r : Amp)
    (hValid : ∀ u : Four, Amplitude (weightedAmp r fun k => dot4 u (quantum c k)))
    {ν : Measure Four} [IsProbabilityMeasure ν]
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2))
    (xs : List Index) :
    Integrable (chargeWord xs) ν ∧
      ((∫ p, chargeWord xs p ∂ν : ℝ) : ℂ) = wickSum (fun i j =>
        pairAmp (weightedAmp r fun k => at4 (quantum c k) i)
          (weightedAmp r fun k => at4 (quantum c k) j)) xs := by
  obtain ⟨A,hLaw,hWeyl⟩ := chargeGaussian_fock_resolution S c r hValid hν
  have hCoord (i : Index) (t : ℝ) (p : Four) : dot4 (t • unit4 i) p = t * at4 p i :=
    dot4_coord i t p
  have hCoord₁ (i : Index) (p : Four) : dot4 (unit4 i) p = at4 p i := by
    simpa only [one_smul,one_mul] using hCoord i 1 p
  let g (i : Index) : ValidAmp := ⟨weightedAmp r fun k => at4 (quantum c k) i,
    by simpa only [hCoord₁] using hValid (unit4 i)⟩
  let L (i : Index) := Classical.choice (oneDateLadder_exists S (g i).property)
  let Y (i : Index) := chargeCoordinateSpectrum A (T := id) measurable_id i
  have hStone (i : Index) : Stone (Y i) (fun t : ℝ => S.displacement (t • (Complex.I • (g i).val))) := by
    apply stoneOfGroup
    intro t v
    rw [show (Y i).bounded (wave t) = A.bounded ((wave t) ∘ (fun p => at4 p i)) from
      marginalBounded A (continuous_chargeCoord i).measurable (waveBB t)]
    have hAmp : Complex.I • weightedAmp r (fun k => dot4 (t • unit4 i) (quantum c k)) =
        t • (Complex.I • (g i).val) := by
      funext k
      simp only [hCoord,g,weightedAmp,Pi.smul_apply,mul_smul,smul_comm Complex.I t]
    rw [← hAmp,hWeyl]
    congr 2
    funext p
    simp only [hCoord,cis,wave,Function.comp_apply]
  obtain ⟨y,hy,hWick⟩ := fockVacuum_wick S g L xs
  have hGraph (i : Index) (v z : H.E) :
      Graph (L i).Y.operator v z → Graph (Y i).operator v z :=
    fun h => ((hStone i).2 v z).mp (((L i).vertical.2 v z).mpr h)
  have hOrdered (ys : List Index) (v : H.E) (hv : fieldGraphs (fun i => (L i).Y) S.vac ys v) :
      fieldGraphs Y S.vac ys v := by
    induction ys generalizing v with
    | nil => exact hv
    | cons i ys ih =>
      obtain ⟨z,hz,hvz⟩ := hv
      exact ⟨z,ih z hz,hGraph i z v hvz⟩
  have hMoment := chargeWord_integral_of_ordered A (T := id) measurable_id xs (hOrdered xs y hy)
  rw [hLaw,Measure.map_id] at hMoment
  exact ⟨hMoment.1,hMoment.2.trans hWick⟩

variable {c : Constants}

theorem chargeGaussian_coordinate_valid {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (i : Index) :
    Amplitude (weightedAmp r fun k => at4 (quantum c k) i) := by
  have hCoord (p : Four) : dot4 (unit4 i) p = at4 p i := by
    simpa only [one_smul, one_mul] using dot4_coord i 1 p
  simpa only [hCoord] using chargeGaussian_label_valid c hr he (unit4 i)

end QG.Scalar.Dynamics.Radiation
