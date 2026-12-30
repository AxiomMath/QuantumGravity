import QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
import QG.Scalar.Scattering.Delay.DelayStarSchur
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedContraction

/-! The cut Cartesian forms for the prescribed pair and ordinary kernels. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.ActiveBands

set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockSlotAbsoluteBound lowerClock_slotTerm lowerClock_slotMeasure lowerClock_slotLeft lowerClock_slotRight
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private leftCartesian rightCartesian shellEnergySet measurableSet_shellEnergySet
  from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private pairSlotTerm pairSlotTerm_absolute_bound from QG.Scalar.Scattering.Delay.DelayStarSchur

private def lowerClock_cutKernel (D : ℝ) {r s : ℕ} (K : KernelRS r s) : KernelRS r s :=
  fun p q i j => if (total p).1 ≤ D then K p q i j else 0

private theorem lowerClock_slot_sqrt_sq {m n : ℕ} (u : LowerClockCartesianL2 m n) :
    Real.sqrt (∫ z, ‖u z‖ ^ 2 ∂lowerClock_cartesianMeasure m n) = ‖u‖ := by
  have h := Recognition.sqNorm (Lp.memLp u)
  rw [Recognition.sqRepEq (Lp.memLp u), Lp.toLp_coeFn] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private theorem lowerClock_slotBound_compensated (p : Packets x) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (i : Spins (2+m)) (j : Spins (2+l))
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (θ : Shell (2+m) × Shell (2+l) → ℝ) (hθ : Measurable θ) (hθ₀ : ∀ z, 0 < θ z)
    {L R : ℝ≥0∞} (hL : L ≠ ⊤) (hR : R ≠ ⊤) (hm : ActiveWeightedMarginals p K i j θ L R) :
    LowerClockSlotAbsoluteBound p K n i j (Real.sqrt L.toReal * Real.sqrt R.toReal) := by
  intro u v
  let U (k : Shell n) : Sector (2+m) := invariant c (fun p _ => u (k,p))
  let V (k : Shell n) : Sector (2+l) := invariant c (fun p _ => v (k,p))
  have ha : (fun z : LowerClockCartesian m n => cartesian c (U z.1) z.2 i) =ᵐ[lowerClock_cartesianMeasure m n] u := by
    have hh := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
      (ν := (volume : Measure (Shell (2+m)))) |>.ae (ae_shell_leg_ne_zero (2+m))
    filter_upwards [hh] with z hz
    have hJ : jac c (c.hbar • z.2) ≠ 0 := by
      unfold jac
      exact (Finset.prod_pos fun a _ => Real.sqrt_pos.mpr
        (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (smul_ne_zero c.quantum.ne' (hz a))))
          (pow_pos c.quantum _))).ne'
    simp only [U, cartesian, invariant, inv_smul_smul₀ c.quantum.ne']
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hJ)
  have hb : (fun z : LowerClockCartesian l n => cartesian c (V z.1) z.2 j) =ᵐ[lowerClock_cartesianMeasure l n] v := by
    have hh := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
      (ν := (volume : Measure (Shell (2+l)))) |>.ae (ae_shell_leg_ne_zero (2+l))
    filter_upwards [hh] with z hz
    have hJ : jac c (c.hbar • z.2) ≠ 0 := by
      unfold jac
      exact (Finset.prod_pos fun a _ => Real.sqrt_pos.mpr
        (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (smul_ne_zero c.quantum.ne' (hz a))))
          (pow_pos c.quantum _))).ne'
    simp only [V, cartesian, invariant, inv_smul_smul₀ c.quantum.ne']
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hJ)
  obtain ⟨hi, hh⟩ := lowerClock_compensatedActiveEntry (n := n) p (by omega) (by omega) K i j hK
    θ hθ hθ₀ hL hR hm U V ((Lp.memLp u).ae_eq ha.symm) ((Lp.memLp v).ae_eq hb.symm)
  have hi' : Integrable (lowerClock_slotTerm c K i j u v) (lowerClock_slotMeasure p m l n) := hi
  refine ⟨hi', ?_⟩
  dsimp only at hh
  change (∫ z, ‖lowerClock_slotTerm c K i j u v z‖ ∂lowerClock_slotMeasure p m l n) ≤ _ at hh
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod] at hh
  change _ ≤ Real.sqrt (L.toReal * (∫ z, ‖cartesian c (U z.1) z.2 i‖ ^ 2
    ∂lowerClock_cartesianMeasure m n)) * Real.sqrt (R.toReal * (∫ z, ‖cartesian c (V z.1) z.2 j‖ ^ 2
    ∂lowerClock_cartesianMeasure l n)) at hh
  rw [integral_congr_ae (ha.mono fun _ h => congrArg (‖·‖ ^ 2) h),
    integral_congr_ae (hb.mono fun _ h => congrArg (‖·‖ ^ 2) h),
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
    lowerClock_slot_sqrt_sq u, lowerClock_slot_sqrt_sq v] at hh
  exact hh.trans_eq (by ring)

private theorem lowerClock_pairSlot_bound (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (n : ℕ) (i j : Spins 2) {C L : ℝ} (hCL : ShellWeightedMarginalAt p K D i j C L) :
    LowerClockSlotAbsoluteBound p (m := 0) (l := 0) (lowerClock_cutKernel D K) n i j (Real.sqrt C * Real.sqrt L) := by
  intro u v
  let ν : Measure (Shell n) := volume
  let μ := p.measure 2 2
  let U := shellEnergySet 2 2 D
  let Z := (Prod.snd : Shell n × (Shell 2 × Shell 2) → Shell 2 × Shell 2) ⁻¹' U
  have hZ : MeasurableSet Z := measurable_snd (measurableSet_shellEnergySet 2 2 D)
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let : SigmaFinite μ := conservation_sigmaFinite hμ
  have hcut : ν.prod (μ.restrict U) = (ν.prod μ).restrict Z := by
    dsimp only [Z]
    rw [← univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  have he : Z.indicator (pairSlotTerm c K i j u v) =ᵐ[ν.prod μ]
      lowerClock_slotTerm c (lowerClock_cutKernel D K) i j u v := by
    filter_upwards [hc] with z hz
    by_cases hD : (total z.2.1).1 ≤ D
    · have hZ' : z ∈ Z := ⟨hD, hz.2.2 ▸ hD⟩
      simp only [indicator_of_mem hZ', pairSlotTerm, lowerClock_slotTerm, lowerClock_cutKernel,
        hD, ite_true, lowerClock_slotLeft, lowerClock_slotRight, leftCartesian, rightCartesian]
      rfl
    · have hZ' : z ∉ Z := fun hz => hD hz.1
      simp only [indicator_of_notMem hZ', lowerClock_slotTerm, lowerClock_cutKernel, hD,
        ite_false, mul_zero, zero_mul]
  obtain ⟨hi, hb⟩ := pairSlotTerm_absolute_bound p K hK D n i j hCL u v
  rw [hcut] at hi hb
  refine ⟨((integrable_indicator_iff hZ).mpr hi).congr he, ?_⟩
  change (∫ z, ‖lowerClock_slotTerm c (lowerClock_cutKernel D K) i j u v z‖ ∂ν.prod μ) ≤ _
  rw [← integral_congr_ae (he.mono fun _ hz => congrArg norm hz)]
  simp_rw [norm_indicator_eq_indicator_norm, integral_indicator hZ]
  exact hb

private theorem lowerClock_markSlot_bound (p : Packets x) (K : KernelRS 2 3)
    (D : ℝ) (n : ℕ) (i : Spins 2) (j : Spins 3) {R : ℝ} (hR : 0 ≤ R)
    (hK : MarkedCartesianBound c (fun z => K z.1 z.2 i j) D R) :
    LowerClockSlotAbsoluteBound p (m := 0) (l := 1) (lowerClock_cutKernel D K) n i j R := by
  intro u v
  let S : Set (LowerClockCartesian 0 n) := {z | (total (c.hbar • z.2)).1 ≤ D}
  have hS : MeasurableSet S := by
    apply measurableSet_le _ measurable_const
    unfold total nullVec
    fun_prop
  let f := S.indicator (⇑u)
  have hf := (Lp.memLp u).indicator hS.nullMeasurableSet
  have hp : p.measure 2 3 = conservingMeasure 2 3 :=
    conservation_unique (p.coarea 2 3 (by decide) (by decide)) (conservingMeasure_spec 2 3)
  have hs (z : Shell n × (Shell 2 × Shell 3)) :
      lowerClock_slotLeft c (m := 0) (l := 1) z ∈ S ↔ (total z.2.1).1 ≤ D := by
    simp only [S, mem_ofPred_eq, lowerClock_slotLeft, smul_inv_smul₀ c.quantum.ne']
  have hzero : ∀ᵐ z ∂((volume : Measure (Shell n)).prod (conservingMeasure 2 3)),
      D < (total z.2.1).1 →
        f (lowerClock_slotLeft c (m := 0) (l := 1) z) = 0 ∨
          v (lowerClock_slotRight c (m := 0) (l := 1) z) = 0 :=
    ae_of_all _ fun z hz => Or.inl (indicator_of_notMem (fun h => hz.not_ge ((hs z).mp h)) _)
  obtain ⟨hi, hb⟩ := hK n f v hf (Lp.memLp v) hzero
  dsimp only at hi hb
  rw [← hp] at hi hb
  have he : (fun z : Shell n × (Shell 2 × Shell 3) =>
      conj ((jac c z.2.2 : ℂ) * v (z.1, c.hbar⁻¹ • z.2.2)) *
        K z.2.1 z.2.2 i j * ((jac c z.2.1 : ℂ) * f (z.1, c.hbar⁻¹ • z.2.1))) =
      lowerClock_slotTerm c (lowerClock_cutKernel D K) i j u v := by
    funext z
    by_cases hD : (total z.2.1).1 ≤ D
    · have h : f (z.1, c.hbar⁻¹ • z.2.1) = u (z.1, c.hbar⁻¹ • z.2.1) :=
        indicator_of_mem ((hs z).mpr hD) (⇑u)
      rw [h]
      simp only [lowerClock_slotTerm, lowerClock_cutKernel, hD, ite_true,
        lowerClock_slotLeft, lowerClock_slotRight]
    · have h : f (z.1, c.hbar⁻¹ • z.2.1) = 0 :=
        indicator_of_notMem (fun h => hD ((hs z).mp h)) (⇑u)
      rw [h]
      simp only [lowerClock_slotTerm, lowerClock_cutKernel, hD, ite_false, mul_zero, zero_mul]
  rw [he] at hi
  simp_rw [congrFun he] at hb
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod] at hb
  refine ⟨hi, hb.trans ?_⟩
  have h₁ : ∫ z, ‖f z‖ ^ 2 ∂lowerClock_cartesianMeasure 0 n ≤
      ∫ z, ‖u z‖ ^ 2 ∂lowerClock_cartesianMeasure 0 n := by
    apply integral_mono (hf.integrable_norm_pow (by decide)) ((Lp.memLp u).integrable_norm_pow (by decide))
    intro z
    by_cases h : z ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, h]
  have h₂ : Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂lowerClock_cartesianMeasure 0 n) ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt h₁).trans_eq (lowerClock_slot_sqrt_sq u)
  change R * Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂lowerClock_cartesianMeasure 0 n) *
    Real.sqrt (∫ z, ‖v z‖ ^ 2 ∂lowerClock_cartesianMeasure 1 n) ≤ _
  rw [lowerClock_slot_sqrt_sq v]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hR) (norm_nonneg _)

private theorem lowerClock_cutSlot_swapped (p : Packets x) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (D : ℝ) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotAbsoluteBound p (lowerClock_cutKernel D K) n i j C) :
    LowerClockSlotAbsoluteBound p (m := l) (l := m)
      (lowerClock_cutKernel D (fun q p j i => conj (K p q i j))) n j i C := by
  intro v u
  let F := lowerClock_slotTerm c (lowerClock_cutKernel D K) i j u v
  let G := lowerClock_slotTerm c (m := l) (l := m) (lowerClock_cutKernel D
    (fun q p j i => conj (K p q i j))) j i v u
  let e : (Shell n × (Shell (2+m) × Shell (2+l))) ≃ᵐ
      (Shell n × (Shell (2+l) × Shell (2+m))) :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  let := conservation_sigmaFinite (p.coarea (2+l) (2+m) (by omega) (by omega))
  have hpres : MeasurePreserving e (lowerClock_slotMeasure p m l n) (lowerClock_slotMeasure p l m n) :=
    (MeasurePreserving.id (volume : Measure (Shell n))).prod
      (conservation_swap_preserving (p.coarea (2+l) (2+m) (by omega) (by omega)) hμ)
  have hc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure (2+m) (2+l))).ae hμ.1
  have he : G ∘ e =ᵐ[lowerClock_slotMeasure p m l n] fun z => conj (F z) := by
    filter_upwards [hc] with z hz
    change G (z.1, z.2.swap) = conj (F z)
    simp only [G, F, lowerClock_slotTerm, lowerClock_cutKernel, Prod.fst_swap, Prod.snd_swap, lowerClock_slotLeft, lowerClock_slotRight, ← hz.2.2]
    split_ifs <;> simp only [map_mul, Complex.conj_conj, mul_zero, zero_mul, map_zero]
    ac_rfl
  have hF := hC u v
  have hcF : Integrable (fun z => conj (F z)) (lowerClock_slotMeasure p m l n) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF.1
  refine ⟨(hpres.integrable_comp_emb e.measurableEmbedding).mp (hcF.congr he.symm), ?_⟩
  change (∫ z, ‖G z‖ ∂lowerClock_slotMeasure p l m n) ≤ _
  rw [← hpres.integral_comp e.measurableEmbedding]
  change (∫ z, ‖(G ∘ e) z‖ ∂lowerClock_slotMeasure p m l n) ≤ _
  rw [integral_congr_ae (he.mono fun z hz => (congrArg norm hz).trans (Complex.norm_conj (F z)))]
  exact hF.2.trans_eq (mul_right_comm C _ _)

private theorem lowerClock_zeroSlot_bound (p : Packets x) (m l n : ℕ) (D : ℝ)
    (i : Spins (2+m)) (j : Spins (2+l)) :
    LowerClockSlotAbsoluteBound p (lowerClock_cutKernel D (0 : KernelRS (2+m) (2+l))) n i j 0 := by
  intro u v
  have e : lowerClock_slotTerm c (lowerClock_cutKernel D 0) i j u v = 0 := by
    funext z
    simp [lowerClock_slotTerm, lowerClock_cutKernel]
  rw [e]
  simp

end QG.Scalar.Scattering
