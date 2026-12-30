import QG.Canonical.EnergyAgreement
import QG.Canonical.EnergyForm
import QG.Canonical.RecoverMetric
import QG.Geometry.Hamiltonian.StationaryReduction
import QG.Geometry.Constraints.GaugePlanes

/-! Comparison of the canonical energy with the weighted Einstein chart at zero source. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open QG.Canonical

set_option synthInstance.maxSize 1024

def weightedLift (c : Constants) (z : Label) : Aux :=
  Energy.aux ((einsteinChart c).solve z) (QG.Geometry.multipliers c z)

theorem weightedLift_origin (c : Constants) : weightedLift c 0 = 0 := by
  obtain ⟨hu, hY⟩ := (einsteinChart c).origin
  obtain ⟨hn, hV⟩ := multipliers_origin c
  simp only [weightedLift, Energy.aux, hu, hY, hn, hV]
  rfl

private theorem potentialEnd_read (u : Unknown 5) : PotentialEnd (readPotential u) :=
  ⟨end_sob u.1, fun i => end_sob (u.2 i)⟩

private theorem det_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) (hs : h.IsSymm) :
    (assemble h N V).det = -(N ^ 2) * h.det := by
  let A := assemble h N V
  let c : Index → ℝ := Fin.cases 1 (-V)
  let row : Index → ℝ := ∑ k : Index, c k • A k
  have hrow : row = Fin.cases (-(N ^ 2)) 0 := by
    funext j
    rw [show row j = _ from Finset.sum_apply j _ _, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [A, c, assemble, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, Finset.sum_neg_distrib]
      simp only [mul_comm (V _) (∑ _, _), add_assoc, add_neg_cancel, add_zero]
    · simp only [A, c, assemble, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
      apply sub_eq_zero.mpr
      apply Finset.sum_congr rfl
      intro k _
      rw [hs.apply k i, mul_comm]
  have hdet : (A.updateRow 0 row).det = A.det := by
    simpa only [c, row, Fin.cases_zero, one_smul] using Matrix.det_updateRow_sum A 0 c
  rw [← hdet, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hrow, Matrix.updateRow_self, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  congr 1

theorem zeroSource_margins {c : Constants} {y : Amp} {a : Aux} {x : Space3}
    (hh : (spatialMetric c y a x).PosDef) (hn : 0 < 1 + a.2.1 x) :
    (spatialBlock (liftMetric c y a x + (0 : Space3 → Tensor) x)).PosDef ∧
      (liftMetric c y a x + (0 : Space3 → Tensor) x).det < 0 := by
  simp only [Pi.zero_apply, add_zero, liftMetric, Energy.spatialBlock_assemble]
  refine ⟨hh, ?_⟩
  rw [det_assemble _ _ _ (Matrix.isHermitian_iff_isSymm.mp hh.1)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hn 2)) hh.det_pos

theorem weightedLift_agreement (c : Constants) :
    ∃ r > 0, r ≤ (einsteinChart c).radius ∧ ∀ z, smallData r z →
      Energy.finite c (energyData c z) 0 (weightedLift c z) ∧
      Energy.action c (energyData c z) 0 (weightedLift c z) = (einsteinChart c).energy z ∧
      Constraints c z (Energy.potentials (weightedLift c z)) ∧
      PreservesGauge c (fields z) (Energy.potentials (weightedLift c z))
        (Energy.multipliers (weightedLift c z)) ∧
      ∀ x, (spatialMetric c (energyData c z) (weightedLift c z) x).PosDef ∧
        0 < 1 + (Energy.multipliers (weightedLift c z)).u x ∧
        (spatialBlock (liftMetric c (energyData c z) (weightedLift c z) x)).PosDef ∧
        (liftMetric c (energyData c z) (weightedLift c z) x).det < 0 := by
  obtain ⟨ra, hra, ha⟩ := Energy.agreement_near c
  obtain ⟨rg, hrg, hrgC, hg⟩ := multipliers_radius (einsteinChart c)
  refine ⟨min ra rg, lt_min hra hrg, (min_le_right ra rg).trans hrgC, fun z hz => ?_⟩
  have hzg := smallData_mono (min_le_right ra rg) hz
  have hzc := smallData_mono hrgC hzg
  obtain ⟨hf, he⟩ := ha z (smallData_mono (min_le_left ra rg) hz) _
    (potentialEnd_read ((einsteinGauge c 5).correction (includeLabel 5 z)))
  have hc := ((einsteinChart c).branch z hzc).2.2.1
  obtain ⟨hN, hW⟩ := hg z hzg
  refine ⟨hf, he, hc, (hW _).mpr rfl, fun x => ?_⟩
  have hh : (spatialMetric c (energyData c z) (weightedLift c z) x).PosDef := by
    rw [← Energy.metric_data, Energy.data_energyData]
    exact metric_pos hc x
  exact ⟨hh, hN x, by simpa only [Pi.zero_apply, add_zero] using zeroSource_margins hh (hN x)⟩

section Planes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equality on a neighborhood of the origin of any finite plane. -/
theorem weightedLift_action_plane (c : Constants) (L : E →ₗ[ℝ] Label) :
    (fun y => Energy.action c (energyData c (L y)) 0 (weightedLift c (L y))) =ᶠ[𝓝 0]
      (fun y => (einsteinChart c).energy (L y)) := by
  obtain ⟨r, hr, _, h⟩ := weightedLift_agreement c
  exact (smallData_plane L hr).mono fun y hy => (h (L y) hy).2.1

theorem weightedLift_energy_jets (c : Constants) (L : E →ₗ[ℝ] Label) :
    let f := fun y => Energy.action c (energyData c (L y)) 0 (weightedLift c (L y))
    AnalyticAt ℝ f 0 ∧ ∀ n, iteratedFDeriv ℝ n f 0 =
      iteratedFDeriv ℝ n (fun y => (einsteinChart c).energy (L y)) 0 := by
  have h := weightedLift_action_plane c L
  exact ⟨((plane_bounds (einsteinChart c) L).energy).congr h.symm, fun n =>
    (h.iteratedFDeriv ℝ n).eq_of_nhds⟩

/-- Both sets of corrections are analytic with vanishing constant and linear terms.
The neighborhood of agreement can depend on the plane and Sobolev order. -/
theorem weightedLift_aux_plane (c : Constants) (L : E →ₗ[ℝ] Label) (s : ℕ) (hs : 5 ≤ s) :
    ∃ A : E → Unknown s × Unknown s, A 0 = 0 ∧ AnalyticAt ℝ A 0 ∧
      HasFDerivAt A (0 : E →L[ℝ] Unknown s × Unknown s) 0 ∧
      ∀ᶠ y in 𝓝 0,
        Energy.aux (readPotential (A y).1) (readPotential (A y).2) = weightedLift c (L y) := by
  obtain ⟨P, hP₀, hP, hDP, heP⟩ := analytic_potentials (einsteinChart c) L s hs
  obtain ⟨M, hM₀, hM, hDM, heM⟩ := analytic_multipliers (einsteinChart c) L s hs
  refine ⟨fun y => (P y, M y), Prod.ext hP₀ hM₀, hP.prod hM, ?_, ?_⟩
  · have hzero : (0 : E →L[ℝ] Unknown s).prod (0 : E →L[ℝ] Unknown s) = 0 := by
      ext y <;> simp
    simpa only [hzero] using hDP.prodMk hDM
  · filter_upwards [heP, heM] with y hp hm
    simp only [weightedLift, hp, hm.1]

end Planes

private def readAux {s : ℕ} (u : Unknown s × Unknown s) : Aux :=
  Energy.aux (readPotential u.1) (readPotential u.2)

private theorem readAux_affine (a v : Unknown 5 × Unknown 5) (t : ℝ) :
    readAux (a + t • v) = readAux a + t • readAux v := by
  simp only [readAux, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    readPotential_affine, Energy.aux]
  rfl

private theorem liftVariation {v : Aux} (hv : QG.ScalarModel.variation v) :
    ∃ u : Unknown 5 × Unknown 5, readAux u = v := by
  have hp : CompactPotential (Energy.potentials v) :=
    ⟨hv _ (by simp [auxFields, Energy.potentials]), fun i => by
      apply hv
      simp only [Energy.potentials, auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)⟩
  have hm : CompactPotential (Energy.multipliers v) :=
    ⟨hv _ (by simp [auxFields, Energy.multipliers]), fun i => by
      apply hv
      simp only [Energy.multipliers, auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inr ⟨i, rfl⟩⟩
  obtain ⟨p, hp⟩ := hp.lift 5
  obtain ⟨m, hm⟩ := hm.lift 5
  exact ⟨(p,m), by simp only [readAux, hp, hm]; rfl⟩

private theorem falls_memLp {d p : ℕ} {f : Function3} (hf : Falls d f)
    (hp : p ≠ 0) (hd : 12 < d*p) : MemLp f p volume := by
  obtain ⟨F, hF⟩ := hf.rep
  have hc : Continuous f := by
    rw [funext hF]
    exact (weightBCF d).continuous.mul F.continuous
  have hpow (n : ℕ) : Falls (d*n) (fun x => f x ^ n) := by
    induction n with
    | zero => simpa only [Nat.mul_zero, pow_zero] using Falls.const 1
    | succ n ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hf
  refine (integrable_norm_rpow_iff hc.aestronglyMeasurable (by exact_mod_cast hp) (by simp)).mp ?_
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow] using ((hpow p).integrable hd).norm

private theorem auxiliary_comparison (c : Constants) :
    ∀ᶠ b : FreeData 5 × (Unknown 5 × Unknown 5) in 𝓝 0, ∀ z,
      includeLabel 5 z = b.1 →
      Energy.finite c (energyData c z) 0 (readAux b.2) ∧
      Energy.action c (energyData c z) 0 (readAux b.2) = auxiliaryAction c b.1 b.2 := by
  let Z : FreeData 5 × (Unknown 5 × Unknown 5) → FreeData 5 := Prod.fst
  let P : FreeData 5 × (Unknown 5 × Unknown 5) → Unknown 5 := fun b => b.2.1
  let M : FreeData 5 × (Unknown 5 × Unknown 5) → Unknown 5 := fun b => b.2.2
  let H := fieldBounds_of_analytic (Z := Z) (P := P) rfl rfl analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd)
  let G := fieldBounds_of_analytic (Z := Z) (P := M) rfl rfl analyticAt_fst
    (analyticAt_snd.comp analyticAt_snd)
  let h := H.metric c
  have hL : Decay 0 (fun b x => 1 + (readPotential (M b)).u x) :=
    (Decay.const 1).add (G.u.decay.weaken (by decide))
  have hN := hL.positive (by intro x; simp [M, readPotential])
  have hb := ((H.kinetic c).improved.sub
    (Decay.mul (d := 14) (e := 0) (connBulk_decay h) (Decay.const c.gamma⁻¹))).integral
      (by decide)
  filter_upwards [h.end_estimates, h.inverse_germ.end_estimates, h.volume_end,
    hb.1, H.metric_small c, state_regular H c, hN] with b hh hi hv hb hm hr hn z hz
  have hd : Energy.data (energyData c z) = readData b.1 := by rw [← hz, readData_include, Energy.data_energyData]
  have hat : readData b.1 = fields z := by rw [← hz, readData_include]
  have hs := symmetric_tt c (hat ▸ fields_tt z) (readPotential (P b))
  have hr := hr hs.1 hs.2
  have hp := potentialEnd_read (P b)
  have hmult := potentialEnd_read (M b)
  have hz0 : Energy.source c (energyData c z) 0 (readAux b.2) = 0 :=
    funext fun x => Energy.source_off _ _ _ _ _ rfl
  have hf : Energy.finite c (energyData c z) 0 (readAux b.2) := by
    rw [hat] at hh hi hv hb
    have hb' : Integrable (bulkEnergy c z (readPotential (P b))) := by
      let p := readPotential (P b)
      change Integrable (fun x => (fields z).kinetic c p x -
        connBulk (densInv ((fields z).metric c p) x) (gamma3 ((fields z).metric c p) x) / c.gamma)
      simpa only [div_eq_mul_inv] using hb
    simp only [Energy.finite, Energy.data_energyData, hz0]
    exact ⟨hb', Energy.lapse_integrable hh hi hv hb' hmult.scalar,
      fun i => Energy.shift_integrable hp hh (hmult.vector i) i, integrable_zero _ _ _⟩
  have hreg : Energy.RegularPoint c (energyData c z) (readAux b.2) := by
    have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    constructor
    · rw [hd]
      exact hr.metric.smooth
    · intro x
      rw [hd]
      change ((readData (Z b)).metric c (readPotential (P b)) x).PosDef
      simpa only [sub_add_cancel] using ((hm x (hs.1 x)).1.add hI)
    · rw [hd]
      exact hr.momentum
    · rw [hd]
      exact hs.2
    · exact hp.scalar.smooth
    · exact hmult.scalar.smooth.of_le (by norm_num)
    · exact hn
    · exact fun i => (hmult.vector i).smooth.of_le (by norm_num)
  refine ⟨hf, ?_⟩
  rw [Energy.action_eq_first hreg hf, hz0, hd]
  simp only [Pi.zero_apply, add_zero]
  rfl

private theorem readAux_solved (c : Constants) (z : Label) :
    readAux (solvedAuxiliary c (includeLabel 5 z)) = weightedLift c z := by
  rw [weightedLift, (einstein_bounds c).solution]
  rfl

private theorem weightedLift_regular {c : Constants} {z : Label}
    (hchart : smallData (einsteinChart c).radius z) (D : ReductionBall c)
    (hD : ‖includeLabel 5 z‖ < D.radius) :
    ∀ f ∈ auxFields (weightedLift c z),
      ((∀ n : ℕ, ContDiff ℝ n f) ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
        ∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume := by
  let a := solvedAuxiliary c (includeLabel 5 z)
  have hp := potentialEnd_read a.1
  have hm := potentialEnd_read a.2
  obtain ⟨hsu, hsY, _, _, _⟩ := ((einsteinChart c).branch z hchart).1
  obtain ⟨hsn, hsV, _, _⟩ := D.multipliers_smooth hD
  rw [(einstein_bounds c).solution] at hsu hsY
  have hfield {f : Function3} (he : EndField f) (hs : ∀ n : ℕ, ContDiff ℝ n f) :
      ((∀ n : ℕ, ContDiff ℝ n f) ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
        ∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume :=
    ⟨⟨hs, he.field.limit (by decide), fun i => falls_memLp (he.gradient i) (p := 2)
      (by decide) (by decide)⟩, falls_memLp he.field (p := 6) (by decide) (by decide)⟩
  rw [← readAux_solved]
  intro f hf
  simp only [auxFields, readAux, Energy.aux, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_ofFn] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hfield hp.scalar hsu
  · exact hfield hm.scalar hsn
  · exact hfield (hp.vector i) (hsY i)
  · exact hfield (hm.vector i) (hsV i)

private theorem solved_auxiliary_comparison (c : Constants) :
    ∃ r > 0, ∀ z, smallData r z →
      ∀ᶠ a in 𝓝 (solvedAuxiliary c (includeLabel 5 z)),
        Energy.finite c (energyData c z) 0 (readAux a) ∧
        Energy.action c (energyData c z) 0 (readAux a) =
          auxiliaryAction c (includeLabel 5 z) a := by
  let S := einsteinGerm c 5
  let G := einsteinGauge c 5
  let f := fun Z : FreeData 5 => (Z, solvedAuxiliary c Z)
  have h₀ : f 0 = 0 := by
    change ((0 : FreeData 5), (S.solve 0, G.correction 0)) = 0
    rw [S.origin, G.correction_zero]
    rfl
  have hc : ContinuousAt f 0 := continuousAt_id.prodMk
    (S.analytic.continuousAt.prodMk G.correction_analytic.continuousAt)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hc.tendsto.eventually (by rw [h₀]; exact (auxiliary_comparison c).eventually_nhds))
  refine ⟨r, hr, fun z hz => ?_⟩
  have hgraph := h (y := includeLabel 5 z) (by rw [dist_zero_right]; exact smallData_include hz)
  have ht : Tendsto (fun a => (includeLabel 5 z,a))
      (𝓝 (solvedAuxiliary c (includeLabel 5 z))) (𝓝 (f (includeLabel 5 z))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually hgraph).mono fun a ha => ha z rfl

/-- The weighted lift is stationary for the canonical first-order integral at zero source. -/
theorem weightedLift_stationary (c : Constants) :
    ∃ r > 0, r ≤ (einsteinChart c).radius ∧ ∀ z, smallData r z →
      Energy.Stationary c (energyData c z) 0 (weightedLift c z) := by
  obtain ⟨rc, hrc, hrcC, hc⟩ := weightedLift_agreement c
  obtain ⟨ra, hra, ha⟩ := solved_auxiliary_comparison c
  obtain ⟨D, H⟩ := stationary_reduction c
  refine ⟨min rc (min ra D.radius), lt_min hrc (lt_min hra D.positive.1),
    (min_le_left _ _).trans hrcC, fun z hz => ?_⟩
  have hzc := smallData_mono (min_le_left _ _) hz
  have hza := smallData_mono ((min_le_right _ _).trans (min_le_left _ _)) hz
  have hD : ‖includeLabel 5 z‖ < D.radius :=
    (smallData_include hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let a := solvedAuxiliary c (includeLabel 5 z)
  let f := auxiliaryAction c (includeLabel 5 z)
  have hread : readAux a = weightedLift c z := readAux_solved c z
  have han : AnalyticAt ℝ f a := (H.solved (y := ttLabel z) hD).1
  have hder : HasFDerivAt f 0 a := (H.solved (y := ttLabel z) hD).2.1
  have hr := weightedLift_regular (smallData_mono hrcC hzc) D.toReductionBall hD
  obtain ⟨hfinite, _, _, _, hmarg⟩ := hc z hzc
  refine ⟨fun u hu => (hr u hu).1, fun u hu => (hr u hu).2, ?_, hfinite, ?_, ?_⟩
  · simpa only [Energy.multipliers, Pi.zero_apply, add_zero] using hmarg
  · intro v hv
    obtain ⟨V, hV⟩ := liftVariation hv
    have ht := pair_derivative a V
    have ht₀ : a + (0 : ℝ) • V = a := by simp
    have hcont := ht.continuousAt.tendsto
    rw [ht₀] at hcont
    have h := hder.comp_hasDerivAt_of_eq 0 ht ht₀.symm
    simp only [zero_apply] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hcont.eventually (ha z hza)] with t ht
    simpa only [readAux_affine, hV, hread, f, Function.comp_apply] using ht.2
  · intro v w hv hw
    obtain ⟨V, hV⟩ := liftVariation hv
    obtain ⟨W, hW⟩ := liftVariation hw
    let b := fun t : ℝ × ℝ => a + t.1 • V + t.2 • W
    have hb : AnalyticAt ℝ b 0 :=
      (analyticAt_const.fun_add (analyticAt_fst.fun_smul analyticAt_const)).fun_add
        (analyticAt_snd.fun_smul analyticAt_const)
    have hb₀ : b 0 = a := by simp [b]
    have ht : Tendsto b (𝓝 0) (𝓝 a) := by simpa only [hb₀] using hb.continuousAt.tendsto
    have he := ht.eventually (ha z hza)
    refine ⟨?_, (han.comp_of_eq hb hb₀).contDiffAt.congr_of_eventuallyEq ?_⟩
    · filter_upwards [he] with t ht
      simpa only [b, readAux_affine, hV, hW, hread] using ht.1
    · filter_upwards [he] with t ht
      simpa only [b, readAux_affine, hV, hW, hread, Function.comp_apply, f] using ht.2


private theorem auxField_evaluation (s : ℕ) (i : Fin 8) (x : Space3) :
    ∃ D : (Unknown s × Unknown s) →L[ℝ] ℝ,
      ∀ a, D a = ((auxFields (readAux a))[i.val]?.getD 0) x := by
  let P : (Unknown s × Unknown s) →L[ℝ] Unknown s := ContinuousLinearMap.fst ℝ _ _
  let M : (Unknown s × Unknown s) →L[ℝ] Unknown s := ContinuousLinearMap.snd ℝ _ _
  let U : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L ContinuousLinearMap.fst ℝ _ _
  let Y (j : Axis) : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L
    (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.snd ℝ _ _)
  fin_cases i
  · exact ⟨U ∘L P, fun _ => rfl⟩
  · exact ⟨U ∘L M, fun _ => rfl⟩
  · exact ⟨Y 0 ∘L P, fun _ => rfl⟩
  · exact ⟨Y 1 ∘L P, fun _ => rfl⟩
  · exact ⟨Y 2 ∘L P, fun _ => rfl⟩
  · exact ⟨Y 0 ∘L M, fun _ => rfl⟩
  · exact ⟨Y 1 ∘L M, fun _ => rfl⟩
  · exact ⟨Y 2 ∘L M, fun _ => rfl⟩

/-- Every mixed jet of each correction field is the pointwise evaluation of the
weighted Fréchet jet, on any finite label plane and at any admissible Sobolev order. -/
theorem weightedLift_aux_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : Constants) (L : E →ₗ[ℝ] Label) (s : ℕ) (hs : 5 ≤ s) :
    ∃ A : E → Unknown s × Unknown s, A 0 = 0 ∧ AnalyticAt ℝ A 0 ∧
      HasFDerivAt A (0 : E →L[ℝ] Unknown s × Unknown s) 0 ∧
      ∀ (i : Fin 8) (x : Space3), ∃ D : (Unknown s × Unknown s) →L[ℝ] ℝ,
        (∀ a, D a = ((auxFields (Energy.aux (readPotential a.1) (readPotential a.2)))[i.val]?.getD 0) x) ∧
        let f := fun y => ((auxFields (weightedLift c (L y)))[i.val]?.getD 0) x
        AnalyticAt ℝ f 0 ∧ HasFDerivAt f (0 : E →L[ℝ] ℝ) 0 ∧
        ∀ (n : ℕ) (v : Fin n → E), iteratedFDeriv ℝ n f 0 v = D (iteratedFDeriv ℝ n A 0 v) := by
  obtain ⟨A, h₀, hA, hder, hread⟩ := weightedLift_aux_plane c L s hs
  refine ⟨A, h₀, hA, hder, fun i x => ?_⟩
  obtain ⟨D, hD⟩ := auxField_evaluation s i x
  let f := fun y => ((auxFields (weightedLift c (L y)))[i.val]?.getD 0) x
  have he : D ∘ A =ᶠ[𝓝 0] f := by
    filter_upwards [hread] with y hy
    exact (hD (A y)).trans (congrArg (fun a => ((auxFields a)[i.val]?.getD 0) x) hy)
  have hDF : HasFDerivAt (D ∘ A) (0 : E →L[ℝ] ℝ) 0 := by
    simpa only [ContinuousLinearMap.comp_zero] using D.hasFDerivAt.comp 0 hder
  refine ⟨D, hD, ((D.analyticAt _).comp hA).congr he, hDF.congr_of_eventuallyEq he.symm, ?_⟩
  intro n v
  rw [← (he.iteratedFDeriv ℝ n).eq_of_nhds,
    D.iteratedFDeriv_comp_left hA.contDiffAt le_rfl]
  rfl

/-- A single label radius gives the canonical stationary point and the value
comparison on all finite planes, before any choice of Taylor order. -/
theorem weightedLift_stationary_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : Constants) (L : E →ₗ[ℝ] Label) :
    ∀ᶠ y in 𝓝 0,
      Energy.Stationary c (energyData c (L y)) 0 (weightedLift c (L y)) ∧
      Energy.action c (energyData c (L y)) 0 (weightedLift c (L y)) =
        (einsteinChart c).energy (L y) := by
  obtain ⟨r, hr, _, h⟩ := weightedLift_stationary c
  filter_upwards [smallData_plane L hr, weightedLift_action_plane c L] with y hy he
  exact ⟨h (L y) hy, he⟩

end QG.Scalar.Geometry
