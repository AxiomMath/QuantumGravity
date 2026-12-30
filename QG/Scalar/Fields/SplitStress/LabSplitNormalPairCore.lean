import QG.Scalar.Fields.SplitStress.LabSplitNormal
import QG.Scalar.Fields.SplitStress.LabSplitPureRemoval
import QG.Boson.Removal.Pair.Lift

/-! Operator norm convergence of lifted quadratic normal kernels. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private J_meas J_pos secondEnergy regularized raw_inverse_ae kernel_measurable cost_pos
  from QG.Boson.Removal.GraphBounds
open private Sectors.inverse_waves from QG.Boson.Scale
open private inverse_energy_le_joint_weights inverse_energy_le_removal_weights
  from QG.Scalar.Fields.SplitStress.LabSplitNormal
open private spinLift spinSet from QG.Boson.Removal.Pair.Lift
open private pure_norm_sq_eq_integral from QG.Scalar.Fields.SplitStress.LabSplitPure

set_option autoImplicit false

variable {H : Hilbert} {d e : ℕ}

private abbrev PairKernel := MomentumPair → ℂ

/-- Stage and limit operators with their exact normal forms on the inverse energy graph. -/
def LabSplitPairNormalConvergence (S : Sectors H) (E : Spectrum H) (hde : d + e = 2)
    (a b : Component) (Ln : ℕ → MomentumPair → ℂ) (L : MomentumPair → ℂ) (B : ℝ) : Prop :=
  ∃ (Tn : ℕ → Op H) (T : Op H), Tendsto Tn atTop (𝓝 T) ∧
    (∀ n, ‖Tn n‖ ≤ B) ∧ ‖T‖ ≤ B ∧
    (∀ n v w, ⟪v,Tn n w⟫_ℂ = normal S (pairLift hde a b (Ln n)) v (graphInverse E 1 w)) ∧
    (∀ v w, ⟪v,T w⟫_ℂ = normal S (pairLift hde a b L) v (graphInverse E 1 w))

private theorem pairLift_sub (hde : d + e = 2) (a b : Component) (L F : PairKernel) :
    pairLift hde a b (L - F) = pairLift hde a b L - pairLift hde a b F := by
  funext p
  by_cases hp : pairJoin hde p ∈ spinSet a b <;>
    simp [pairLift, spinLift, hp, Pi.sub_apply]

private theorem weightedPlane_sub (L F : PairKernel) :
    weightedPlane (L - F) = weightedPlane L - weightedPlane F := by
  funext p
  simp only [weightedPlane, Pi.sub_apply]
  ring

private theorem costly_zero_pairLift (hde : d + e = 2) (a b : Component) (L : PairKernel) :
    costly 0 (pairLift hde a b L) = pairLift hde a b (weightedPlane L) := by
  rw [costly_pairLift]
  congr 1
  funext p
  simp [costPlane, weightedPlane]

private theorem plane_norm (L : PairKernel) (hL : MemLp L 2 volume) :
    Real.sqrt (∫ p, ‖L p‖ ^ 2) = ‖hL.toLp L‖ := by
  have hEq : (∫ p, ‖L p‖ ^ 2) = ‖hL.toLp L‖ ^ 2 := by
    rw [pure_norm_sq_eq_integral]
    exact integral_congr_ae (hL.coeFn_toLp.mono fun _ hp => congrArg (fun z => ‖z‖ ^ 2) hp.symm)
  rw [hEq, Real.sqrt_sq (norm_nonneg _)]

private def NormalSummable (S : Sectors H) (G : Op H) (K : Modes d × Modes e → ℂ) : Prop :=
  ∀ v w : H.E,
    (∀ n, Integrable (entry K (S.wave (d+n) v) (S.wave (e+n) (G w)))
      (((dm d).prod (dm e)).prod (dm n))) ∧
    Summable (fun n => ∫ p, entry K (S.wave (d+n) v) (S.wave (e+n) (G w)) p
      ∂((dm d).prod (dm e)).prod (dm n))

private theorem normalSummable_of_majorant (S : Sectors H) (hde : d + e = 2)
    {ω : Space3 → ℝ} {G : ℕ → Op H} (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω) (hw : InverseWaves S ω G)
    {K D : Modes d × Modes e → ℂ} (hK : AEStronglyMeasurable K ((dm d).prod (dm e)))
    (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hBound : ∀ n, ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      ‖K p.1‖ * (1 / secondEnergy ω p) ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    NormalSummable S (G 1) K := by
  have hM (n : ℕ) : AEStronglyMeasurable (regularized ω K n) (((dm d).prod (dm e)).prod (dm n)) := by
    have hE : Measurable (fun p : (Modes d × Modes e) × Modes n => secondEnergy ω p) :=
      ((J_meas hm (e+n)).comp (join_preserving e n).measurable).comp
        (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    exact hK.comp_fst.mul (measurable_const.div hE).complex_ofReal.aestronglyMeasurable
  have hDom (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖regularized ω K n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    filter_upwards [hBound n] with p hp
    have hp₀ : 0 ≤ 1 / secondEnergy ω p := div_nonneg zero_le_one (J_pos hω (join p.1.2 p.2)).le
    simpa only [regularized, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp₀] using hp
  intro v w
  have hs := form_integrable_summable (M := regularized ω K) S (by omega) (by omega) hω hm hD hM hDom v w
  have hAe (n : ℕ) : ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      regularized ω K n p * conj (raw (S.wave (d+n) v) p.1.1 p.2) * raw (S.wave (e+n) w) p.1.2 p.2 =
      entry K (S.wave (d+n) v) (S.wave (e+n) (G 1 w)) p := by
    filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 1 e n w)] with p hp
    simp only [entry, regularized, hp, pow_one, one_div, Complex.ofReal_inv, secondEnergy]
    ring
  refine ⟨fun n => (hs.1 n).congr (hAe n), hs.2.of_norm.congr ?_⟩
  intro n
  exact integral_congr_ae (hAe n)

private theorem normalSummable_joint (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e = 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e))) :
    NormalSummable S (graphInverse (S.jointEnergy h 1) 1) K := by
  let E := S.jointEnergy h 1
  let ω := leg h 1
  have hw : InverseWaves S ω (graphInverse E) := by
    apply Sectors.inverse_waves S (S.joint_nonnegative hh (by norm_num)) hh (by norm_num)
    intro m v w hg
    exact ((shellEnergy h 1).spectral_graph S (powerMeas m) v w).mp hg
  have hω (k : Space3) : 1 ≤ ω k := by
    dsimp [ω, leg]
    exact le_add_of_nonneg_left (mul_nonneg hh.le (norm_nonneg _))
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  apply normalSummable_of_majorant S hde (fun k => zero_le_one.trans (hω k)) hm hw
    hK.aestronglyMeasurable hK
  intro n
  exact ae_of_all _ fun p => (mul_le_mul_of_nonneg_left
    (inverse_energy_le_joint_weights hω hde p.1.1 p.1.2 p.2) (norm_nonneg _)).trans_eq (by ring)

private theorem normalSummable_energy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e = 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp (costly 0 K) 2 ((dm d).prod (dm e))) :
    NormalSummable S (graphInverse (S.fock h).energy 1) K := by
  let E := (S.fock h).energy
  let ω := leg h 0
  let C := 1 / (min 1 (Real.sqrt h)) ^ 2
  let D (p : Modes d × Modes e) := (C : ℂ) * costly 0 K p
  have hC : 0 ≤ C := by unfold C; positivity
  have hw : InverseWaves S ω (graphInverse E) := by
    apply Sectors.inverse_waves S (S.energyScale hh).nonnegative hh le_rfl
    intro m v w hg
    simpa only [leg, add_zero, freeTotal_time] using
      (S.energy_graph (hbar := h) (f := fun x => (((1+x)^(m:ℝ) : ℝ) : ℂ)) (by fun_prop) v w).mp hg
  have hω (k : Space3) : 0 ≤ ω k := by dsimp [ω, leg]; positivity
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  apply normalSummable_of_majorant (D := D) S hde hω hm hw (kernel_measurable hK) (hK.const_mul (C : ℂ))
  intro n
  have ha := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := dm d) (ν := dm n)).ae (ae_nonzero_momenta d))
  have hb := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := dm e) (ν := dm n)).ae (ae_nonzero_momenta e))
  filter_upwards [ha, hb] with p hp hq
  refine (mul_le_mul_of_nonneg_left
    (inverse_energy_le_removal_weights hh hde p.1.1 p.1.2 p.2 hp hq) (norm_nonneg _)).trans_eq ?_
  simp only [D, costly, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, Real.norm_of_nonneg (cost_pos 0 _).le]
  dsimp only [C, ω]
  ring

private theorem normal_sub (S : Sectors H) {G : Op H} {K L : Modes d × Modes e → ℂ}
    (hK : NormalSummable S G K) (hL : NormalSummable S G L) (v w : H.E) :
    normal S (K - L) v (G w) = normal S K v (G w) - normal S L v (G w) := by
  obtain ⟨hiK, hsK⟩ := hK v w
  obtain ⟨hiL, hsL⟩ := hL v w
  unfold normal
  rw [← hsK.tsum_sub hsL]
  apply tsum_congr
  intro n
  rw [← integral_sub (hiK n) (hiL n)]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by simp only [entry, Pi.sub_apply]; ring

private theorem pairNormal_tendsto (S : Sectors H) (E : Spectrum H) (hde : d + e = 2)
    (a b : Component) (Z : PairKernel → PairKernel) (hZ : ∀ L F, Z (L - F) = Z L - Z F)
    {C B : ℝ} (hC : 0 ≤ C)
    (hLift : ∀ L, MemLp (Z L) 2 volume → ∃ T : Op H,
      ‖T‖ ≤ C * Real.sqrt (∫ p, ‖Z L p‖ ^ 2) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S (pairLift hde a b L) v (graphInverse E 1 w))
    (hs : ∀ L, MemLp (Z L) 2 volume →
      NormalSummable S (graphInverse E 1) (pairLift hde a b L))
    {Ln : ℕ → PairKernel} {L : PairKernel} (hn : ∀ n, MemLp (Z (Ln n)) 2 volume)
    (hf : MemLp (Z L) 2 volume)
    (ht : Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)))
    (hBn : ∀ n, ‖(hn n).toLp _‖ ≤ B) (hBf : ‖hf.toLp _‖ ≤ B) :
    LabSplitPairNormalConvergence S E hde a b Ln L (C * B) := by
  choose Tn hTn hEntry using fun n => hLift (Ln n) (hn n)
  obtain ⟨T, hT, hEntryf⟩ := hLift L hf
  have hErr (n : ℕ) : ‖Tn n - T‖ ≤ C * ‖(hn n).toLp _ - hf.toLp _‖ := by
    have hDiff : MemLp (Z (Ln n - L)) 2 volume := by rw [hZ]; exact (hn n).sub hf
    obtain ⟨D, hD, hEntryD⟩ := hLift _ hDiff
    have hOp : Tn n - T = D := by
      ext w
      apply ext_inner_left ℂ
      intro v
      rw [sub_apply, inner_sub_right, hEntry, hEntryf, hEntryD, pairLift_sub,
        normal_sub S (hs (Ln n) (hn n)) (hs L hf)]
    have hRepr : hDiff.toLp _ = (hn n).toLp _ - hf.toLp _ := by
      apply Lp.ext
      filter_upwards [hDiff.coeFn_toLp, (hn n).coeFn_toLp, hf.coeFn_toLp,
        Lp.coeFn_sub ((hn n).toLp _) (hf.toLp _)] with p hd hp hq hs'
      rw [hd, hs', Pi.sub_apply, hp, hq, hZ, Pi.sub_apply]
    rw [hOp, ← hRepr]
    exact hD.trans_eq (congrArg (C * ·) (plane_norm _ hDiff))
  refine ⟨Tn, T, ?_, fun n => (hTn n).trans ?_, hT.trans ?_, hEntry, hEntryf⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hb : Tendsto (fun n => C * ‖(hn n).toLp _ - hf.toLp _‖) atTop (𝓝 0) := by
      have hd := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul C
      simpa only [dist_eq_norm, mul_zero] using hd
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm _ _).trans_le (hErr n)) hb
  · rw [plane_norm _ (hn n)]
    exact mul_le_mul_of_nonneg_left (hBn n) hC
  · rw [plane_norm _ hf]
    exact mul_le_mul_of_nonneg_left hBf hC

/-- Unweighted plane convergence gives operator norm convergence on the joint energy graph. -/
theorem labSplitNormalPair_jointEnergy_tendsto (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (hde : d + e = 2) (a b : Component) {Ln : ℕ → MomentumPair → ℂ} {L : MomentumPair → ℂ}
    {B : ℝ} (hn : ∀ n, MemLp (Ln n) 2 volume) (hf : MemLp L 2 volume)
    (ht : Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)))
    (hBn : ∀ n, ‖(hn n).toLp _‖ ≤ B) (hBf : ‖hf.toLp _‖ ≤ B) :
    LabSplitPairNormalConvergence S (S.jointEnergy h 1) hde a b Ln L (3 * B) := by
  apply pairNormal_tendsto S (S.jointEnergy h 1) hde a b id (fun _ _ => rfl)
    (by norm_num : (0 : ℝ) ≤ 3) ?_ ?_ hn hf ht hBn hBf
  · intro F hF
    obtain ⟨T, hT, hEntry⟩ := labSplitNormal_jointEnergy S hh hde (pairLift_memLp hde a b hF)
    rw [pairLift_normSq] at hT
    exact ⟨T, hT, hEntry⟩
  · exact fun F hF => normalSummable_joint S hh hde (pairLift_memLp hde a b hF)

/-- Removal-weighted plane convergence gives operator norm convergence on the physical free-energy graph. -/
theorem labSplitNormalPair_energy_tendsto (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (hde : d + e = 2) (a b : Component) {Ln : ℕ → MomentumPair → ℂ} {L : MomentumPair → ℂ}
    {B : ℝ} (hn : ∀ n, MemLp (weightedPlane (Ln n)) 2 volume) (hf : MemLp (weightedPlane L) 2 volume)
    (ht : Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)))
    (hBn : ∀ n, ‖(hn n).toLp _‖ ≤ B) (hBf : ‖hf.toLp _‖ ≤ B) :
    LabSplitPairNormalConvergence S (S.fock h).energy hde a b Ln L ((3 / (min 1 (Real.sqrt h)) ^ 2) * B) := by
  have hCost (F : PairKernel) (hF : MemLp (weightedPlane F) 2 volume) :
      MemLp (costly 0 (pairLift hde a b F)) 2 ((dm d).prod (dm e)) := by
    rw [costly_zero_pairLift]
    exact pairLift_memLp hde a b hF
  apply pairNormal_tendsto S (S.fock h).energy hde a b weightedPlane weightedPlane_sub
    (by positivity : 0 ≤ 3 / (min 1 (Real.sqrt h)) ^ 2) ?_ ?_ hn hf ht hBn hBf
  · intro F hF
    obtain ⟨T, hT, hEntry⟩ := labSplitNormal_energy S hh hde (hCost F hF)
    rw [costly_zero_pairLift, pairLift_normSq] at hT
    exact ⟨T, hT, hEntry⟩
  · exact fun F hF => normalSummable_energy S hh hde (hCost F hF)

end QG.Scalar.Fields
