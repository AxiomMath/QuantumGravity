import QG.Scalar.Laboratory.Resets.PathResetCoreWait
import QG.Scalar.Laboratory.Paths.PathOrthogonality
import QG.Scalar.Laboratory.Paths.PathEnergyGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift
import QG.Scalar.Fields.Probes.Moments.MeanResponse
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Exact removal of a path load and propagation of joint moments before the wait. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Records Witness Oscillator Approximation QG.Spectral
open QG.Scalar.Fields

open private weighted_amplitude_norm_continuous from QG.Boson.LabelBounds
open private weightAmp_budget labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private lintegral_le_iff_truncated_reads from QG.Scalar.Laboratory.Paths.PathEnergyGraph
open private resetScaling_vacuum from QG.Scalar.Laboratory.Resets.PathResetCutSandwich
open private fieldTransport_pull from QG.Scalar.Laboratory.Resets.PathResetTransport

variable {c : Constants} {x : Realized c}

/-- Removing the ideal load leaves the ordinary cut displacement of the
scalar momentum error. The nominal load contributes no Weyl phase. -/
theorem pathReset_residualFrame_eq (w : Field x) (S : Sectors x.H) (A : Shear c)
    (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (l : Layout) (r : ℝ) {L : ℝ} (hL : 0 < L) (h : Path → Test) (i : Path) :
    (load w l r L h i).trans (pathResetLoadChart S w l r L i).symm =
      ((S.scaling L).trans x.J).symm.trans (S.displacement (amplitude c.hbar (momentumPulse (h i)))) := by
  let z := momentumPulse (h i)
  let g := amplitude c.hbar z
  let P := (S.scaling L).trans x.J
  let load₀ := load w l r L 0 i
  have hz : commutingShift z = 0 := by
    funext k a
    have hz : transform (0 : Test) k = 0 := by
      rw [← Labels.transformSchwartz_apply, map_zero, zero_apply]
    rcases a with ij | u
    · simpa [z, momentumPulse, commutingShift, sc, fourierSlice] using hz
    · cases u
      simp [z, momentumPulse, commutingShift, sc, fourierSlice_zero]
  have hload (v : x.H.E) : load w l r L h i v = load₀ (w.W (dilate L g) v) :=
    DFunLike.congr_fun (PathOrthogonality.load_eq_noiseless_mul w hL h i) v
  have hW (v : x.H.E) : w.W (dilate L g) (P v) = P (S.displacement g v) := by
    have hk := sharpReturn_firstKick_eq_ordinary A S e hc w z hz hL L⁻¹ (S.scaling L v)
    rw [mul_inv_cancel₀ hL.ne', one_smul] at hk
    simpa only [P, g, LinearIsometryEquiv.trans_apply,
      S.scaling_displacement hL (amplitude_valid c.quantum z)] using hk
  ext v
  change P.symm (load₀.symm (load w l r L h i v)) = S.displacement g (P.symm v)
  have hk := hW (P.symm v)
  rw [P.apply_symm_apply] at hk
  rw [hload, load₀.symm_apply_apply, hk, P.symm_apply_apply]

/-- The literal field reduction has the same residual columns as the
ordinary error displacement applied to its noiseless comoving state. -/
theorem pathReset_residualState_eq (w : Field x) (S : Sectors x.H) (A : Shear c)
    (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (l : Layout) (r : ℝ) {L : ℝ} (hL : 0 < L) (h : Path → Test) (i : Path) (ρ : State x.H) :
    inFrame ((load w l r L h i).trans (pathResetLoadChart S w l r L i).symm) ρ =
      inFrame (S.displacement (amplitude c.hbar (momentumPulse (h i))))
        (inFrame ((S.scaling L).trans x.J).symm ρ) := by
  rw [pathReset_residualFrame_eq w S A e hc l r hL h i]
  rfl

private theorem residual_jointGraph_of_weighted (S : Sectors x.H) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      (∀ j ≤ m + 2, Amplitude (weightAmp (labelWeight j) g) ∧
        normAmp (weightAmp (labelWeight j) g) ≤ 1) →
      ∀ {v z : x.H.E}, Graph ((S.jointEnergy c.hbar 1).power m) v z →
        (S.jointEnergy c.hbar 1).graphBound m (S.displacement g v) (C * ‖z‖) := by
  obtain ⟨D, hD, hPoly⟩ := rareReturn_reached_displacement_joint_power S c.quantum m
  let K := c.hbar + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity [c.quantum]
  let ω (k : Space3) := c.hbar * ‖k‖ + 1
  have hω : Measurable ω := by fun_prop
  have hω₀ (k : Space3) : 0 ≤ ω k := by dsimp [ω]; positivity [c.quantum]
  have hωK (k : Space3) : ω k ≤ K * (1 + ‖k‖) := by
    dsimp only [ω, K]
    nlinarith [norm_nonneg k, c.quantum]
  refine ⟨(3 + D * K + K)^m, by positivity, fun {g} hg hgW {v z} hz => ?_⟩
  have hωg : Amplitude (weightAmp ω g) ∧ normAmp (weightAmp ω g) ≤ K := by
    have h := weightAmp_budget hg hω (hgW 1 (by omega)).1 hK fun k => by
      rw [abs_of_nonneg (hω₀ k), abs_of_nonneg (by unfold labelWeight; positivity)]
      apply (hωK k).trans
      exact mul_le_mul_of_nonneg_left (by
        unfold labelWeight
        rw [pow_one]
        exact le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))) hK
    exact ⟨h.1, h.2.trans (mul_le_of_le_one_right hK (hgW 1 (by omega)).2)⟩
  have hw (j : ℕ) (hj : j + 1 ≤ m + 2) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) g) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) g) ≤ K := by
    have h := weightAmp_budget hg (hω.mul (LabelBounds.measurable_labelWeight j))
      (hgW (j+1) hj).1 hK fun k => by
        change |ω k * labelWeight j k| ≤ K * |labelWeight (j+1) k|
        rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by unfold labelWeight; positivity)),
          abs_of_nonneg (by unfold labelWeight; positivity)]
        calc
          _ ≤ (K * (1 + ‖k‖)) * labelWeight j k :=
            mul_le_mul_of_nonneg_right (hωK k) (by unfold labelWeight; positivity)
          _ = K * labelWeight (j+1) k := by simp only [labelWeight, pow_succ]; ring
    exact ⟨h.1, h.2.trans (mul_le_of_le_one_right hK (hgW (j+1) hj).2)⟩
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have he : weightAmp ω (weightAmp (labelWeight 1) g) =
        weightAmp (fun k => ω k * labelWeight 1 k) g := by
      funext k i
      simp [weightAmp, mul_assoc]
    rw [he]
    exact (hw 1 (by omega)).1
  have hWeighted (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ≤ K := by
    have he : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    obtain ⟨ha, hN⟩ := hw (j+1) (by omega)
    refine ⟨amplitude_smul _ ha, ?_⟩
    rwa [← ampLp_norm (amplitude_smul _ ha), ampLp_smul _ ha, norm_smul,
      Complex.norm_I, one_mul, ampLp_norm ha]
  have hgN : normAmp g ≤ 1 := by
    have h := weightAmp_budget (w := fun _ => 1) hg measurable_const
      (hgW 0 (by omega)).1 zero_le_one fun k => by
        simp only [abs_one, one_mul]
        exact (labelWeight_ge_one 0 k).trans (le_abs_self _)
    have he : weightAmp (fun _ => 1) g = g := by funext k a; simp [weightAmp]
    simpa only [he, one_mul] using h.2.trans (by simpa only [one_mul] using (hgW 0 (by omega)).2)
  have hpair : |(pairAmp g (weightAmp ω g)).re| ≤ K :=
    (Complex.abs_re_le_norm _).trans ((pair_bound hg hωg.1).trans
      ((mul_le_mul hgN hωg.2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)))
  obtain ⟨y, hy, hN⟩ := hPoly hg (hgW 1 (by omega)).1 hωg.1 hω₁ K hK hWeighted hz
  exact ⟨y, hy, hN.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hpair (3 + D * K)) _) (norm_nonneg _))⟩

private theorem residual_moment_column {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {m : ℕ} {v y : H.E} (hy : Graph (E.power m) v y) :
    (∫⁻ a, ENNReal.ofReal ((1 + max a 0) ^ (2 * (m : ℝ))) ∂E.law v) =
      ENNReal.ofReal (‖y‖ ^ 2) := by
  have hpos : 0 ≤ᵐ[E.law v] fun a => (1 + a) ^ (2 * (m : ℝ)) :=
    (positiveAE hE v).mono fun a ha => Real.rpow_nonneg (by positivity) _
  rw [powerNorm hE hy, ofReal_integral_eq_lintegral_ofReal ((powerMoment hE _ _).mp hy.1) hpos]
  apply lintegral_congr_ae
  filter_upwards [positiveAE hE v] with a ha
  rw [max_eq_left ha]

private theorem residual_moment_le_of_graph {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    (m : ℕ) (ρ : State H) (U : Unitary H H) {C : ℝ}
    (hg : ∀ {v y : H.E}, Graph (E.power m) v y → E.graphBound m (U v) (C * ‖y‖))
    (hm : ScalarModel.moment E ρ (2 * (m : ℝ)) < ⊤) :
    ScalarModel.moment E (inFrame U ρ) (2 * (m : ℝ)) ≤
      ENNReal.ofReal (C^2) * ScalarModel.moment E ρ (2 * (m : ℝ)) := by
  obtain ⟨y, hy, _⟩ := moment_power_vectors hE ρ (2 * (m : ℝ)) hm
  have hy' (j : ℕ) : Graph (E.power m) (ρ.vec j) (y j) := by
    convert hy j using 2
    ring
  unfold ScalarModel.moment
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  obtain ⟨z, hz, hzN⟩ := hg (hy' j)
  change (∫⁻ a, ENNReal.ofReal ((1 + max a 0) ^ (2 * (m : ℝ))) ∂E.law (U (ρ.vec j))) ≤ _
  rw [residual_moment_column hE hz, residual_moment_column hE (hy' j),
    ← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hzN 2)

/-- At each fixed order, a subpower moment of the noiseless comoving
blank propagates to all four literal perturbed inputs on one tail. -/
theorem pathReset_residualMoments_of_blank (w : Field x) (S : Sectors x.H) (A : Shear c)
    (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e) (l : Layout) (r : ℝ)
    {sizes : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ}
    (hErr : Paths.ErrorClass sizes h b) (ρ : ∀ n, 8 < sizes n → State x.H) (m : ℕ)
    (hBlank : ∀ β > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
      ScalarModel.moment (S.jointEnergy c.hbar 1)
        (inFrame ((S.scaling (sizes n)).trans x.J).symm (ρ n p)) (2 * (m : ℝ)) ≤
          ENNReal.ofReal ((sizes n) ^ β)) :
    ∀ α > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < sizes n) (i : Path),
      ScalarModel.moment (S.jointEnergy c.hbar 1)
        (inFrame ((load w l r (sizes n) (h n) i).trans
          (pathResetLoadChart S w l r (sizes n) i).symm) (ρ n p)) (2 * (m : ℝ)) ≤
          ENNReal.ofReal ((sizes n) ^ α) := by
  intro α hα
  let g (n : ℕ) (i : Path) := amplitude c.hbar (momentumPulse (h n i))
  have hWeight : ∀ᶠ n in atTop, ∀ (i : Path) (j : Fin (m+3)),
      normAmp (weightAmp (labelWeight j.val) (g n i)) ≤ 1 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    let G (a : Test) := normAmp (weightAmp (labelWeight j.val) (amplitude c.hbar (momentumPulse a)))
    have hG : Continuous G := (weighted_amplitude_norm_continuous j.val c.quantum).comp
      (show Continuous momentumPulse by unfold momentumPulse; fun_prop)
    have hG₀ : G 0 = 0 := by
      dsimp only [G]
      rw [show momentumPulse (0 : Test) = 0 from rfl, amplitude_zero_label,
        show weightAmp (labelWeight j.val) 0 = 0 by funext k a; simp [weightAmp], normAmp_zero]
    have hlim : Tendsto (fun n => G (h n i)) atTop (𝓝 0) :=
      hG₀ ▸ (hG.continuousAt (x := 0)).tendsto.comp (hErr.2.2.2 i)
    exact (hlim.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le
  obtain ⟨C, _, hGraph⟩ := residual_jointGraph_of_weighted S m
  have hβ : 0 < α / 2 := half_pos hα
  have hSize : ∀ᶠ n in atTop, C^2 ≤ sizes n ^ (α/2) :=
    ((tendsto_rpow_atTop hβ).comp hErr.1).eventually_ge_atTop (C^2)
  filter_upwards [hBlank (α/2) hβ, hWeight, hSize] with n hn hw hLarge p i
  have hL : 0 < sizes n := by linarith
  let σ := inFrame ((S.scaling (sizes n)).trans x.J).symm (ρ n p)
  let E := S.jointEnergy c.hbar 1
  have hFinite : ScalarModel.moment E σ (2 * (m : ℝ)) < ⊤ := (hn p).trans_lt ENNReal.ofReal_lt_top
  rw [pathReset_residualState_eq w S A e hc l r hL (h n) i (ρ n p)]
  refine (residual_moment_le_of_graph (S.joint_nonnegative c.quantum zero_le_one)
    m σ (S.displacement (g n i))
    (hGraph (amplitude_valid c.quantum _) (fun j hj => ⟨weighted_amplitude_valid j c.quantum _,
      hw i ⟨j, by omega⟩⟩)) hFinite).trans ?_
  change ENNReal.ofReal (C^2) * ScalarModel.moment E σ (2 * (m : ℝ)) ≤ ENNReal.ofReal ((sizes n)^α)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hLarge) (hn p)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), ← Real.rpow_add hL]
  congr 2
  ring

section StoredBlank

variable {f : Factors x} (hf : Assigned x f) (w : Field x)
    {l : Layout} {r L : ℝ} (R : Reset l r c) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (A : Shear c) (b : WhiteBasis) (head : ℕ) (hL : 0 < L)
    {K Y : Hilbert} (F : Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    (ρ : State x.H) (hρ : Reduced J.left.pull (pathStored_of_field_split w R F J he).blank ρ)

include hf hS hD hDv hρ

/-- The comoving field reduction of the exact stored blank reads the
two-phase sandwich on the original field and memory carrier. -/
theorem pathReset_comovingBlank_read_of_sandwich (Q : Op x.H) :
    let t := -1 / c.hbar
    let G := pathResetComovingPhase S A hL b head t
    let T := (S.scaling L).trans ((pathSelectedGauge S A hL b head t).trans x.J)
    let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
    let v := J.pair S.vac (pathPacketVector R)
    let y := pathResetFieldUnitary J G (U (pathResetFieldUnitary J G.symm v))
    (inFrame ((S.scaling L).trans x.J).symm ρ).read Q = ev y (J.left.pull Q) := by
  intro t G T U v y
  let P := (S.scaling L).trans x.J
  have hReach : Reduced (pullOp (pathPhysicalRotation F J D Canonical.Gate.resetEndpoint) ∘ J.left.pull)
      (pathResetStart R J) ρ :=
    fun B => (hρ B).trans (pathPhysicalRotation_endpoint w R F J D he hD hDv (J.left.pull B))
  have hT : T.trans P.symm = G := by
    ext u
    change (S.scaling L).symm (x.J.symm (x.J (pathSelectedGauge S A hL b head t (S.scaling L u)))) =
      (S.scaling L).symm (pathSelectedGauge S A hL b head t (S.scaling L u))
    rw [x.J.symm_apply_apply]
  have hground : x.J.symm x.o = S.vac := by
    rw [Canonical.BH.assignedCutGround hf, hS]
    rfl
  have hv : pathResetFieldUnitary J G.symm v = J.pair (T.symm x.o) (pathPacketVector R) := by
    change pathResetFieldUnitary J G.symm (J.pair S.vac (pathPacketVector R)) = _
    rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
    congr 1
    change (S.scaling L).symm ((pathSelectedGauge S A hL b head t).symm (S.scaling L S.vac)) =
      (S.scaling L).symm ((pathSelectedGauge S A hL b head t).symm (x.J.symm x.o))
    rw [hground, resetScaling_vacuum S hL]
  have hpull : pullOp T (pullOp P.symm Q) = pullOp G Q := by
    rw [← hT]
    rfl
  have hread := pathResetTransport_read D R F J T Canonical.Gate.resetEndpoint ρ hReach (pullOp P.symm Q)
  dsimp only at hread
  rw [hpull, ← fieldTransport_pull J G Q, ← hv] at hread
  rw [pushed P.symm ρ Q, hread]
  let W := pathResetFieldUnitary J G
  let a := U (pathResetFieldUnitary J G.symm v)
  change ⟪a, W.symm (J.left.pull Q (W a))⟫_ℂ = ⟪W a, J.left.pull Q (W a)⟫_ℂ
  rw [← W.inner_map_map a, W.apply_symm_apply]

/-- At each fixed moment cap, an eventual bound on the exact finite
sandwich passes to the full joint moment of the actual comoving blank. -/
theorem pathReset_comovingBlank_moment_le_of_sandwich (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (budget :
      let t := -1 / c.hbar
      let T := (S.scaling L).trans ((pathSelectedGauge S A hL b head t).trans x.J)
      let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
      let v := J.pair S.vac (pathPacketVector R)
      let E := S.jointEnergy c.hbar 1
      ∀ d : ℕ, ∀ᶠ n in atTop,
        let y := pathResetSandwichFinite S A hL b head t J U v n
        (ev y (J.left.pull (E.bounded (cost (d : ℝ) ∘
          fun a => (1 + max a 0) ^ (2 * (m : ℝ)))))).re ≤ C) :
    ScalarModel.moment (S.jointEnergy c.hbar 1) (inFrame ((S.scaling L).trans x.J).symm ρ) (2 * (m : ℝ)) ≤
      ENNReal.ofReal C := by
  let σ := inFrame ((S.scaling L).trans x.J).symm ρ
  let E := S.jointEnergy c.hbar 1
  let q (a : ℝ) := (1 + max a 0) ^ (2 * (m : ℝ))
  change (∑' j, ∫⁻ a, ENNReal.ofReal (q a) ∂E.law (σ.vec j)) ≤ ENNReal.ofReal C
  rw [← lintegral_sum_measure]
  change (∫⁻ a, ENNReal.ofReal (q a) ∂stateLaw σ E) ≤ ENNReal.ofReal C
  apply (lintegral_le_iff_truncated_reads σ E (by fun_prop)
    (fun a => Real.rpow_nonneg (by positivity : 0 ≤ 1 + max a 0) _) hC).mpr
  intro d
  let Q := J.left.pull (E.bounded (cost (d : ℝ) ∘ q))
  have hr := pathReset_comovingBlank_read_of_sandwich hf w R S hS A b head hL F J D he hD hDv ρ hρ
    (E.bounded (cost (d : ℝ) ∘ q))
  change (σ.read (E.bounded (cost (d : ℝ) ∘ q))).re ≤ C
  rw [hr]
  let t := -1 / c.hbar
  let T := (S.scaling L).trans ((pathSelectedGauge S A hL b head t).trans x.J)
  let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
  let v := J.pair S.vac (pathPacketVector R)
  have hl := pathReset_sandwichLimit S A hL b head t J U v
  exact le_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (hl.inner ((Q.continuous.tendsto _).comp hl)))
    (budget d)

end StoredBlank

end QG.Scalar.Laboratory
