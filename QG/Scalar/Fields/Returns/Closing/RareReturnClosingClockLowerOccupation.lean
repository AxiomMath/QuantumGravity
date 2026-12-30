import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalNumberSaving
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

/-! The strength-relative price of the literal lower remainder. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private markedEnergyOccupation_cut_support from QG.Scalar.Fields.Operators.MarkedNumberSaving
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private radialSubpower_mul radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {c : Constants} {H : Hilbert}

local instance lowerOccupationRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- The actual ordered rotation fixes the physical vacuum. The two finite
colour prefixes and both of their limits fix the same vector. -/
theorem rareReturn_closing_colour_fixes_vacuum {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (w : SplittingWindows N c) (S : Sectors H)
    (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z) :
    Z S.vac = S.vac := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ n := wickVertexDyadicStageLength (w.J n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  let A (i : Fin 2) (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
    wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
      (U i j n + (U i j n).adjoint)
  have hZero (i : Fin 2) (j n : ℕ) :
      wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
        (U i j n + (U i j n).adjoint) S.vac = 0 := by
    have hℓ (n : ℕ) : 1 ≤ ℓ n :=
      (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1/(24*r n*ℓ n)) (6/r n)}
    let hAnn : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let M := relativeEntry_countBandNumber ann hAnn
    let P := (M.spectral S).P (Iio 1)
    have hFix : P S.vac = S.vac := by
      apply S.ext
      intro k
      by_cases hk : k = 0
      · subst k
        filter_upwards [M.spectral_event S (Iio 1) measurableSet_Iio 0 S.vac] with a ha
        change S.wave 0 (P S.vac) a = _ at ha
        have hN : M.value 0 a ∈ Iio (1 : ℝ) := by
          change (∑ i : Fin 0, if a i ∈ ann then (1 : ℝ) else 0) < 1
          simp
        rwa [ite_eq_left hN] at ha
      · filter_upwards [M.spectral_event S (Iio 1) measurableSet_Iio k S.vac,
          vacuum_positive (S.fock c.hbar) hk] with a ha hVac
        change S.wave k (P S.vac) a = _ at ha
        change S.wave k S.vac a = 0 at hVac
        simpa only [hVac, ite_self] using ha
    have h := (wickVertexDyadic_projectedShell_annulusVacuum C c R ρ
      (show 0 < r n by dsimp only [r]; positivity) (hℓ n) (w.I n) (w.meets n)
      S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) (D j)
      (w.C₁/r n) (w.C₂/(r n)^2) (U i j n) (hU i j n)).1
    have h' := DFunLike.congr_fun h S.vac
    rw [ContinuousLinearMap.comp_apply, hFix, zero_apply] at h'
    exact h'
  have hFlow (i : Fin 2) (t : ℝ) : V i t S.vac = S.vac := by
    have hWFix (M : ℕ) : W i M (-t/c.hbar) S.vac = S.vac := by
      apply tendsto_nhds_unique (hW i M (-t/c.hbar) S.vac)
      refine (tendsto_const_nhds (f := atTop) (x := S.vac)).congr fun j => ?_
      have hAu : A i M j S.vac = 0 := by
        simp only [A, sum_apply, hZero, Finset.sum_const_zero]
      let Q : Op H := InnerProductSpace.rankOne ℂ S.vac S.vac
      let X : Op H := (((-t/c.hbar : ℝ) : ℂ)*Complex.I) • A i M j
      have hQ : Q S.vac = S.vac := by
        dsimp only [Q]
        rw [InnerProductSpace.rankOne_apply, S.vac_unit, one_smul]
      have hX : X S.vac = 0 := by simp only [X, smul_apply, hAu, smul_zero]
      have hS : SemiconjBy Q 0 X := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [mul_apply_eq_comp, zero_apply, map_zero, Q,
          InnerProductSpace.rankOne_apply, map_smul, hX, smul_zero]
      have hE := DFunLike.congr_fun hS.exp_right.eq S.vac
      simpa only [exp_zero, mul_apply_eq_comp, one_apply_eq_self, hQ] using hE
    apply tendsto_nhds_unique ((hV i S.vac).tendsto_at t)
    exact tendsto_const_nhds.congr (fun M => (hWFix M).symm)
  exact (congrArg (V 1 1) (hFlow 0 1)).trans (hFlow 1 1)

/-- A punctured strength estimate after a vacuum-annihilating contraction
also bounds the exact derivative after that same contraction. -/
private theorem lowerOccupation_deriv_norm {f : ℝ → H.E} {a : H.E} {K : ℝ}
    (hd : HasDerivAt f a 0) (h : ∀ᶠ s : ℝ in 𝓝[≠] 0, ‖f s - f 0‖ ≤ K*|s|) :
    ‖a‖ ≤ K := by
  apply le_of_tendsto hd.tendsto_slope.norm
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs₀
  have hs₀' : s ≠ 0 := hs₀
  rw [slope, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
  exact (div_le_iff₀ (abs_pos.mpr hs₀')).mpr hs

/-- The exact first-kick remainder has a linear strength price after
any vacuum-annihilating contraction. For large strength the kicked
vector is controlled by unitarity and the derivative by the small
strength estimate. -/
theorem rareReturn_closing_remainder_quotient (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {a : H.E}, HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) a 0 →
        ∀ (J : Op H), (∀ u, ‖J u‖ ≤ ‖u‖) → J S.vac = 0 →
        ∀ b : ℝ,
          ‖J (A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • a)‖ ≤ G L*(L*|b|) := by
  obtain ⟨G,hG,hG₀,hWarm⟩ := rareReturn_closing_opening_joint_strength A S hδ hM hN 0
  refine ⟨fun L => 1+2*G L,
    freePrice_add (radialSubpower_const 1) (radialSubpower_mul (radialSubpower_const 2) hG),
    fun L => by positivity [hG₀ L], ?_⟩
  filter_upwards [hWarm, eventually_gt_atTop (0 : ℝ)] with L hWarm hL
  intro B f hf hfBand hfn g a ha J hJ hJvac b
  let F (s : ℝ) := A.W S B ((s : ℂ) • g) S.vac
  have hF₀ : F 0 = S.vac := by simp only [F, Complex.ofReal_zero, zero_smul, A.W_zero]
  have hPrice (s : ℝ) (hs : |L*s| ≤ 1) : ‖J (F s)‖ ≤ G L*(L*|s|) := by
    obtain ⟨α,z,hz,hzN⟩ := hWarm B hf hfBand hfn hs
    have hLine : (L*s) • dilate L f = (s : ℂ) • g := by
      change (((L*s : ℝ) : ℂ)) • dilate L f = (s : ℂ) • ((L : ℂ) • dilate L f)
      rw [Complex.ofReal_mul, smul_smul, mul_comm]
    rw [hLine, Nat.cast_zero] at hz
    rw [← (powerZero _ _ _).mp hz, ← (S.scaling L).norm_map, map_sub,
      LinearIsometryEquiv.apply_symm_apply, map_smul, S.scaling_vac hL] at hzN
    have hs' := hJ (F s - α • S.vac)
    rw [map_sub, map_smul, hJvac, smul_zero, sub_zero] at hs'
    exact hs'.trans hzN
  have hDeriv : HasDerivAt (fun s : ℝ => J (F s)) (J a) 0 :=
    QG.Cutoffs.fixedDerivative J ha
  have hSmall : ∀ᶠ s : ℝ in 𝓝[≠] 0, |L*s| ≤ 1 := by
    have hCont : Continuous (fun s : ℝ => |L*s|) := by fun_prop
    have hh := hCont.continuousAt.eventually (eventually_le_nhds
      (show |L*(0 : ℝ)| < 1 by simp))
    exact hh.filter_mono nhdsWithin_le_nhds
  have haN : ‖J a‖ ≤ G L*L := lowerOccupation_deriv_norm hDeriv (by
    filter_upwards [hSmall] with s hs
    simpa only [hF₀, hJvac, sub_zero, mul_assoc] using hPrice s hs)
  have hKicked : ‖J (F b)‖ ≤ (1+G L)*(L*|b|) := by
    by_cases hb : |L*b| ≤ 1
    · exact (hPrice b hb).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hLarge : 1 ≤ L*|b| := by
        rw [← abs_of_pos hL, ← abs_mul]
        exact le_of_lt (lt_of_not_ge hb)
      calc
        _ ≤ ‖F b‖ := hJ _
        _ = 1 := ((A.W S B ((b : ℂ) • g)).norm_map _).trans S.vac_norm
        _ ≤ (1+G L)*(L*|b|) := by
          simpa only [one_mul] using mul_le_mul (show 1 ≤ 1+G L by linarith [hG₀ L])
            hLarge (by norm_num : (0 : ℝ) ≤ 1) (by positivity [hG₀ L])
  rw [map_sub, map_sub, hJvac, sub_zero, map_smul]
  calc
    ‖J (F b) - (b : ℂ) • J a‖ ≤ ‖J (F b)‖ + |b| * ‖J a‖ := by
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
        norm_sub_le (J (F b)) ((b : ℂ) • J a)
    _ ≤ (1+G L)*(L*|b|) + |b| * (G L*L) :=
      add_le_add hKicked (mul_le_mul_of_nonneg_left haN (abs_nonneg _))
    _ = _ := by ring

/-- A vacuum-annihilating spectral test that retains part of the opening
gives a lower bound on the exact remainder. The kicked vector contributes
at most its unit norm on this test at every strength. -/
theorem rareReturn_closing_remainder_quotient_lower (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) (g : Amp) (a : H.E) (J : Op H)
    (hJ : ∀ u, ‖J u‖ ≤ ‖u‖) (hVac : J S.vac = 0) (b : ℝ) :
    |b| * ‖J a‖ - 1 ≤ ‖J (A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • a)‖ := by
  let f := A.W S B ((b : ℂ) • g) S.vac
  have hf : ‖J f‖ ≤ 1 := (hJ _).trans_eq
    (((A.W S B ((b : ℂ) • g)).norm_map _).trans S.vac_norm)
  rw [map_sub, map_sub, hVac, sub_zero, map_smul]
  change |b| * ‖J a‖ - 1 ≤ ‖J f - (b : ℂ) • J a‖
  have h := norm_sub_norm_le ((b : ℂ) • J a) (J f)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h
  exact (sub_le_sub_left hf _).trans h

/-- The one-leg bound gives the uncentred inverse-number price in the
positive laboratory energy graph. -/
theorem rareReturn_closing_lower_weight_of_positive_norm (S : Sectors H)
    {h B p : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hp : 0 < p) (j : ℕ) (hj : p ≤ j)
    {v : H.E} (hSupport : ∀ n, ∀ᵐ k ∂volume,
      (∃ i : Fin n, B < h*‖k i‖) → S.wave n v k = 0) :
    ∃ z, Graph (((markedEnergyOccupation h).spectral S).mult
      (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) v z ∧
      ‖z‖ ≤ B^p * ‖(S.fock h).energy.P (Ioi 0) v‖ := by
  let M := markedEnergyOccupation h
  let E := M.spectral S
  let P := (S.fock h).energy.P (Ioi 0)
  let f (q : ℝ × ℝ) : ℂ := ((q.1^p/(1+q.2)^j : ℝ) : ℂ)
  let g (q : ℝ × ℝ) : ℂ := ind (Ioi (0 : ℝ)) q.1
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hg : Measurable g := (indBB measurableSet_Ioi).1.comp measurable_fst
  have hGraph : Graph (E.mult g) v (P v) := by
    apply (M.spectral_graph S hg v (P v)).mpr
    intro n
    have hv : Graph ((S.fock h).energy.mult (ind (Ioi 0))) v (P v) := by
      dsimp only [P]
      rw [← boundedInd _ measurableSet_Ioi]
      exact graphBounded _ (indBB measurableSet_Ioi) v
    have h := (S.energy_graph (hbar := h) (indBB measurableSet_Ioi).1 v (P v)).mp hv n
    exact h
  refine graphOfDomination hf hg hGraph (Real.rpow_nonneg hB _) ?_
  filter_upwards [markedEnergyOccupation_cut_support S hh hSupport] with q hq
  obtain ⟨he,hn,hBand⟩ := hq
  by_cases hpos : 0 < q.1
  · have hd : 0 < 1+q.2 := by positivity
    have hN : q.2 ≤ 1+q.2 := by linarith
    have hPow : q.2^p ≤ (1+q.2)^j := (Real.rpow_le_rpow hn hN hp.le).trans
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hj)
    have hE : q.1^p ≤ B^p*(1+q.2)^j := by
      calc
        _ ≤ (B*q.2)^p := Real.rpow_le_rpow he hBand hp.le
        _ = B^p*q.2^p := Real.mul_rpow hB hn
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hB _)
    have hg₁ : g q = 1 := by
      dsimp only [g, ind]
      exact indicator_of_mem (mem_Ioi.mpr hpos) _
    simpa only [f, hg₁, norm_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ q.1^p/(1+q.2)^j by positivity)]
      using (div_le_iff₀ (pow_pos hd j)).mpr hE
  · have hZero : q.1 = 0 := le_antisymm (le_of_not_gt hpos) he
    simp only [f, hZero, Real.zero_rpow hp.ne', zero_div, Complex.ofReal_zero, norm_zero]
    positivity

/-- On the one-particle sector above a positive energy, the inverse
occupation weight is a fixed constant. The joint graph controls that
projection with the explicit reciprocal energy price. -/
theorem rareReturn_closing_lower_weight_controls_single (S : Sectors H)
    {h e₀ p : ℝ} (he₀ : 0 < e₀) (hp : 0 < p) (j : ℕ) {v z : H.E}
    (hz : Graph (((markedEnergyOccupation h).spectral S).mult
      (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) v z) :
    ‖((markedEnergyOccupation h).spectral S).P (Ici e₀ ×ˢ ({1} : Set ℝ)) v‖ ≤
      (2^j/e₀^p)*‖z‖ := by
  let E := (markedEnergyOccupation h).spectral S
  let I := Ici e₀ ×ˢ ({1} : Set ℝ)
  let f (q : ℝ × ℝ) : ℂ := ((q.1^p/(1+q.2)^j : ℝ) : ℂ)
  let C : ℝ := 2^j/e₀^p
  have hI : MeasurableSet I := measurableSet_Ici.prod (measurableSet_singleton _)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDom : ∀ᵐ q ∂E.law v, ‖ind I q‖ ≤ C*‖f q‖ := Eventually.of_forall fun q => by
    by_cases hq : q ∈ I
    · have hEnergy : e₀ ≤ q.1 := hq.1
      have hn : q.2 = 1 := hq.2
      have hE : 0 < q.1 := he₀.trans_le hEnergy
      have hP : 0 < e₀^p := Real.rpow_pos_of_pos he₀ _
      have hConst : 0 < (2 : ℝ)^j := by positivity
      have hPow := Real.rpow_le_rpow he₀.le hEnergy hp.le
      rw [ind, indicator_of_mem hq]
      simp only [Pi.one_apply, norm_one, f, hn, one_add_one_eq_two, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ q.1^p/(2 : ℝ)^j by positivity)]
      calc
        _ ≤ q.1^p/e₀^p := (le_div_iff₀ hP).mpr (by simpa only [one_mul] using hPow)
        _ = C*(q.1^p/(2 : ℝ)^j) := by dsimp only [C]; field_simp
    · rw [ind, indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
  obtain ⟨u,hu,huN⟩ := graphOfDomination (indBB hI).1 hf hz hC hDom
  have hProj : Graph (E.mult (ind I)) v (E.P I v) := by
    rw [← boundedInd E hI]
    exact graphBounded E (indBB hI) v
  exact (graphUnique hu hProj) ▸ huN

private theorem lowerOccupation_vacuum_bounded (S : Sectors H) (h : ℝ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    (S.fock h).energy.bounded f S.vac = f 0 • S.vac := by
  apply graphUnique (graphBounded _ hf _)
  apply (S.energy_graph hf.1 _ _).mpr
  intro n
  by_cases hn : n = 0
  · subst n
    filter_upwards [S.wave_smul 0 (f 0) S.vac] with k hk
    simpa only [freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty, Pi.smul_apply] using hk
  · filter_upwards [S.wave_smul n (f 0) S.vac, vacuum_positive (S.fock h) hn] with k hk hv
    change S.wave n S.vac k = 0 at hv
    simp only [hk, hv, Pi.smul_apply, smul_zero]

/-- The exact dressed lower input has a strength-relative occupation
graph price on the signed orbit. An inverse carry with a scaled
label retains its explicit polynomial norm cost. -/
theorem rareReturn_closing_dressed_lower_weight {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (S : Sectors H) (Z P O : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M J η : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hη : 0 < η) (hη₁ : η < 1)
    {d dMax b₀ edge : ℝ} (hd₀ : 0 ≤ d) (hdMax : d ≤ dMax)
    (hb₀ : 0 ≤ b₀) (hEdge : b₀ < edge)
    (hPrefix : ∀ u, (S.fock c.hbar).energy.P (Iic dMax) u = u → P u = u)
    (hOuter : ∀ u, (S.fock c.hbar).energy.P (Iic b₀) u = u → O u = u)
    {p : ℝ} (hp : 0 < p) (j m : ℕ) (hj : p ≤ j) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ J →
        let g := L • dilate L f
        ∀ {a : H.E}, HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) a 0 →
        ∀ (b T σ : ℝ), ∀ {α : Amp}, normAmp α ≤ J * max 1 (L*|b|) →
        let E := (S.fock c.hbar).energy
        let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • a
        let v := E.P (Iic b₀) (O (Z (P (E.P (Iic d) ((S.fock c.hbar).free (L*T*σ) r)))))
        ∃ z, Graph (((markedEnergyOccupation c.hbar).spectral S).mult
          (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) v z ∧
          (1+(normAmp α)^2)^m * ‖z‖ ≤ G L * (c.hbar * L^(-1+η))^p * ((1+(L*|b|)^2)^m * (L*|b|)) := by
  obtain ⟨G,hG,hG₀,hStrength⟩ := rareReturn_closing_remainder_quotient A S hδ hM hJ
  let K := (1+J^2)^m
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let E := (S.fock c.hbar).energy
  have hFVac (s : ℝ) : (S.fock c.hbar).free s S.vac = S.vac := by
    rw [← translations_time (S.fock c.hbar)]
    exact vacuum_character (S.fock c.hbar) (-s,0)
  have hCapVac {d₀ : ℝ} (hd₀ : 0 ≤ d₀) : E.P (Iic d₀) S.vac = S.vac := by
    rw [← boundedInd E measurableSet_Iic,
      lowerOccupation_vacuum_bounded S c.hbar (indBB measurableSet_Iic)]
    change (Iic d₀).indicator (1 : ℝ → ℂ) 0 • S.vac = S.vac
    rw [indicator_of_mem (mem_Iic.mpr hd₀), Pi.one_apply, one_smul]
  have hPvac := hPrefix S.vac (hCapVac (hd₀.trans hdMax))
  have hOvac := hOuter S.vac (hCapVac hb₀)
  have hZvac := rareReturn_closing_colour_fixes_vacuum C R w S Z hZ
  refine ⟨fun L => K*G L, radialSubpower_mul (radialSubpower_const K) hG,
    fun L => mul_nonneg hK (hG₀ L), ?_⟩
  filter_upwards [hStrength, eventually_gt_atTop (0 : ℝ),
    rareReturn_closing_dressed_lower_one_leg C R w hd S Z P O hZ A hδ hM hη hη₁
      hdMax hEdge hPrefix hOuter] with L hStrength hL hSoft
  intro B f hf hfBand hfn g a ha b T σ α hα E' r v
  let F := (freeOrbit (S.fock c.hbar) c.quantum).V (-(L*T*σ),0)
  let D : Op H := (E.P (Ioi 0)).comp ((E.P (Iic b₀)).comp
    ((unitaryOp O).comp ((unitaryOp Z).comp ((unitaryOp P).comp
      ((E.P (Iic d)).comp (unitaryOp F))))))
  have hD (u : H.E) : ‖D u‖ ≤ ‖u‖ := by
    change ‖E.P (Ioi 0) (E.P (Iic b₀) (O (Z (P (E.P (Iic d) (F u))))))‖ ≤ ‖u‖
    refine (reached_projection_contract E measurableSet_Ioi _).trans
      ((reached_projection_contract E measurableSet_Iic _).trans ?_)
    rw [O.norm_map, Z.norm_map, P.norm_map]
    exact (reached_projection_contract E measurableSet_Iic _).trans_eq (F.norm_map u)
  have hDvac : D S.vac = 0 := by
    change E.P (Ioi 0) (E.P (Iic b₀) (O (Z (P (E.P (Iic d) (F S.vac)))))) = 0
    rw [show F S.vac = (S.fock c.hbar).free (L*T*σ) S.vac from translations_time _ _ _,
      hFVac, hCapVac hd₀, hPvac, hZvac, hOvac, hCapVac hb₀,
      ← boundedInd E measurableSet_Ioi, lowerOccupation_vacuum_bounded S c.hbar (indBB measurableSet_Ioi)]
    simp [ind]
  have hNorm := hStrength B hf hfBand hfn ha D hD hDvac b
  have hEq : D r = E.P (Ioi 0) v := by
    change E.P (Ioi 0) (E.P (Iic b₀) (O (Z (P (E.P (Iic d) (F r)))))) = _
    rw [show F r = (S.fock c.hbar).free (L*T*σ) r from translations_time _ _ _]
  rw [hEq] at hNorm
  let Q := c.hbar * L^(-1+η)
  have hQ : 0 ≤ Q := mul_nonneg c.quantum.le (Real.rpow_nonneg hL.le _)
  have hSupport (n : ℕ) : ∀ᵐ k ∂volume,
      (∃ i : Fin n, Q < c.hbar*‖k i‖) → S.wave n v k = 0 := by
    filter_upwards [(hSoft B hf hfBand ha b T σ).2 n] with k hk ⟨i,hi⟩
    exact hk ⟨i, lt_of_mul_lt_mul_left hi c.quantum.le⟩
  obtain ⟨z,hz,hzN⟩ := rareReturn_closing_lower_weight_of_positive_norm S c.quantum.le hQ hp j hj hSupport
  let strength := L*|b|
  have hstrength : 0 ≤ strength := by dsimp only [strength]; positivity
  have hMax : (max 1 strength)^2 ≤ 1+strength^2 := by
    rcases le_total strength 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  have hA : (normAmp α)^2 ≤ J^2*(1+strength^2) := by
    calc
      _ ≤ (J*max 1 strength)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hα 2
      _ = J^2*(max 1 strength)^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hMax (sq_nonneg _)
  have hK' : (1+(normAmp α)^2)^m ≤ K*(1+strength^2)^m := by
    dsimp only [K]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hA, sq_nonneg strength]
  refine ⟨z,hz,?_⟩
  calc
    _ ≤ (K*(1+strength^2)^m)*(Q^p*(G L*strength)) :=
      mul_le_mul hK' (hzN.trans (mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg hQ _)))
        (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [Q, strength]; ring

end QG.Scalar.Fields
