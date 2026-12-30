import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingInputNorms
import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingRowPrices
import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingSingle
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairFiniteStrength

/-! Scheduled chronological comparison on the original closing inputs. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private reachedPair_eq from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairWindows
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private scheduledClosing_singlePrice scheduledClosing_shearPrice scheduledClosing_shearSummand
  from QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingRowPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private installed_price_mono from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledProduct

/-- The uniform colour remainders on the selected prefix and their
exact single opening vector. -/
def RareReturnScheduledClosingColourBounds {H : Hilbert} (S : Sectors H) (c : Constants)
    (A : Shear c) (Bwhite : WhiteBasis) (D : RareGapCut) (d : ℕ)
    (V : Fin 2 → ℝ → Unitary H H) (r₀ R₀ N₀ p : ℝ) (K₁ K₂ : ℝ → ℝ) : Prop :=
    ∀ᶠ L : ℝ in atTop,
    let M := rareReturn_scheduledClosingBoundary d L
    let P i := wickVertexDyadic_colourBlockPrefix d i M
    let O i := rareReturn_ordered_physicalOpening S c A.cut D (P i)
    let E := (S.fock c.hbar).energy
    let Jinv := (S.scaling L).symm
    1 ≤ L ∧ d ≤ M^2 ∧ L/r₀ ≤ cutDyad D.first (M^2-d) ∧
    ∀ {f : Amp}, Amplitude f → ScalarOnly f → normAmp f ≤ N₀ →
    (∀ k, ‖k‖ ∉ Icc r₀ R₀ → f k = 0) →
    ∀ {aL zQ : H.E},
    (S.wave 1 aL =ᵐ[volume] rareSingleSector (L • dilate L f)) →
    (∀ n, n ≠ 1 → S.wave n aL =ᵐ[volume] 0) →
    Graph (((A.form (shift (L • dilate L f))).quadraticPart).stoneSpectrum S Bwhite).operator
      S.vac zQ →
    ∀ {t : ℝ}, |t| ≤ 1 →
    let b := (((-1 / c.hbar : ℝ) : ℂ) * Complex.I) • zQ
    let v i := rareReturn_orderedRaise S 1 (O i) aL
    E.graphBound p (Jinv (V 1 t (V 0 t aL) - aL - (t : ℂ) • (v 0 + v 1)))
      (K₁ L * t^2/L) ∧
    E.graphBound p (Jinv (V 1 t (V 0 t b) - b)) (K₂ L * |t|/L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The original two-colour comparison on one common even square-block
boundary. For fixed graph order and incident annulus, both remainders use
subpower prices uniform in the incident amplitude and the signed wait. -/
theorem rareReturn_scheduledClosing_colourErrors {H : Hilbert} {N : ℕ}
    (C : WickVertexCubeFamily N) (S : Sectors H) (c : Constants) (A : Shear c) (Bwhite : WhiteBasis)
    (D : RareGapCut) (R : WickShellRamp) (hR : R.μ = A.cut.mu)
    {d : ℕ} (hd : 25 ≤ d) (hFirst : D.first = d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + (2 : ℝ)^(d+n)))
    (hJMatch : ∀ n, J n = D.stage ((2 : ℝ)^(d+n)))
    (hStage : ∀ n, D.firstStage ≤ D.stage ((2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N))
    (cap : ℕ → ℕ) (mult : ℕ → ℕ → ℝ) (hF : ∀ n a, |mult n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → mult n a = 0) (hF₀ : ∀ n, mult n 0 = 1)
    (hF₁ : ∀ n, mult n 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (U : ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
    (V : Fin 2 → ℝ → Unitary H H) (G : Fin 2 → Spectrum H)
    (hStone : ∀ i, Stone (G i) (V i)) (q : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (Tstage : ℕ → ℝ) (h₃ : 2 ≤ Tstage 3)
    (hGrow : ∀ j ≥ 3, Tstage j ^ 4 ≤ Tstage (j+1))
    (hStageThreshold : ∀ t, 3 < D.stage t → Tstage (D.stage t) ≤ t)
    {r₀ R₀ N₀ p : ℝ} (hr₀ : 0 < r₀) (hR₀ : 0 < R₀) (hN₀ : 0 ≤ N₀)
    (hp : 0 ≤ p) (hq : 2*p ≤ (q : ℝ)) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let Bcut (k : ℕ) := (2*C₁+1)*((k : ℝ)+1)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ n, ℓ n^(123+q) * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    (∀ k n x y, ⟪x, U k n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R D.rho (r n) (ℓ n) (I n) S (cap n) (mult n) (Bcut k) x y) →
    (∀ i m (t : ℝ) (u : H.E), Tendsto
      (fun k => exp (((t : ℂ) * Complex.I) •
        (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i m,
          wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
            (U k n + (U k n).adjoint))) u) atTop (𝓝 (W i m t u))) →
    (∀ i (u : H.E), TendstoUniformly (fun m t => W i m (-t/c.hbar) u) (fun t => V i t u) atTop) →
    ∃ K₁ K₂ : ℝ → ℝ, subpower atTop id K₁ 0 ∧ subpower atTop id K₂ 0 ∧
      RareReturnScheduledClosingColourBounds S c A Bwhite D d V r₀ R₀ N₀ p K₁ K₂ := by
  let cut := A.cut
  intro r ℓ Bcut hI hCover hPrice hU hW hV
  have hρ : ContDiff ℝ ∞ D.rho := contDiff_infty.mpr D.smooth
  have hρ₀ (t : ℝ) (ht : t ≤ 1/4) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).1.not_ge ht
  have hρ₁ (t : ℝ) (ht : 1 ≤ t) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).2.not_ge ht
  obtain ⟨K, _, hFlow⟩ := rareReturn_physicalColour_scaledFlows C c R hρ hρ₀ hρ₁ hC₁ hC₂ q
  have hSingle (i : Fin 2) (M : ℕ) {lo hi : ℝ} (hTail : 6/(2 : ℝ)^M < lo)
      {a : H.E} (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
      (hScalar : isScalarSingleWave (S.wave 1 a))
      (hAnn : ∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc lo hi) :
      Graph (G i).operator a ((-Complex.I) • rareReturn_ordered_physicalOpening S c cut D
        (wickVertexDyadic_colourBlockPrefix d i M) a) := by
    obtain ⟨U', hU', W', V', Gt, hW', hV', hStone', hGraphs⟩ :=
      rareReturn_closingSingle_colourGraph_at_clearance C S c cut D R hR hd hFirst J hJ hJMatch hStage
        I cap mult hF hCap hF₀ hC₁ hC₂ i hI hCover
    have hUU : U' = U := by
      funext k n
      apply ContinuousLinearMap.ext
      intro z
      apply ext_inner_left ℂ
      intro x
      exact (hU' k n x z).trans (hU k n x z).symm
    subst U'
    have hWW (m : ℕ) (t : ℝ) (u : H.E) : W i m t u = W' m t u :=
      tendsto_nhds_unique (hW i m t u) (hW' m t u)
    have hVV (t : ℝ) (u : H.E) : V i t u = V' t u := by
      refine tendsto_nhds_unique ((hV i u).tendsto_at t) (((hV' u).tendsto_at t).congr ?_)
      exact fun m => (hWW m (-t/c.hbar) u).symm
    have hGraph := hGraphs M hTail ha hScalar hAnn
    exact ((hStone i).2 _ _).mp (by simpa only [hVV] using (hStone'.2 _ _).mpr hGraph)
  obtain ⟨Cr,Cm,Ca,Cb,Ct,hCr,hCm,hCa,hCb,_hCt,hRows⟩ :=
    rareReturn_ordered_physicalSecondRows c cut D
  obtain ⟨Cd,Cs,Cst,hCd,hCs,_hCst,hShearRows⟩ := rareReturn_ordered_physicalShearRows c cut D
  obtain ⟨S₁,hS₁,hS₁bound⟩ := rareReturn_scheduledClosing_single_prices c d
    (Ct := Ct) (B := N₀) hCr hCm hCa hCb hR₀.le hp
  obtain ⟨S₂,hS₂,hS₂bound⟩ := rareReturn_scheduledClosing_shear_norm A S Bwhite hr₀ hR₀.le hN₀
  obtain ⟨S₃,hS₃,hS₃bound⟩ := rareReturn_scheduledClosing_shear_prices c D d
    (Cst := Cst) hCd hCs hr₀ hR₀.le hp hS₂
  let η := 2^p * (1+Real.exp (K*B))
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  let K₁ L := (η^2/2+η/2+η)*S₁ L
  let K₂ L := (η^2+η)*S₃ L
  refine ⟨K₁, K₂, radialSubpower_mul (radialSubpower_const _) hS₁,
    radialSubpower_mul (radialSubpower_const _) hS₃, ?_⟩
  unfold RareReturnScheduledClosingColourBounds
  filter_upwards [rareReturn_scheduledClosing_boundary D d hFirst Tstage h₃ hGrow hStageThreshold hr₀]
    with L hBoundary
  obtain ⟨hL₁,hEven,hM,hN,hTail,hW₁,hWidth⟩ := hBoundary
  refine ⟨hL₁,hM,hN,?_⟩
  intro f hf hs hfN hfSupp aL zQ haL haL₀ hqZ t ht b v
  have hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r₀ ≤ ‖k‖ ∧ ‖k‖ ≤ R₀ :=
    ae_of_all _ fun k hk => not_not.mp (fun h => hk (congrFun (hfSupp k h) sc))
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let M := rareReturn_scheduledClosingBoundary d L
  let W₀ := rareReturn_scheduledClosingWidth d L
  let P i := wickVertexDyadic_colourBlockPrefix d i M
  let O i := rareReturn_ordered_physicalOpening S c cut D (P i)
  let F := ((dilate_valid hL hf).1 sc).toLp (dilate L f · sc)
  let radS := 2*(1+R₀)*rareReturn_annularLog r₀ L
  let w n := gapStageWidth D (cutDyad D.first n)
  let price i j := scheduledClosing_singlePrice c Cr Cm Ca Cb Ct R₀ p W₀
    ((P i).card*(P j).card : ℝ) ‖F‖
  let priceS i := scheduledClosing_shearPrice c Cd p W₀ radS ((P i).card : ℝ) ‖b‖
    (∑ n ∈ P i, scheduledClosing_shearSummand c Cs Cst (w n) radS ‖b‖)
  have hW₀ : 0 ≤ W₀ := zero_le_one.trans hW₁
  let E := (S.fock c.hbar).energy
  let Jinv := (S.scaling L).symm
  let a := (L : ℂ)⁻¹ • aL
  obtain ⟨hAmp, ha₀, haScalar, haAnn, _, hFsupport, hFwave⟩ :=
    rareReturn_matchedClosing_singleInput S c hL hR₀.le hf hs hAnn haL haL₀
  obtain ⟨hbAnn, hbWave, hb₀⟩ :=
    rareReturn_matchedClosing_shearInput A S Bwhite hL hf hs hAnn hqZ
  have ha := rareReturn_ordered_physical_pure S 1 ha₀
  have hb := rareReturn_ordered_physical_pure S 2 hb₀
  let T i := rareReturn_ordered_physicalTwoThree S c cut D (P i)
  let signed i := rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O i) ((-Complex.I) • T i)
  have hG (i : Fin 2) : Graph (G i).operator a (signed i a) := by
    rw [show signed i a = (-Complex.I) • O i a from ?_]
    · have hlog : 1 ≤ rareReturn_annularLog r₀ L := le_max_left _ _
      have hLt : r₀/(2*L*rareReturn_annularLog r₀ L) ≤ r₀/L := by
        apply div_le_div_of_nonneg_left hr₀.le hL
        calc
          L ≤ 2*L := by linarith
          _ ≤ 2*L*rareReturn_annularLog r₀ L := le_mul_of_one_le_right (by positivity) hlog
      exact hSingle i M (hTail.trans_le hLt) ha₀ haScalar haAnn
    · rw [show signed i = rareReturn_orderedLowAction S (O i) (T i) from
          rareReturn_ordered_physicalSignedLow_eq S (O i) (T i)]
      rw [rareReturn_ordered_first_single S (O i) (T i) ha]
      exact congrArg (fun y : H.E => -Complex.I • y) (reachedPair_eq S c cut D (P i) ha)
  have hPair (i j : Fin 2) (hij : i ≤ j) : Graph (G j).operator
      (rareReturn_orderedRaise S 1 (O i) a) (signed j (rareReturn_orderedRaise S 1 (O i) a)) :=
    rareReturn_reachedPair_matchedColour C S c cut D R hR hd hFirst J hJ hJMatch hStage I cap mult
      hF hCap hF₀ hF₁ hC₁ hC₂ hij U (W j) (V j) (G j) (hStone j) hEven ha hI hCover hU (hW j) (hV j)
  have hShear (i : Fin 2) : Graph (G i).operator b (signed i b) :=
    rareReturn_shearPair_matchedColour C S c cut D R hR hd hFirst J hJ hJMatch hStage I cap mult
      hF hCap hF₀ hF₁ hC₁ hC₂ i U (W i) (V i) (G i) (hStone i) M hL hr₀ hR₀.le
      (L • dilate L f) hbAnn hbWave hb₀ hTail hI hCover hU (hW i) (hV i)
  have hFlow' (i : Fin 2) {s : ℝ} (hs : 0 ≤ s) (hsq : s ≤ (q : ℝ)) :
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) s (2^s*(1+Real.exp (K*B))) :=
    hFlow S hd J hJ I cap mult hF hCap i hB hI hCover hPrice U (W i) (V i) hU (hW i) (hV i) hL hs hsq
  have hSec (i j : Fin 2) :
      ∃ down up, RareReturnOrderedSecondRows (S.fock (L*c.hbar)).energy S O T a L i j down up ∧
        down p + up p = price i j := by
    refine ⟨_, _, hRows S P i j hL hR₀ hW₀ ?_ F hFsupport ha hFwave, rfl⟩
    intro n hn
    exact (Finset.mem_union.mp hn).elim (hWidth i n) (hWidth j n)
  have hFirstRows (i : Fin 2) :
      ∃ down up, RareReturnOrderedShearRows (S.fock (L*c.hbar)).energy S O T b L i down up ∧
        down p + up p = priceS i := by
    refine ⟨_, _, hShearRows S P i hL hr₀ hR₀.le hW₀ (hWidth i) (L • dilate L f)
      hbAnn hb hbWave, rfl⟩
  choose down up hSec hSecEq using hSec
  choose downS upS hFirstRows hFirstEq using hFirstRows
  have h := rareReturn_ordered_physicalInstalled_comparison S c cut D P G V hStone
    (fun i => (-Complex.I) • O i) (fun i => (-Complex.I) • T i)
    (fun _ => rfl) (fun _ => rfl) ha hb hL hp hη ht
    (fun i => hFlow' i hp (by linarith)) (fun i => hFlow' i (by positivity) hq)
    hG hPair hShear (fun i j _ => hSec i j) hFirstRows
  have hLeading (i : Fin 2) :
      (L : ℂ) • (-Complex.I • rareReturn_orderedRaise S 1 (O i) a) =
      -Complex.I • v i := by
    rw [smul_comm (L : ℂ) (-Complex.I), ← map_smul, hAmp]
  have hPhase : ((t : ℂ)*Complex.I) • ((-Complex.I) • v 0 + (-Complex.I) • v 1) =
      (t : ℂ) • (v 0 + v 1) := by
    rw [← smul_add, smul_smul]
    congr 1
    rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
  let lead i := (L : ℂ) • (-Complex.I • rareReturn_orderedRaise S 1 (O i) a)
  let a' := (L : ℂ) • a
  let R₁ i j := down i j p + up i j p
  let R₂ i := downS i p + upS i p
  change E.graphBound p (Jinv (V 1 t (V 0 t a') - a' - ((t : ℂ)*Complex.I) • (lead 0 + lead 1)))
    (((η^2*R₁ 0 0/2+η*R₁ 1 1/2+η*R₁ 0 1)*t^2)/L) ∧
    E.graphBound p (Jinv (V 1 t (V 0 t b) - b)) (((η^2*R₂ 0+η*R₂ 1)*|t|)/L) at h
  have hA : a' = aL := hAmp
  have hLead (i : Fin 2) : lead i = -Complex.I • v i := hLeading i
  have hR₁ (i j : Fin 2) : R₁ i j = price i j := hSecEq i j
  have hR₂ (i : Fin 2) : R₂ i = priceS i := hFirstEq i
  rw [hA, hLead, hLead, hPhase, hR₁, hR₁, hR₁, hR₂, hR₂] at h
  have hFsize : ‖F‖ ≤ N₀ := (rareReturn_scheduledClosing_scalar_norm hf hL).trans hfN
  have hbsize : ‖b‖ ≤ S₂ L := hS₂bound hL hf hfN hfSupp hqZ
  have h₁ (i j : Fin 2) : price i j ≤ S₁ L := hS₁bound L i j (norm_nonneg _) hFsize
  have h₂ (i : Fin 2) : priceS i ≤ S₃ L :=
    hS₃bound L i (norm_nonneg _) hbsize (hWidth i)
  constructor
  · apply installed_price_mono h.1
    have hPrice₁ : η^2*price 0 0/2+η*price 1 1/2+η*price 0 1 ≤ K₁ L := by
      calc
        _ ≤ η^2*S₁ L/2+η*S₁ L/2+η*S₁ L := by gcongr <;> apply h₁
        _ = _ := by dsimp only [K₁]; ring
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice₁ (sq_nonneg t)) hL.le
  · apply installed_price_mono h.2
    have hPrice₂ : η^2*priceS 0+η*priceS 1 ≤ K₂ L := by
      calc
        _ ≤ η^2*S₃ L+η*S₃ L := by gcongr <;> apply h₂
        _ = _ := by dsimp only [K₂]; ring
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice₂ (abs_nonneg t)) hL.le

end QG.Scalar.Fields
