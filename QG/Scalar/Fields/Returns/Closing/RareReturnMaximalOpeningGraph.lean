import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPhysicalColourGroup
import QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedNumberBand
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedDefect
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedPlane
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! Exact maximal colour graphs on a closing single and its energy image. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private wickVertexDyadic_colourTailRadii_upper from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailVacuum
open private freeTotal_one from QG.Scalar.Fields.Returns.Laws.RareSingle
open private cutDyad cutDyad_pos gapStageWidth rareGapFactor rareTripleRadius rareSplitGap_smul
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor_scale from QG.Scalar.Fields.Returns.Gap.RareReturnBareScaling
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private openingEnergy_wave_zero from QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator

open private orderedOccupation_orthogonal from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_numberSeparation from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowNumberExt

variable {H : Hilbert}

private theorem closingSingle_tailFixed (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (i M : ℕ) {a : H.E} {b : ℝ}
    (hb : 6/(2 : ℝ)^M < b)
    (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hAnn : ∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → b ≤ ‖k 0‖) :
    wickVertexDyadic_colourTailVacuum S d J i M a = a := by
  classical
  let B := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J i M}
  let hB : MeasurableSet B := (wickVertexDyadic_colourTailRadii_measurable d J i M).preimage
    continuous_norm.measurable
  let A := relativeEntry_countBandNumber B hB
  change (A.spectral S).P (Iio (1 : ℝ)) a = a
  apply S.ext
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [A.spectral_event S (Iio (1 : ℝ)) measurableSet_Iio 1 a, hAnn]
      with k hk hAnn'
    rw [hk]
    by_cases hzero : S.wave 1 a k = 0
    · simp only [hzero, ite_self]
    · have hOut : k 0 ∉ B := fun h =>
        (not_le_of_gt (hb.trans_le (hAnn' hzero))) (wickVertexDyadic_colourTailRadii_upper h)
      have hCount : A.value 1 k = 0 := by
        change (∑ j : Fin 1, if k j ∈ B then (1 : ℝ) else 0) = 0
        simp [hOut]
      simp [hCount]
  · filter_upwards [A.spectral_event S (Iio (1 : ℝ)) measurableSet_Iio n a, ha n hn]
      with k hk hzero
    simp only [hk, hzero, Pi.zero_apply, ite_self]

private theorem closingSingle_energyFixed (S : Sectors H) (c : Constants)
    {a : H.E} {B D : ℝ} (hD : c.hbar * B ≤ D)
    (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hAnn : ∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ≤ B) :
    (S.fock c.hbar).energy.P (Iic D) a = a := by
  let A := ShellObservable.charge c.hbar
  change (A.spectral S).P (Prod.fst ⁻¹' Iic D) a = a
  apply S.ext
  intro n
  have hEvent := A.spectral_event S (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n a
  by_cases hn : n = 1
  · subst n
    filter_upwards [hEvent, hAnn] with k hk hAnn'
    rw [hk]
    by_cases hzero : S.wave 1 a k = 0
    · simp only [hzero, ite_self]
    · have hCut : A.value 1 k ∈ Prod.fst ⁻¹' Iic D := by
        change (freeTotal c.hbar k).1 ≤ D
        rw [freeTotal_one]
        exact (mul_le_mul_of_nonneg_left (hAnn' hzero) c.quantum.le).trans hD
      rw [ite_eq_left hCut]
  · filter_upwards [hEvent, ha n hn] with k hk hzero
    simp only [hk, hzero, Pi.zero_apply, ite_self]

/-- Both the laboratory single and its first free-energy image lie in the
same colour-tail vacuum and energy clip. The indices depend only on the
annular radii and the window scale. -/
theorem rareReturn_closingSingle_colourWindows (S : Sectors H) (c : Constants)
    (d : ℕ) (J : ℕ → ℝ) (i : Fin 2) {b B K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∃ M₀ j₀ : ℕ, ∀ M j, M₀ ≤ M → j₀ ≤ j →
      ∀ {a aE : H.E}, (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
      (∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc b B) →
      Graph ((S.fock c.hbar).energy.operator) a aE →
      let Q := wickVertexDyadic_colourTailVacuum S d J i.val M
      let P := (S.fock c.hbar).energy.P (Iic (K*((j : ℝ)+1)))
      Q a = a ∧ Q aE = aE ∧ P a = a ∧ P aE = aE := by
  have hRadius : Tendsto (fun M : ℕ => 6 / (2 : ℝ)^M) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)).const_mul (6 : ℝ)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hRadius.eventually_lt_const hb)
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (c.hbar * B / K)
  refine ⟨M₀, j₀, fun M j hM hj a aE ha hAnn haE => ?_⟩
  have hEa : ∀ n, n ≠ 1 → S.wave n aE =ᵐ[volume] 0 :=
    fun n hn => openingEnergy_wave_zero S c haE n (ha n hn)
  have hEAnn : ∀ᵐ k ∂volume, S.wave 1 aE k ≠ 0 → ‖k 0‖ ∈ Icc b B := by
    filter_upwards [(S.energy_graph freqMeas a aE).mp haE 1, hAnn] with k hk hAk hNe
    exact hAk (fun h => hNe (by rw [hk, h, smul_zero]))
  have hD : c.hbar * B ≤ K * ((j : ℝ)+1) := by
    rw [mul_comm K]
    apply (div_le_iff₀ hK).mp
    exact hj₀.le.trans ((Nat.cast_le.mpr hj).trans (by linarith : (j : ℝ) ≤ (j : ℝ)+1))
  exact ⟨closingSingle_tailFixed S d J i M (hM₀ M hM) ha (hAnn.mono fun _ h hz => (h hz).1),
    closingSingle_tailFixed S d J i M (hM₀ M hM) hEa (hEAnn.mono fun _ h hz => (h hz).1),
    closingSingle_energyFixed S c hD ha (hAnn.mono fun _ h hz => (h hz).2),
    closingSingle_energyFixed S c hD hEa (hEAnn.mono fun _ h hz => (h hz).2)⟩

/-- The signed Stone spectrum of the physical time line is the image
of the original colour spectrum by multiplication by `-1 / hbar`. -/
theorem rareReturn_physicalColour_signedStone (c : Constants) (G : Spectrum H)
    (V : ℝ → Unitary H H)
    (hPhase : ∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) :
    ∃ Gt : Spectrum H, Stone Gt V ∧ ∀ u w : H.E, Graph G.operator u w →
      Graph Gt.operator u (((-c.hbar⁻¹ : ℝ) : ℂ) • w) := by
  let a : ℝ := -c.hbar⁻¹
  let q (x : ℝ) := a*x
  have hq : Measurable q := measurable_const.mul measurable_id
  refine ⟨(marginal G hq).spectral, stoneOfGroup _ ?_, ?_⟩
  · intro t u
    have he : wave (-t/c.hbar) = wave t ∘ q := by
      funext x
      simp only [wave, Function.comp_apply, q, a]
      have hh : (-t/c.hbar)*x = t*(-c.hbar⁻¹*x) := by ring
      rw [hh]
    rw [hPhase, he, marginalBounded G hq (waveBB t)]
  · intro u w hw
    exact (marginalGraph G hq freqMeas u _).mpr
      ((scaledGraph G (neg_ne_zero.mpr (inv_ne_zero c.quantum.ne')) u w).mpr hw)

/-- The original square-block colour group has the exact stabilized
finite-window graph on the laboratory closing single and its energy
image. Its physical-time Stone spectrum has the corresponding signed
graphs on the same two vectors and at the same indices. -/
theorem rareReturn_closingSingle_maximalColourGraphs {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (S : Sectors H) {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1) (hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂) (i : Fin 2) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let E := (S.fock c.hbar).energy
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) ∧
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
        wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
      ∃ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (G Gt : Spectrum H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) ∧
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) ∧
        (∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) ∧ Stone Gt V ∧
        ∀ {b B : ℝ}, 0 < b → ∃ M₀ j₀ : ℕ, ∀ M j, M₀ ≤ M → j₀ ≤ j →
          ∀ {a aE : H.E}, (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
          (∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc b B) →
          Graph E.operator a aE →
          Graph G.operator a (A M (j+1) a) ∧ Graph G.operator aE (A M (j+1) aE) ∧
          Graph Gt.operator a (((-c.hbar⁻¹ : ℝ) : ℂ) • A M (j+1) a) ∧
          Graph Gt.operator aE (((-c.hbar⁻¹ : ℝ) : ℂ) • A M (j+1) aE) := by
  intro r ℓ D E hI hCover
  obtain ⟨U, hU, W, V, G, hW, _, _, hPhase, _, hV, _, hGraph⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd J hJ I cap F hF hCap
      hC₁ hC₂ i hI hCover
  obtain ⟨Gt, hStone, hSigned⟩ := rareReturn_physicalColour_signedStone c G V hPhase
  refine ⟨U, hU, W, V, G, Gt, hW, hV, hPhase, hStone, ?_⟩
  intro b B hb
  have hK : 0 < 2*C₁+1 := by linarith [c.quantum]
  obtain ⟨M₀, j₀, hFix⟩ := rareReturn_closingSingle_colourWindows S c d J i (B := B) hb hK
  refine ⟨M₀, j₀, ?_⟩
  intro M j hM hj a aE ha hAnn haE
  obtain ⟨hQa, hQaE, hPa, hPaE⟩ := hFix M j hM hj ha hAnn haE
  have hg := hGraph M j a hQa hPa
  have hgE := hGraph M j aE hQaE hPaE
  exact ⟨hg, hgE, hSigned _ _ hg, hSigned _ _ hgE⟩

private theorem closingScalarVertex_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    (z : Space3 × Space3) (i j : Axis) :
    rareReturn_scalarSplitVertex c (s • z) i j =
      (Real.sqrt s : ℂ) * rareReturn_scalarSplitVertex c z i j := by
  let W := ‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖
  have hS : ‖(s • z).1‖ + ‖(s • z).2‖ + ‖(s • z).1 + (s • z).2‖ = s * W := by
    simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul, Real.norm_of_nonneg hs.le, W]
    ring
  dsimp only [rareReturn_scalarSplitVertex]
  rw [rarePairPrefactor_scale c hs z i j, hS]
  simp only [Real.sqrt_eq_rpow, Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul,
    Real.norm_of_nonneg hs.le, ← mul_sub, mul_div_mul_left _ _ hs.ne']
  ring

/-- Before its real frame contraction the scalar-incident symbol in a
physical cube, including the shell factor, is exactly the signed dyad
primitive. This uses the same active stage, radial profile and ramp. -/
theorem rareReturn_closingSingle_physicalPlanePrimitive (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (z : Space3 × Space3) (hz : z.1 ≠ 0) (i j : Axis) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) *
      (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (s • wickVertexPlane z)) =
      rareReturn_gapDyadPrimitive c cut D n (fun _ _ => 1) z i j := by
  intro s ℓ
  have hs : 0 < s := cutDyad_pos _ _
  have hP : s • wickVertexPlane z = wickVertexPlane (s • z) := by
    simp only [wickVertexPlane, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add]
  have hsz : (s • z).1 ≠ 0 := smul_ne_zero hs.ne' hz
  rw [hP, relativeEntry_wickShell_physicalScalarIncident_plane c (s • z) i j hsz,
    closingScalarVertex_scale c hs]
  let v := rareTripleRadius (planeTriple z)
  let δ := rareSplitGap z
  have hNorm (p : Space3 × Space3) : ‖-p.1-p.2‖ = ‖p.1+p.2‖ := by
    rw [show -p.1-p.2 = -(p.1+p.2) by abel, norm_neg]
  have hRad (p : Space3 × Space3) :
      relativeEntry_wickShellShellRadius (wickVertexPlane p) = rareTripleRadius (planeTriple p) := by
    change √(‖p.1‖^2 + ‖p.2‖^2 + ‖p.1+p.2‖^2) =
      Real.sqrt (∑ i : Fin 3, ‖planeTriple p i‖ ^ 2)
    rw [Fin.sum_univ_three]
    change _ = √(‖p.1‖^2 + ‖p.2‖^2 + ‖-p.1-p.2‖^2)
    rw [hNorm]
  have hScaledRad : relativeEntry_wickShellShellRadius (wickVertexPlane (s • z)) = s * v := by
    rw [← hP]
    simp only [relativeEntry_wickShellShellRadius, Prod.smul_fst, Prod.smul_snd,
      norm_smul, Real.norm_of_nonneg hs.le, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    change s * relativeEntry_wickShellShellRadius (wickVertexPlane z) = s * v
    rw [hRad z]
  have hGap (p : Space3 × Space3) :
      relativeEntry_wickShellSignedGap c.hbar (wickVertexPlane p) = c.hbar * rareSplitGap p := rfl
  have hC : s * relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (wickVertexPlane (s • z)) =
      rareReturn_gapShell cut D n z / δ := by
    dsimp only [relativeEntry_wickShellGapCutoff, relativeEntry_wickShellScaledGap]
    rw [hScaledRad, hGap, rareSplitGap_smul hs.le]
    simp only [one_mul, wickVertexPlane, Prod.smul_fst, Prod.smul_snd, norm_smul, ← smul_add,
      Real.norm_of_nonneg hs.le, rareReturn_gapShell, rareGapFactor, hStage, ite_true, hR]
    change s * (D.rho (s*v) *
      ((c.hbar / (c.hbar * (s * δ))) * cut.mu (ℓ * (c.hbar * (s * δ)) / (c.hbar * (s * v)))) *
      (cut.mu (ℓ * (s * ‖z.1‖) / (s*v)) * cut.mu (ℓ * (s * ‖z.2‖) / (s*v)) *
        cut.mu (ℓ * (s * ‖z.1+z.2‖) / (s*v)))) =
      D.rho (s*v) * (cut.mu (ℓ*δ/v) * ∏ a, cut.mu (ℓ*‖planeTriple z a‖/v)) / δ
    have hRamp (w : ℝ) : ℓ * (s*w) / (s*v) = ℓ*w/v := by
      rw [mul_left_comm, mul_div_mul_left _ _ hs.ne']
    rw [show ℓ * (c.hbar * (s * δ)) / (c.hbar * (s * v)) = ℓ*δ/v by
      rw [mul_left_comm, mul_div_mul_left _ _ c.quantum.ne', hRamp]]
    simp only [hRamp, Fin.prod_univ_three]
    change _ = D.rho (s*v) * (cut.mu (ℓ*δ/v) * (cut.mu (ℓ*‖z.1‖/v) *
      cut.mu (ℓ*‖z.2‖/v) * cut.mu (ℓ*‖-z.1-z.2‖/v))) / δ
    rw [hNorm]
    by_cases hδ : δ = 0
    · simp [hδ]
    field_simp [hs.ne', hδ, c.quantum.ne']
  have hSqrt : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hs.le)
  rw [show ∀ a b : ℂ, (Real.sqrt s : ℂ) * a * (Complex.I * ((Real.sqrt s : ℂ) * b)) =
    ((Real.sqrt s : ℂ) * (Real.sqrt s : ℂ)) * a * (Complex.I * b) by intros; ring,
    hSqrt, ← Complex.ofReal_mul, hC]
  unfold rareReturn_gapDyadPrimitive
  rw [Complex.ofReal_div, Complex.ofReal_mul, div_eq_mul_inv]
  simp only [mul_one]
  change _ = (Complex.I * (c.hbar : ℂ) / ((c.hbar : ℂ) * (δ : ℂ))) * _ * _
  rw [show Complex.I * (c.hbar : ℂ) / ((c.hbar : ℂ) * (δ : ℂ)) = Complex.I / (δ : ℂ) by
    rw [mul_comm Complex.I, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr c.quantum.ne')]]
  ring

/-- For a scalar-incident dyad the primitive coefficient has the
normalization `i * hbar` times the unsigned opening coefficient. -/
theorem rareReturn_closingSingle_primitiveCoefficient (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (z : Space3 × Space3) (i j : Axis) :
    rareReturn_gapDyadPrimitive c cut D n (fun _ _ => 1) z i j =
      (Complex.I * (c.hbar : ℂ)) * rareReturn_gapMixedCoefficient c cut D n i j z := by
  have h := rareReturn_gapDyadPrimitive_opening c cut D n (fun _ _ => 1) z i j
  change _ = rareReturn_gapMixedCoefficient c cut D n i j z at h
  rw [← h, ← mul_assoc]
  have hh : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  rw [show Complex.I * (c.hbar : ℂ) * (-1 / (c.hbar : ℂ) * Complex.I) = 1 by
    field_simp [hh]
    simp, one_mul]

/-- A literal signed shell applied to a single is determined by its
matrix elements against projected two-particle tests. All other
occupation blocks vanish using the original count-cut construction. -/
theorem rareReturn_closingSingle_projectedShell_of_pairMatrix {N : ℕ}
    (C : WickVertexCubeFamily N) (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (s ℓ : ℝ) (I : Finset (WickVertexShellCell N)) (S : Sectors H) (cap : ℕ)
    (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {a b : H.E} (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hb : ∀ n, n ≠ 2 → S.wave n b =ᵐ[volume] 0) :
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    (∀ u : H.E, ⟪countNumberSector S 2 u, M a⟫_ℂ = ⟪countNumberSector S 2 u, b⟫_ℂ) →
    M a = b := by
  intro M h2
  have ha' : countNumberSector S 1 a = a := rareReturn_ordered_physical_pure S 1 ha
  apply sub_eq_zero.mp
  apply wickVertexDyadic_numberSeparation S
  intro n
  rw [map_sub, sub_eq_zero]
  by_cases hn : n = 2
  · subst n
    apply ext_inner_left ℂ
    intro u
    simpa only [← ContinuousLinearMap.adjoint_inner_left (countNumberSector S 2),
      countNumberSector_adjoint] using h2 u
  · have hBlock : ¬∃ m : ℕ, (n = 2+m ∧ 1 = 1+m) ∨ (n = 1+m ∧ 1 = 2+m) := by
      rintro ⟨m, h | h⟩ <;> omega
    have hZero := DFunLike.congr_fun
      (wickVertexDyadic_projectedWindow_nonadjacent C c R ρ s ℓ I S cap F D wE wSq U hU hBlock) a
    change countNumberSector S n (M (countNumberSector S 1 a)) = 0 at hZero
    rw [ha'] at hZero
    rw [hZero]
    symm
    have hb' := rareReturn_ordered_physical_pure S 2 hb
    change rareReturn_orderedOccupation S n b = 0
    rw [← hb']
    exact orderedOccupation_orthogonal S hn b

private theorem closingSingle_activeCount (S : Sectors H) {B : Set Space3}
    (hB : MeasurableSet B) {a : H.E} (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    ((relativeEntry_countBandNumber B hB).spectral S).P (Iio (2 : ℝ)) a = a := by
  classical
  let N := relativeEntry_countBandNumber B hB
  change (N.spectral S).P (Iio (2 : ℝ)) a = a
  apply S.ext
  intro n
  have hEvent := N.spectral_event S (Iio (2 : ℝ)) measurableSet_Iio n a
  by_cases hn : n = 1
  · subst n
    filter_upwards [hEvent] with k hk
    rw [hk]
    have hCount : N.value 1 k ∈ Iio (2 : ℝ) := by
      change (∑ j : Fin 1, if k j ∈ B then (1 : ℝ) else 0) < 2
      rw [Fin.sum_univ_one]
      split <;> norm_num
    rw [ite_eq_left hCount]
  · filter_upwards [hEvent, ha n hn] with k hk hz
    simp only [hk, hz, Pi.zero_apply, ite_self]

/-- On the scalar single the literal shell uses only the value of the
selected count profile at zero. Its projected two-particle output equals
the energy compression of the spatially projected uncut contact. -/
theorem rareReturn_closingSingle_projectedShell_plane {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0) (hF₀ : F 0 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    ∃ L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave 2 x) (S.wave 1 y) p ∂relativeEntry_wickShellMeasure 0
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + star (K v u))) ∧
      ∀ {a : H.E}, (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
        countNumberSector S 2 (M a) =
          countNumberSector S 2 (Q (wickVertexDyadic_physicalSymmetry S L (Q a))) := by
  intro Q M
  let e := c.hbar/(24*s*ℓ)
  have he : 0 < e := div_pos c.quantum (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (D/e)
  have hk' : D < e*((k : ℝ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hk.trans_le (by linarith))
  let G (a : ℕ) : ℝ := if a ≤ k then 1 else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by unfold G; split <;> norm_num
  have hCapG (a : ℕ) (ha : k < a) : G a = 0 := ite_eq_right (not_le_of_gt ha)
  have hOne (a : ℕ) (ha : (a : ℝ) < (k : ℝ)) : G a = 1 :=
    ite_eq_left (Nat.cast_le.mp ha.le)
  obtain ⟨_, _, hRef⟩ := wickVertexDyadic_windowOperator C c R hρ hρ₀ hρ₁
  obtain ⟨V, _, hV, _⟩ := hRef hs hℓ I hI hCover S hD k G hG hCapG
    (div_le_div_of_nonneg_right hC₁ hs.le) (div_le_div_of_nonneg_right hC₂ (sq_nonneg s))
  have hEq (a : ℕ) (ha : (a : ℝ) < 1) : F a = G a := by
    have ha' : a < 1 := by exact_mod_cast ha
    have hz : a = 0 := by omega
    simpa [hz, G] using hF₀
  obtain ⟨hDefect, _, _, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap k
    F G hF hG hCap hCapG (threshold := 1) hEq D (C₁/s) (C₂/s^2) U V hU hV
  obtain ⟨L, hL, hBlock⟩ := wickVertexDyadic_projectedReferencePlane C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S 0 k G hG hCapG (k : ℝ) hOne hC₁ hC₂ D hk' V hV
  refine ⟨L, hL, ?_⟩
  intro a ha
  have ha' : countNumberSector S 1 a = a := rareReturn_ordered_physical_pure S 1 ha
  let B := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have hB : MeasurableSet B := measurableSet_Icc.preimage continuous_norm.measurable
  have hP := closingSingle_activeCount S hB ha
  have hDefectA := DFunLike.congr_fun hDefect a
  simp only [ContinuousLinearMap.comp_apply, one_add_one_eq_two] at hDefectA
  change (M - wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (V + V.adjoint))
    (((relativeEntry_countBandNumber B hB).spectral S).P (Iio (2 : ℝ)) a) = 0 at hDefectA
  rw [hP, sub_apply, sub_eq_zero] at hDefectA
  rw [hDefectA]
  have h := DFunLike.congr_fun (hBlock 2 1 (Or.inl ⟨rfl, rfl⟩)) a
  simp only [ContinuousLinearMap.comp_apply, ha'] at h
  exact h

open QG.Canonical.PolygonView (cross)
open QG.Boson.TensorTests (screenCoordinate)
open private frameProperties unit_norm from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPolarization
open private plane kronecker momentumSquare tensorCoeff from QG.Boson.TensorTests.Screen

/-- The two literal framed tensor polarizations resolve the Cartesian
screen projection on each nondegenerate plane leg. -/
theorem rareReturn_closingSingle_frameResolution (w k : Space3) (hk : k ≠ 0)
    (hw : wickVertexFramePole w k ≠ 0) (x y i j : Axis) :
    (∑ b : Bool, (wickVertexFrameEntry w b (x,y) k : ℂ) *
      (wickVertexFrameEntry w b (i,j) k : ℂ)) = screenCoordinate (tt x y) k (tt i j) := by
  let u := QG.Canonical.PolygonView.unit (wickVertexFramePole w k)
  let v := cross (QG.Canonical.PolygonView.unit k) u
  let e : Axis → Space3 := ![u,v,QG.Canonical.PolygonView.unit k]
  obtain ⟨hu, hv, huv, hku, hkv⟩ := frameProperties (w := w) hk hw
  change ‖u‖^2 = 1 at hu
  change ‖v‖^2 = 1 at hv
  change ⟪u,v⟫_ℝ = 0 at huv
  change ⟪k,u⟫_ℝ = 0 at hku
  change ⟪k,v⟫_ℝ = 0 at hkv
  have hnu : ⟪QG.Canonical.PolygonView.unit k,u⟫_ℝ = 0 := by rw [QG.Canonical.PolygonView.unit, real_inner_smul_left, hku, mul_zero]
  have hnv : ⟪QG.Canonical.PolygonView.unit k,v⟫_ℝ = 0 := by rw [QG.Canonical.PolygonView.unit, real_inner_smul_left, hkv, mul_zero]
  have huv' : ⟪v,u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  have hnu' : ⟪u,QG.Canonical.PolygonView.unit k⟫_ℝ = 0 := (real_inner_comm _ _).trans hnu
  have hnv' : ⟪v,QG.Canonical.PolygonView.unit k⟫_ℝ = 0 := (real_inner_comm _ _).trans hnv
  have hE : Orthonormal ℝ e := by
    apply orthonormal_iff_ite.mpr
    intro a b
    fin_cases a <;> fin_cases b
    all_goals norm_num [e, real_inner_self_eq_norm_sq, unit_norm hk, hu, hv, huv, hnu, hnv,
      huv', hnu', hnv']
  have hd : Fintype.card Axis = Module.finrank ℝ Space3 := by
    simp [ScalarModel.Space3]
  let B := basisOfOrthonormalOfCardEqFinrank hE hd
  have hB : Orthonormal ℝ B := by simpa only [B, coe_basisOfOrthonormalOfCardEqFinrank] using hE
  let T := B.toOrthonormalBasis hB
  have hT (a : Axis) : T a = e a := by
    simp [T, B]
  have hPlane (a b : Axis) : plane k a b = u a * u b + v a * v b := by
    let A := EuclideanSpace.basisFun Axis ℝ
    have h := T.sum_inner_mul_inner (A a) (A b)
    simp only [hT, A, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun Axis ℝ).orthonormal] at h
    rw [Fin.sum_univ_three] at h
    change u a * u b + v a * v b + QG.Canonical.PolygonView.unit k a * QG.Canonical.PolygonView.unit k b = _ at h
    have hUnit : QG.Canonical.PolygonView.unit k a * QG.Canonical.PolygonView.unit k b = k b * (k a / momentumSquare k) := by
      simp only [QG.Canonical.PolygonView.unit, PiLp.smul_apply, smul_eq_mul, momentumSquare,
        ← EuclideanSpace.real_norm_sq_eq, div_eq_mul_inv]
      ring
    rwa [hUnit, ← eq_sub_iff_add_eq, ← kronecker, ← plane, eq_comm] at h
  simp only [tt, screenCoordinate, ite_eq_right hk, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [Fintype.sum_bool]
  simp only [wickVertexFrameEntry, Bool.false_eq_true, ite_false, ite_true]
  change (u x*v y + v x*u y)/Real.sqrt 2 * ((u i*v j + v i*u j)/Real.sqrt 2) +
    ((u x*u y - v x*v y)/Real.sqrt 2) * ((u i*u j - v i*v j)/Real.sqrt 2) = _
  simp only [tensorCoeff, hPlane, ← mul_div_mul_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring


open scoped Classical ComplexConjugate
open Boson.Removal
open private wickVertexFramePole_scale from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexFrame
open private wickVertexCubeMode_core from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode
open private wickVertexCubeKernelSpin wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel

private abbrev owningFrame {N : ℕ} (C : WickVertexCubeFamily N)
    (v : WickVertexShellCell N) (k : Space3) (b : Option Bool) (a : Component) : ℂ :=
  wickVertexCubePatchFibre (C.patch v.2) b (((2 : ℝ)^v.1)⁻¹ • k) a

/-- An occupied half-open cell is in the unit part of its template bump.
The actual patch sum is therefore the physical screen on that cell. -/
theorem rareReturn_closingSingle_owningFrameResolution {N : ℕ} (C : WickVertexCubeFamily N)
    (v : WickVertexShellCell N) (k : Space3) (hk : k ∈ v.region) (a x : Component) :
    (∑ b : Option Bool, owningFrame C v k b a * owningFrame C v k b x) =
      screenCoordinate a k x := by
  let s : ℝ := (2 : ℝ)^v.1
  let P := C.patch v.2
  have hs : 0 < s := by dsimp [s]; positivity
  have hc := C.core v.2 (wickVertexCubeMode_core hs hk)
  have hIn : s⁻¹ • k ∈ Metric.closedBall P.center P.bump.rIn := Metric.ball_subset_closedBall hc
  have hOut := Metric.closedBall_subset_closedBall P.bump.rIn_lt_rOut.le hIn
  obtain ⟨hkn, hpn⟩ := P.transverse _ hOut
  have hScale : s • (s⁻¹ • k) = k := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkn
  have hp : wickVertexFramePole P.pole k ≠ 0 := by
    rw [← hScale]
    rw [wickVertexFramePole_scale P.pole _ hs]
    exact hpn
  have hBump : P.bump (s⁻¹ • k) = 1 := P.bump.one_of_mem_closedBall hIn
  have hEntry (b : Bool) (ij : Axis × Axis) :
      (C.patch v.2).entry (some (b,ij)) (((2 : ℝ)^v.1)⁻¹ • k) = wickVertexFrameEntry P.pole b ij k := by
    simpa only [hScale] using P.entry_eq_on_core (some (b,ij)) hIn hs
  have hScalar : (C.patch v.2).entry none (((2 : ℝ)^v.1)⁻¹ • k) = 1 := by
    change P.entry none (s⁻¹ • k) = 1
    simp only [WickVertexFramePatch.entry, hBump, mul_one]
  rcases a with ⟨a₁,a₂⟩ | a <;> rcases x with ⟨x₁,x₂⟩ | x
  · simpa only [Fintype.sum_option, owningFrame, wickVertexCubePatchFibre, Sum.elim_inl,
      hEntry, zero_mul, zero_add, add_zero, tt, Fintype.sum_bool] using
        rareReturn_closingSingle_frameResolution P.pole k hk0 hp a₁ a₂ x₁ x₂
  · simp [Fintype.sum_option, owningFrame, wickVertexCubePatchFibre, screenCoordinate]
  · simp [Fintype.sum_option, owningFrame, wickVertexCubePatchFibre, screenCoordinate]
  · simp [Fintype.sum_option, owningFrame, wickVertexCubePatchFibre, screenCoordinate, hScalar]

/-- The component contractions in the owning cube sum can be taken
one leg at a time. The identity retains the incident spin sum. -/
private theorem contact_frame_sum {N m : ℕ} (C : WickVertexCubeFamily N)
    (z : Fin 3 → WickVertexShellCell N) (p : RegularWickShellCoordinates m)
    (hOwn : ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ (z j).region)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ)
    {I : Finset (WickVertexShellCell N)} (t : Fin 3 → I)
    (ht : ∀ j, (t j).val = z j) (u : Sector (2+m)) (v : Sector (1+m)) :
    let q := wickVertexContactMomenta p
    (∑ b : Fin 3 → Option Bool, ∑ a : Fin 3 → Component,
      wickVertexShellBlockKernel C c R ρ ℓ s (t,b,a) u v p) =
      ∑ a : Fin 3 → Component, ∑ d : Spins 1,
        ((relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (s • q) : ℝ) : ℂ) *
        (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q)) *
        ((∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (wickVertexCubeKernelSpin d p j)) *
          wickVertexCubeKernelWave u v d p) := by
  intro q
  let r (j : Fin 3) := (t j).val.1
  let i (j : Fin 3) := (t j).val.2
  let w (j : Fin 3) : ℝ := (2 : ℝ)^r j * (1 / (N : ℝ))
  let f (j : Fin 3) (b : Option Bool) (a : Component) :=
    owningFrame C (z j) (wickVertexMomenta q j) b a
  let K (a : Fin 3 → Component) :=
    ((relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (s • q) : ℝ) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q))
  have hPos (j : Fin 3) : 0 < w j := by
    have hn : 0 < (N : ℝ) := by exact_mod_cast C.positive
    dsimp [w]
    positivity
  have hCube (j : Fin 3) : wickVertexMomenta q j ∈ wickVertexHalfOpenCube (w j) (i j).val := by
    simpa only [w, r, i, ht, WickVertexShellCell.region] using hOwn j
  have hFrame (j : Fin 3) (b : Option Bool) (a : Component) :
      (wickVertexCubePatchFibre (C.patch (i j)) b
        (((2 : ℝ)^r j)⁻¹ • wickVertexMomenta q j) a).re = (f j b a).re := by
    simp only [r, i, ht, f]
  have hReal (j : Fin 3) (b : Option Bool) (a : Component) :
      ((f j b a).re : ℂ) = f j b a := by
    cases b <;> cases a <;>
      simp [f, owningFrame, wickVertexCubePatchFibre]
  have hWeight (b : Fin 3 → Option Bool) (d : Spins 1) :
      wickVertexCubeContactWeight (fun j => C.patch (i j))
        (fun j => (2 : ℝ)^r j) (fun _ => 1 / (N : ℝ)) (fun j => (i j).val)
        b (wickVertexCubeKernelSpin d) (wickVertexCubeKernelWave u v d) p =
        (∏ j, f j (b j) (wickVertexCubeKernelSpin d p j)) *
          wickVertexCubeKernelWave u v d p := by
    unfold wickVertexCubeContactWeight
    rw [ite_eq_left hCube]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [r, i, ht, f, owningFrame, q]
  have hBlock (b : Fin 3 → Option Bool) (a : Fin 3 → Component) :
      wickVertexShellBlockKernel C c R ρ ℓ s (t,b,a) u v p =
        K a * (∏ j, f j (b j) (a j)) *
          (∑ d : Spins 1, (∏ j, f j (b j) (wickVertexCubeKernelSpin d p j)) *
            wickVertexCubeKernelWave u v d p) := by
    change wickVertexPlateauPhysicalSymbol c (a 0) (a 1) (a 2) R ρ ℓ s r i
      (wickVertexShellFrameMultiplier C i b a) (wickVertexCubeUnitCoordinates w (fun j => (i j).val) q) *
      wickVertexCubeKernelWeight C r i b u v p = _
    have hG : (wickVertexPlateauPhysicalSymbol c (a 0) (a 1) (a 2) R ρ ℓ s r i
      (wickVertexShellFrameMultiplier C i b a) (wickVertexCubeUnitCoordinates w (fun j => (i j).val) q)) =
      K a * (∏ j, f j (b j) (a j)) := by
      unfold wickVertexPlateauPhysicalSymbol relativeEntry_wickShell_physicalGapSymbol
      simp only [Function.comp_apply, relativeEntry_wickShell_unitGapSymbol]
      rw [wickVertexCubeChart_inverse hPos, wickVertexShellFrameMultiplier_physical]
      simp only [Complex.real_smul, Complex.ofReal_prod, hFrame, hReal, K]
      ring
    rw [hG]
    unfold wickVertexCubeKernelWeight
    simp only [hWeight]
  simp only [hBlock, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  let y := wickVertexCubeKernelWave u v d p
  let x j := wickVertexCubeKernelSpin d p j
  let A (b : Fin 3 → Option Bool) := ∏ j, f j (b j) (a j)
  let B (b : Fin 3 → Option Bool) := ∏ j, f j (b j) (x j)
  have hA : (∑ b, A b * B b) =
      ∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (x j) := by
    simp only [A, B, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ j, ∑ b : Option Bool, f j b (a j) * f j b (x j) :=
        (Fintype.prod_sum (κ := fun _ : Fin 3 => Option Bool)
          (fun j b => f j b (a j) * f j b (x j))).symm
      _ = _ := Finset.prod_congr rfl fun j _ =>
        rareReturn_closingSingle_owningFrameResolution C (z j) _ (hOwn j) _ _
  change (∑ b, K a * A b * (B b * y)) =
    K a * ((∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (x j)) * y)
  rw [← hA, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring


/-- The unframed Cartesian integrand on the original spectator, momentum
and spin measure. The cutoff already confines all three physical legs. -/
private def cartesianShellContact {m : ℕ}
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ)
    (u : Sector (2+m)) (v : Sector (1+m)) (p : RegularWickShellCoordinates m) : ℂ :=
  let q := wickVertexContactMomenta p
  ∑ a : Fin 3 → Component, ∑ d : Spins 1,
    ((relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (s • q) : ℝ) : ℂ) *
    (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q)) *
    ((∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (wickVertexCubeKernelSpin d p j)) *
      wickVertexCubeKernelWave u v d p)

private theorem cartesianShellContact_supported
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (q : WickVertexMomenta)
    (hCut : relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (s • q) ≠ 0) :
    ∀ j, wickVertexMomenta q j ∈ wickVertexPhysicalShell s ℓ := by
  intro j
  have h := wickVertexPlateau_cutoff_annulus R ρ hρ₀ hρ₁ hℓ zero_lt_one hCut j
  have hsLeg : wickVertexMomenta (s • q) j = s • wickVertexMomenta q j := by
    fin_cases j <;> rfl
  rw [hsLeg, norm_smul, Real.norm_of_nonneg hs.le] at h
  change ‖wickVertexMomenta q j‖ ∈ Icc (1 / (4 * s * ℓ)) s⁻¹
  refine ⟨?_, ?_⟩
  · have hl : 1 / (4 * ℓ) ≤ s * ‖wickVertexMomenta q j‖ := by simpa using h.1
    convert (div_le_iff₀ hs).2 (mul_comm s _ ▸ hl) using 1
    field_simp [hs.ne', hℓ.ne']
  · rw [← one_div, le_div_iff₀ hs, mul_comm]
    simpa using h.2

/-- Removing the frame is exact almost everywhere on the full physical
contact measure, with the original cutoff and no choice of cube remaining. -/
theorem rareReturn_framedShell_cartesianContact {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (I : Finset (WickVertexShellCell N))
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region) (u : Sector (2+m)) (v : Sector (1+m)) :
    wickVertexShellFramedKernel C c R ρ ℓ s I u v =ᵐ[relativeEntry_wickShellMeasure m]
      cartesianShellContact c R ρ ℓ s u v := by
  filter_upwards [wickVertexShellContactCover I hCover m] with p hp
  by_cases h : ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ
  · have hOwn := (hp h).exists
    unfold wickVertexShellFramedKernel
    rw [ite_eq_left h, dite_eq_left hOwn]
    exact contact_frame_sum C (fun j => (hOwn.choose j).val) p hOwn.choose_spec
      c R ρ ℓ s hOwn.choose (fun _ => rfl) u v
  · have hCut : relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1
        (s • wickVertexContactMomenta p) = 0 := by
      by_contra hn
      exact h (cartesianShellContact_supported c R ρ hρ₀ hρ₁ hℓ hs _ hn)
    simp [wickVertexShellFramedKernel, h, cartesianShellContact, hCut]


open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

/-- Matrix of the actual spatial projection. The arguments of the contact
form are rotated by the inverse action, then combined using the literal
scalar sign and momentum-reversing conjugation of the carrier. -/
private theorem physicalSymmetry_matrix (S : Sectors H) (L : Op H)
    (P : H.E → H.E → ℂ) (hP : ∀ u v, ⟪u, L v⟫_ℂ = P u v) (u v : H.E) :
    let A (x y : H.E) := ∫ g : Rotation, P ((wickVertexDyadic_physicalRotation S g).symm x)
      ((wickVertexDyadic_physicalRotation S g).symm y) ∂rotationHaar
    let B (x y : H.E) := (A x y + A (S.sign x) (S.sign y)) / 2
    ⟪u, wickVertexDyadic_physicalSymmetry S L v⟫_ℂ =
      (B u v - star (B (S.mate u) (S.mate v))) / 2 := by
  intro A B
  let V := wickVertexDyadic_physicalRotation S
  let hV := wickVertexDyadic_physicalRotation_continuous S
  let hInv := wickVertexDyadic_physicalRotation_inv_continuous S
  let T := wickVertexDyadic_rotationAverage V hV hInv L
  let Tₛ : H.E → H.E := fun y => (2⁻¹ : ℂ) • (T y + S.sign (T (S.sign y)))
  have hA (x y : H.E) : ⟪x, T y⟫_ℂ = A x y := by
    have hIntegral :
        ⟪x, T y⟫_ℂ = ∫ g, ⟪x, wickVertexDyadic_rotationOrbit V L y g⟫_ℂ ∂rotationHaar :=
      (((innerSL ℂ x).restrictScalars ℝ).integral_comp_comm
        (wickVertexDyadic_rotation_integrable V hV hInv L y)).symm
    rw [hIntegral]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    change ⟪x, V g (L ((V g).symm y))⟫_ℂ = P ((V g).symm x) ((V g).symm y)
    calc
      _ = ⟪(V g).symm x, L ((V g).symm y)⟫_ℂ := by
        simpa only [(V g).apply_symm_apply] using
          (V g).inner_map_map ((V g).symm x) (L ((V g).symm y))
      _ = _ := hP _ _
  have hB (x y : H.E) : ⟪x, Tₛ y⟫_ℂ = B x y := by
    have hSign : ⟪x, S.sign (T (S.sign y))⟫_ℂ = ⟪S.sign x, T (S.sign y)⟫_ℂ := by
      rw [← S.sign.inner_map_map (S.sign x) (T (S.sign y)), S.sign_sq]
    simp only [Tₛ, inner_smul_right, inner_add_right, hSign, hA, B]
    ring
  have hMate : ⟪u, S.mate (Tₛ (S.mate v))⟫_ℂ = star ⟪S.mate u, Tₛ (S.mate v)⟫_ℂ := by
    have h := S.anti (S.mate u) (Tₛ (S.mate v))
    rw [S.mate_sq u] at h
    exact h
  change ⟪u, (2⁻¹ : ℂ) • (Tₛ v - S.mate (Tₛ (S.mate v)))⟫_ℂ = _
  rw [inner_smul_right, inner_sub_right, hMate, hB, hB]
  ring

set_option maxHeartbeats 1400000 in
/-- Exact matrix element of the literal projected shell on a closing
single. The Cartesian contact uses the original product and counting
measure. The energy compression and all three spatial symmetries are
evaluated on the same input and test vectors. -/
theorem rareReturn_closingSingle_projectedShell_matrix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0) (hF₀ : F 0 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (a u : H.E) (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    let K (x y : H.E) := ∫ p, cartesianShellContact c R ρ ℓ s
      (S.wave 2 x) (S.wave 1 y) p ∂relativeEntry_wickShellMeasure 0
    let P (x y : H.E) := (Real.sqrt s : ℂ) * (K x y + star (K y x))
    let A (x y : H.E) := ∫ g : Rotation, P ((wickVertexDyadic_physicalRotation S g).symm x)
      ((wickVertexDyadic_physicalRotation S g).symm y) ∂rotationHaar
    let B (x y : H.E) := (A x y + A (S.sign x) (S.sign y)) / 2
    let x := Q (countNumberSector S 2 u)
    let y := Q a
    ⟪countNumberSector S 2 u, M a⟫_ℂ = (B x y - star (B (S.mate x) (S.mate y))) / 2 := by
  intro Q M K P A B x y
  obtain ⟨L,hL,hEval⟩ := rareReturn_closingSingle_projectedShell_plane C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S cap F hF hCap hF₀ hC₁ hC₂ hD U hU
  have hP (u v : H.E) : ⟪u, L v⟫_ℂ = P u v := by
    have hK (x y : H.E) :
        (∫ p : RegularWickShellCoordinates 0, wickVertexShellFramedKernel (m := 0) C c R ρ ℓ s I
          (S.wave 2 x) (S.wave 1 y) p ∂relativeEntry_wickShellMeasure 0) = K x y :=
      integral_congr_ae (rareReturn_framedShell_cartesianContact (m := 0) C c R ρ hρ₀ hρ₁
        (by linarith : 0 < ℓ) hs I hCover (S.wave 2 x) (S.wave 1 y))
    simpa only [hK] using hL u v
  have hQ : Q.adjoint = Q := (S.fock c.hbar).energy.symm (Iic D) measurableSet_Iic
  let P₂ := countNumberSector S 2
  have hMove (u v : H.E) : ⟪P₂ u,v⟫_ℂ = ⟪u,P₂ v⟫_ℂ := by
    simpa only [P₂, countNumberSector_adjoint] using P₂.adjoint_inner_left v u
  calc
    _ = ⟪u, P₂ (M a)⟫_ℂ := hMove u (M a)
    _ = ⟪u, P₂ (Q (wickVertexDyadic_physicalSymmetry S L y))⟫_ℂ :=
      congrArg (fun z : H.E => ⟪u,z⟫_ℂ) (hEval ha)
    _ = ⟪x, wickVertexDyadic_physicalSymmetry S L y⟫_ℂ := by
      rw [← hMove, ← Q.adjoint_inner_left, hQ]
    _ = _ := physicalSymmetry_matrix S L P hP x y


open private screenCoordinate_conj screenCoordinate_symmetric from
  QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private physicalMixedCoefficient_screen from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening

/-- For a scalar incident spin, the full Cartesian projection of the
scaled plane coefficient is the tensor-first opening coefficient with
the phase fixed by the physical graph. The swapped daughter belongs to
the Bose symmetrization at the matrix-element level. -/
theorem rareReturn_closingSingle_cartesianPlane_coefficient
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (z : Space3 × Space3) (hz : z.1 ≠ 0) (x y : Component) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    let q := wickVertexPlane z
    (∑ a : Fin 3 → Component,
      ((Real.sqrt s : ℂ) *
        (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • q) : ℂ) *
        (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q))) *
      (∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (![x,y,sc] j))) =
      match x, y with
      | .inl (i,j), .inr _ => (Complex.I * (c.hbar : ℂ)) * rareReturn_gapMixedCoefficient c cut D n i j z
      | _, _ => 0 := by
  intro s ℓ q
  let W (a : Component) : ℂ := match a with
    | .inl (i,j) => (Complex.I * (c.hbar : ℂ)) * rareReturn_gapMixedCoefficient c cut D n i j z
    | .inr _ => 0
  let K (a b d : Component) : ℂ :=
      (Real.sqrt s : ℂ) *
      (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • q) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c a b d (s • q))
  have hW : Screen z.1 W := by
    convert screen_smul (Complex.I * (c.hbar : ℂ))
      (physicalMixedCoefficient_screen c cut D n z) using 1
    funext a
    cases a <;> simp [W]
  have hEntry (a b d : Component) :
      K a b d * screenCoordinate d (wickVertexMomenta q 2) sc =
        if b = sc then if d = sc then W a else 0 else 0 := by
    rcases d with d | ⟨⟩
    · simp [screenCoordinate, sc]
    · change K a b sc * screenCoordinate sc _ sc =
        if b = sc then if sc = sc then W a else 0 else 0
      simp only [screenCoordinate, sc, mul_one]
      rcases b with b | ⟨⟩
      · simp [K, relativeEntry_wickShell_physicalVertex, relativeEntry_wickShell_vertex,
          wickVertexPhysicalNumerator]
      · rcases a with ⟨i,j⟩ | ⟨⟩
        · exact (rareReturn_closingSingle_physicalPlanePrimitive c cut D n R hR hStage z hz i j).trans
            (rareReturn_closingSingle_primitiveCoefficient c cut D n z i j)
        · simp [K, W, relativeEntry_wickShell_physicalVertex, relativeEntry_wickShell_vertex,
            wickVertexPhysicalNumerator]
  let e : (Fin 3 → Component) ≃ Component × Component × Component :=
    { toFun := fun a => (a 0, a 1, a 2)
      invFun := fun a => ![a.1, a.2.1, a.2.2]
      left_inv := by intro a; funext j; fin_cases j <;> rfl
      right_inv := by intro a; rfl }
  let T (a b d : Component) : ℂ :=
      (K a b d * screenCoordinate d (wickVertexMomenta q 2) sc) *
        (screenCoordinate a z.1 x * screenCoordinate b z.2 y)
  have hSum : (∑ a : Fin 3 → Component,
        K (a 0) (a 1) (a 2) *
        (∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (![x,y,sc] j))) =
      ∑ a : Component × Component × Component, T a.1 a.2.1 a.2.2 := by
    apply Fintype.sum_equiv e
    intro a
    rw [Fin.prod_univ_three]
    change K (a 0) (a 1) (a 2) *
        (screenCoordinate (a 0) z.1 x * screenCoordinate (a 1) z.2 y *
          screenCoordinate (a 2) (wickVertexMomenta q 2) sc) =
      (K (a 0) (a 1) (a 2) * screenCoordinate (a 2) (wickVertexMomenta q 2) sc) *
        (screenCoordinate (a 0) z.1 x * screenCoordinate (a 1) z.2 y)
    ring
  change _ = _
  rw [hSum]
  simp only [Fintype.sum_prod_type, T, hEntry, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hProjected : (∑ a : Component, W a * screenCoordinate a z.1 x) = W x := by
    simpa only [screenCoordinate_conj, screenCoordinate_symmetric, mul_comm] using
      QG.Boson.TensorTests.screenCoordinate_pair hz hW x
  have hFactor : (∑ a : Component, W a * (screenCoordinate a z.1 x * screenCoordinate sc z.2 y)) =
      W x * screenCoordinate sc z.2 y := by
    simp only [← mul_assoc, ← Finset.sum_mul, hProjected]
  rw [hFactor]
  cases x <;> cases y <;> simp [W, screenCoordinate, sc]

end QG.Scalar.Fields
