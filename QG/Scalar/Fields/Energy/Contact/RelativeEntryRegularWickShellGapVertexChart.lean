import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapScreen
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapCutVertex

/-! The independent momentum chart for the one-to-two amplitude. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 1024

open private wickShell_eachLeg_le_one from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapNative

abbrev WickVertexMomenta := WickShellMomenta Space3

/-- Position, radial frequency, and Cartesian screen matrix of one leg. -/
abbrev WickVertexLeg := Space3 × ℝ × (Component → Component → ℂ)

abbrev WickVertexData := Fin 3 → WickVertexLeg

def wickVertexPerimeter (a : WickVertexData) : ℝ := ∑ j, (a j).2.1

def wickVertexGap (a : WickVertexData) : ℝ := (a 0).2.1 + (a 1).2.1 - (a 2).2.1

def wickVertexMomenta (q : WickVertexMomenta) : Shell 3 := ![q.1, q.2.1, q.2.2]

private theorem wickVertexMomenta_add (q y : WickVertexMomenta) :
    wickVertexMomenta (q + y) = wickVertexMomenta q + wickVertexMomenta y := by
  ext j
  fin_cases j <;> rfl

private theorem wickVertexMomenta_smul (s : ℝ) (q : WickVertexMomenta) :
    wickVertexMomenta (s • q) = s • wickVertexMomenta q := by
  ext j
  fin_cases j <;> rfl

private def wickVertexScreen (k : Space3) : Component → Component → ℂ :=
  fun a b => screenCoordinate a k b

private def wickVertexInput (q : WickVertexMomenta) : WickVertexData :=
  fun j => (wickVertexMomenta q j, ‖wickVertexMomenta q j‖, wickVertexScreen (wickVertexMomenta q j))

private def wickVertexWeight (k : Space3) : ℝ := ‖k‖ ^ (-(1 / 2) : ℝ)

/-- The three one-particle normalizations with the designated screen
and momentum factors of the cubic numerator. -/
def relativeEntry_wickShell_vertex (G : WickVertexData → ℂ) (q : WickVertexMomenta) : ℂ :=
  (∏ j, wickVertexWeight (wickVertexMomenta q j)) • G (wickVertexInput q)

private abbrev VertexParameters := (Fin 3 → ℝ) × (Fin 3 → ℝ) × Shell 3
private abbrev VertexChart := VertexParameters × WickVertexMomenta

private def vertexChartLeg (w : VertexChart) (j : Fin 3) : Space3 :=
  w.1.2.2 j + w.1.2.1 j • wickVertexMomenta w.2 j

private def vertexChartInput (w : VertexChart) : WickVertexData :=
  fun j =>
    let k := vertexChartLeg w j
    let a := w.1.1 j
    (a • k, a * ‖k‖, wickVertexScreen k)

private def vertexChartFormula (G : WickVertexData → ℂ) (w : VertexChart) : ℂ :=
  (∏ j, wickVertexWeight (vertexChartLeg w j)) • G (vertexChartInput w)

private theorem wickVertexMomenta_smooth (j : Fin 3) :
    ContDiff ℝ ∞ (fun q : WickVertexMomenta => wickVertexMomenta q j) := by
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd

private theorem vertexChartLeg_smooth (j : Fin 3) : ContDiff ℝ ∞ (fun w => vertexChartLeg w j) := by
  unfold vertexChartLeg
  have h₁ : ContDiff ℝ ∞ (fun w : VertexChart => w.1.2.2 j) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun w : VertexChart => w.1.2.1 j) := by fun_prop
  exact h₁.add (h₂.smul ((wickVertexMomenta_smooth j).comp contDiff_snd))

private theorem wickVertexScreen_smooth {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ wickVertexScreen k :=
  contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_screenCoordinate a b hk

private theorem wickVertexWeight_smooth {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ wickVertexWeight k :=
  (contDiffAt_id.norm ℝ hk).rpow_const_of_ne (norm_ne_zero_iff.mpr hk)

private theorem vertexChartFormula_smooth {G : WickVertexData → ℂ}
    (hG : ∀ a, 0 < wickVertexPerimeter a → ContDiffAt ℝ ∞ G a)
    (w : VertexChart) (hk : ∀ j, vertexChartLeg w j ≠ 0)
    (hS : 0 < wickVertexPerimeter (vertexChartInput w)) :
    ContDiffAt ℝ ∞ (vertexChartFormula G) w := by
  have hData : ContDiffAt ℝ ∞ vertexChartInput w := by
    apply contDiffAt_pi.mpr
    intro j
    have hr : ContDiffAt ℝ ∞ (fun z : VertexChart => z.1.1 j) w := by fun_prop
    have hLoc := (vertexChartLeg_smooth j).contDiffAt (x := w)
    exact (hr.smul hLoc).prodMk
      ((hr.mul (hLoc.norm ℝ (hk j))).prodMk ((wickVertexScreen_smooth (hk j)).comp w (g := wickVertexScreen) hLoc))
  have hWeight (j : Fin 3) : ContDiffAt ℝ ∞ (fun z => wickVertexWeight (vertexChartLeg z j)) w :=
    (wickVertexWeight_smooth (hk j)).comp w (g := wickVertexWeight) (vertexChartLeg_smooth j).contDiffAt
  have hWt : ContDiffAt ℝ ∞ (fun z => ∏ j, wickVertexWeight (vertexChartLeg z j)) w :=
    contDiffAt_prod (t := Finset.univ) fun j _ => hWeight j
  have hComp := (hG _ hS).comp w hData
  exact hWt.smul hComp

private def vertexChartBase : Set VertexChart :=
  Metric.closedBall 0 1 ∩ {w | (1/4 : ℝ) ≤ ∑ j, w.1.1 j} ∩
    {w | ∀ j, ‖w.1.2.2 j‖ = 1} ∩ {w | w.2 = 0}

private theorem vertexChartBase_compact : IsCompact vertexChartBase := by
  have hR : Continuous (fun w : VertexChart => ∑ j, w.1.1 j) :=
    continuous_finsetSum _ fun j _ => by fun_prop
  have hK (j : Fin 3) : Continuous (fun w : VertexChart => ‖w.1.2.2 j‖) := by fun_prop
  have hDir : IsClosed {w : VertexChart | ∀ j, ‖w.1.2.2 j‖ = 1} := by
    rw [show {w : VertexChart | ∀ j, ‖w.1.2.2 j‖ = 1} =
      ⋂ j : Fin 3, {w : VertexChart | ‖w.1.2.2 j‖ = 1} by ext w; simp]
    exact isClosed_iInter fun j => isClosed_eq (hK j) continuous_const
  exact (((isCompact_closedBall (0 : VertexChart) 1).inter_right
    (isClosed_le continuous_const hR)).inter_right hDir).inter_right
      (isClosed_eq continuous_snd continuous_const)

private theorem vertexChartFormula_smoothBase {G : WickVertexData → ℂ}
    (hG : ∀ a, 0 < wickVertexPerimeter a → ContDiffAt ℝ ∞ G a)
    (w : VertexChart) (hw : w ∈ vertexChartBase) :
    ContDiffAt ℝ ∞ (vertexChartFormula G) w := by
  have hzero : w.2 = 0 := hw.2
  have hunit (j : Fin 3) : ‖w.1.2.2 j‖ = 1 := hw.1.2 j
  have hrad : (1/4 : ℝ) ≤ ∑ j, w.1.1 j := hw.1.1.2
  have hZero (j : Fin 3) : wickVertexMomenta (0 : WickVertexMomenta) j = 0 := by
    fin_cases j <;> rfl
  have hLeg (j : Fin 3) : vertexChartLeg w j = w.1.2.2 j := by
    simp [vertexChartLeg, hzero, hZero j]
  apply vertexChartFormula_smooth hG w
  · intro j hj
    rw [hLeg] at hj
    have := hunit j
    simp [hj] at this
  · simp only [wickVertexPerimeter, vertexChartInput, hLeg, hunit, mul_one]
    linarith

private theorem vertexChartFormula_compactJets {G : WickVertexData → ℂ}
    (hG : ∀ a, 0 < wickVertexPerimeter a → ContDiffAt ℝ ∞ G a) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ w ∈ vertexChartBase,
      ‖iteratedFDeriv ℝ i (vertexChartFormula G) w‖ ≤ C :=
  relativeEntry_wickShell_compactJet_bound vertexChartBase_compact
    (vertexChartFormula_smoothBase hG) N

private theorem vertexCLMJet_le {f : VertexChart → ℂ}
    (L : WickVertexMomenta →L[ℝ] VertexChart) (i : ℕ)
    (hf : ContDiffAt ℝ ∞ f (0 : VertexChart)) :
    ‖iteratedFDeriv ℝ i (f ∘ L) 0‖ ≤ ‖iteratedFDeriv ℝ i f 0‖ * ‖L‖^i := by
  obtain ⟨s, hs, hz, hS⟩ := (hf.of_le (show (i : ℕ∞ω) ≤ ∞ by simp)).contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hS
  have hPre := hs.preimage L.continuous
  have hLz : (0 : WickVertexMomenta) ∈ L ⁻¹' s := by simpa
  have h := L.iteratedFDerivWithin_comp_right hS hs.uniqueDiffOn hPre.uniqueDiffOn hLz
    (i := i) le_rfl
  rw [iteratedFDerivWithin_of_isOpen i hPre hLz, iteratedFDerivWithin_of_isOpen i hs hLz] at h
  rw [h, map_zero]
  simpa only [Finset.prod_const, Finset.card_fin] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f 0) (fun _ => L)

/-- A positive-perimeter numerator with the three prescribed amplitude
factors has Cartesian jets on the literal active support. The constant
is independent of the leg cutoff and the shell stage. -/
theorem relativeEntry_wickShell_vertexJet_bound {G : WickVertexData → ℂ}
    (hG : ∀ a, 0 < wickVertexPerimeter a → ContDiffAt ℝ ∞ G a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ q, WickShellActive ℓ q →
      ContDiffAt ℝ ∞ (relativeEntry_wickShell_vertex G) q ∧
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i (relativeEntry_wickShell_vertex G) q‖ ≤ C * ℓ^(N+2) := by
  obtain ⟨C,hC,hJet⟩ := vertexChartFormula_compactJets hG N
  refine ⟨8*C*4^N, by positivity, ?_⟩
  intro ℓ hℓ q hq
  have hℓp : 0 < ℓ := by linarith
  let R := relativeEntry_wickShellShellRadius q
  have hR : 1/4 ≤ R := hq.1.1
  let a : Fin 3 → ℝ := fun j => ‖wickVertexMomenta q j‖
  have hSmall (j : Fin 3) : R / ℓ ≤ a j := by
    fin_cases j
    · exact hq.2.1
    · exact hq.2.2.1
    · exact hq.2.2.2
  have hLarge (j : Fin 3) : a j ≤ 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := wickShell_eachLeg_le_one q hq.1
    fin_cases j <;> assumption
  let s := (4 * ℓ)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hLower (j : Fin 3) : s ≤ a j := by
    calc
      s = (1/4) / ℓ := by dsimp [s]; field_simp
      _ ≤ R / ℓ := div_le_div_of_nonneg_right hR hℓp.le
      _ ≤ a j := hSmall j
  have hPos (j : Fin 3) : 0 < a j := hs.trans_le (hLower j)
  have hPerimeter : (1/4 : ℝ) ≤ ∑ j, a j := by
    have hRadSum : R ≤ ∑ j, a j := by
      rw [Fin.sum_univ_three]
      change Real.sqrt (a 0^2 + a 1^2 + a 2^2) ≤ a 0 + a 1 + a 2
      refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      nlinarith [mul_nonneg (hPos 0).le (hPos 1).le,
        mul_nonneg (hPos 0).le (hPos 2).le, mul_nonneg (hPos 1).le (hPos 2).le]
    exact hR.trans hRadSum
  let t : Fin 3 → ℝ := fun j => s / a j
  let u : Shell 3 := fun j => (a j)⁻¹ • wickVertexMomenta q j
  let p : VertexParameters := (a,t,u)
  have hUnit (j : Fin 3) : ‖u j‖ = 1 := by
    change ‖(a j)⁻¹ • wickVertexMomenta q j‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hPos j).le)]
    exact inv_mul_cancel₀ (hPos j).ne'
  have ha : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Real.norm_of_nonneg (hPos j).le]
    exact hLarge j
  have ht : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    change ‖s / a j‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (hPos j)).mpr (hLower j)
  have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hUnit j).le
  have hw : (p,(0 : WickVertexMomenta)) ∈ vertexChartBase := by
    refine ⟨⟨⟨?_,hPerimeter⟩,hUnit⟩,rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, p, Prod.norm_def] using
      And.intro ha (And.intro ht hu)
  let L : WickVertexMomenta →L[ℝ] VertexChart :=
    (ContinuousLinearMap.inr ℝ VertexParameters WickVertexMomenta).comp
      ((4*ℓ) • ContinuousLinearMap.id ℝ WickVertexMomenta)
  let F : VertexChart → ℂ := fun z => vertexChartFormula G ((p, 0) + z)
  let amp : ℝ := ∏ j, (a j) ^ (-(1 / 2) : ℝ)
  have hReparam : (fun y => relativeEntry_wickShell_vertex G (q + y)) =
      fun y => amp • (F ∘ L) y := by
    funext y
    let z : VertexChart := (p, (4*ℓ) • y)
    have hLeg (j : Fin 3) : a j • vertexChartLeg z j = wickVertexMomenta (q + y) j := by
      rw [wickVertexMomenta_add]
      change a j • (u j + t j • wickVertexMomenta ((4*ℓ) • y) j) =
        wickVertexMomenta q j + wickVertexMomenta y j
      rw [wickVertexMomenta_smul]
      simp only [u, t, smul_add, Pi.smul_apply, smul_smul, mul_inv_cancel₀ (hPos j).ne', one_smul]
      have hScale : a j * (s / a j * (4 * ℓ)) = 1 := by dsimp [s]; field_simp [(hPos j).ne', hℓp.ne']
      rw [hScale, one_smul]
    have hNorm (j : Fin 3) : ‖wickVertexMomenta (q + y) j‖ = a j * ‖vertexChartLeg z j‖ := by
      rw [← hLeg, norm_smul, Real.norm_of_nonneg (hPos j).le]
    have hInput : wickVertexInput (q + y) = vertexChartInput z := by
      funext j
      change (wickVertexMomenta (q + y) j, ‖wickVertexMomenta (q + y) j‖,
        wickVertexScreen (wickVertexMomenta (q + y) j)) =
          (a j • vertexChartLeg z j, a j * ‖vertexChartLeg z j‖, wickVertexScreen (vertexChartLeg z j))
      refine Prod.ext (hLeg j).symm (Prod.ext (hNorm j) ?_)
      rw [← hLeg]
      funext c d
      exact radialMeshScreen_scale c d _ (hPos j).ne'
    have hWeight (j : Fin 3) : wickVertexWeight (wickVertexMomenta (q + y) j) =
        a j ^ (-(1 / 2) : ℝ) * wickVertexWeight (vertexChartLeg z j) := by
      unfold wickVertexWeight
      rw [hNorm, Real.mul_rpow (hPos j).le (norm_nonneg _)]
    have hFL : (F ∘ L) y = vertexChartFormula G z := by simp [F,L,z]
    rw [hFL]
    simp only [relativeEntry_wickShell_vertex, hInput, hWeight,
      Finset.prod_mul_distrib, vertexChartFormula, amp, mul_smul]
  have hAt := vertexChartFormula_smoothBase hG _ hw
  have hF : ContDiffAt ℝ ∞ F (0 : VertexChart) := by
    have hShift : ContDiffAt ℝ ∞ (fun z : VertexChart => (p,0)+z) 0 := by fun_prop
    have hAt' : ContDiffAt ℝ ∞ (vertexChartFormula G) ((p,0)+(0 : VertexChart)) := by simpa
    exact hAt'.comp 0 hShift
  have hCompose : ContDiffAt ℝ ∞ (F ∘ L) (0 : WickVertexMomenta) := by
    apply ContDiffAt.comp _ _ L.contDiff.contDiffAt
    simpa using hF
  have hTranslated : ContDiffAt ℝ ∞ (fun y => relativeEntry_wickShell_vertex G (q+y)) 0 := by
    rw [hReparam]
    exact hCompose.const_smul amp
  have hV : ContDiffAt ℝ ∞ (relativeEntry_wickShell_vertex G) q := by
    have hSub : ContDiffAt ℝ ∞ (fun y : WickVertexMomenta => y-q) q := by fun_prop
    have hShift : ContDiffAt ℝ ∞ (fun y => relativeEntry_wickShell_vertex G (q+y)) (q-q) := by
      simpa only [sub_self] using hTranslated
    have hId : (fun y : WickVertexMomenta => relativeEntry_wickShell_vertex G (q + y)) ∘
        (fun y => y - q) = relativeEntry_wickShell_vertex G := by
      funext y
      change relativeEntry_wickShell_vertex G (q + (y - q)) = _
      congr 1
      abel
    rw [← hId]
    exact ContDiffAt.comp (f := fun y : WickVertexMomenta => y-q) q hShift hSub
  refine ⟨hV, ?_⟩
  intro i hi
  have hL : ‖L‖ ≤ 4*ℓ := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hI : ‖ContinuousLinearMap.inr ℝ VertexParameters WickVertexMomenta‖ ≤ 1 :=
      ContinuousLinearMap.norm_inr_le_one ℝ VertexParameters WickVertexMomenta
    have hD : ‖(4*ℓ) • ContinuousLinearMap.id ℝ WickVertexMomenta‖ ≤ 4*ℓ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4*ℓ)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    simpa using mul_le_mul hI hD (by positivity) zero_le_one
  have hA₀ : 0 ≤ amp := Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hPos j).le _
  have hA : amp ≤ 8 * ℓ^2 := by
    have hRoot (j : Fin 3) : a j ^ (-(1 / 2) : ℝ) ≤ 2 * Real.sqrt ℓ := by
      rw [Real.rpow_neg_eq_inv_rpow, ← Real.sqrt_eq_rpow]
      calc
        _ ≤ Real.sqrt (4*ℓ) := Real.sqrt_le_sqrt (by
          have h := inv_le_inv₀ (hPos j) hs
          exact ((h.mpr (hLower j)).trans_eq (by simp [s])))
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => Real.rpow_nonneg (hPos j).le _)
      (fun j _ => hRoot j)
    change amp ≤ ∏ _ : Fin 3, 2 * Real.sqrt ℓ at hp
    rw [Finset.prod_const, Finset.card_fin] at hp
    have hSqrtLe : Real.sqrt ℓ ≤ ℓ :=
      (Real.sqrt_le_iff.mpr ⟨hℓp.le, by nlinarith [mul_nonneg hℓp.le (sub_nonneg.mpr hℓ)]⟩)
    refine hp.trans ?_
    rw [mul_pow, show Real.sqrt ℓ ^ 3 = Real.sqrt ℓ ^ 2 * Real.sqrt ℓ by ring,
      Real.sq_sqrt hℓp.le]
    nlinarith only [mul_le_mul_of_nonneg_left hSqrtLe hℓp.le]
  have hFTaylor : ‖iteratedFDeriv ℝ i F 0‖ ≤ C := by
    unfold F
    rw [iteratedFDeriv_comp_add_left]
    simpa using hJet i hi (p, 0) hw
  have hDeriv := vertexCLMJet_le L i hF
  have hTranslateJet : iteratedFDeriv ℝ i (relativeEntry_wickShell_vertex G) q =
      iteratedFDeriv ℝ i (fun y => relativeEntry_wickShell_vertex G (q+y)) 0 := by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  rw [hTranslateJet, hReparam,
    iteratedFDeriv_const_smul_apply' (hCompose.of_le (by simp : (i : ℕ∞ω) ≤ ∞)),
    norm_smul, Real.norm_of_nonneg hA₀]
  calc
    _ ≤ amp * (‖iteratedFDeriv ℝ i F 0‖ * ‖L‖^i) := mul_le_mul_of_nonneg_left hDeriv hA₀
    _ ≤ (8*ℓ^2) * (C * (4*ℓ)^i) := by gcongr
    _ ≤ (8*ℓ^2) * (C * (4*ℓ)^N) := by gcongr; linarith
    _ = _ := by rw [mul_pow, pow_add]; ring

end QG.Scalar.Fields
