import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberExterior

/-! Support of the literal compensated incident word and its hard collision. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering Canonical.CellRegion Canonical.RadialDelay
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private shift_preserves_zeros shearKick_commutes_of_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private offBand_exp_mem from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private sharpBandCount_eq_zero bandIndicator bandIndicator_measurable
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {H : Hilbert} {c : Constants}

/-- The literal first kick and its true derivative at zero have no exterior
particles. The claim holds on all symmetric Lebesgue sectors and survives
subtracting the vacuum and the derivative. -/
theorem rareReturn_closing_incident_annulus (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {δ M L : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (b : ℝ) :
    let R := 2*(1+M)*rareReturn_annularLog δ L/L
    let r := δ/(2*L*rareReturn_annularLog δ L)
    let u := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
    (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, ¬(r ≤ ‖k j‖ ∧ ‖k j‖ ≤ R)) →
      S.wave n opening k = 0) ∧
    (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, ¬(r ≤ ‖k j‖ ∧ ‖k j‖ ≤ R)) →
      S.wave n u k = 0) := by
  intro R r u
  let V : Set Space3 := {k | r ≤ ‖k‖ ∧ ‖k‖ ≤ R}
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hSym (k : Space3) : -k ∈ V ↔ k ∈ V := by simp only [V, mem_ofPred_eq, norm_neg]
  let W := sharpBandCount Vᶜ hV.compl
  let E := W.spectral S
  let J : Set ℝ := ({0} : Set ℝ)ᶜ
  have hJ : MeasurableSet J := (measurableSet_singleton _).compl
  let P := E.P J
  have hVac : P S.vac = 0 := by
    apply S.ext
    intro n
    by_cases hn : n = 0
    · subst n
      filter_upwards [W.spectral_event S J hJ 0 S.vac, S.wave_smul 0 (0 : ℂ) S.vac]
        with k hPk hz
      rw [hPk, show (0 : H.E) = (0 : ℂ) • S.vac by simp, hz, zero_smul]
      have hOutside : W.value 0 k ∉ J := by simp [W, sharpBandCount_eq_sum, J]
      simp only [ite_eq_right hOutside, Pi.zero_apply]
    · filter_upwards [W.spectral_event S J hJ n S.vac, S.wave_smul n (0 : ℂ) S.vac,
        vacuum_positive (S.fock c.hbar) hn] with k hPk hz h0
      change S.wave n S.vac k = 0 at h0
      rw [hPk, show (0 : H.E) = (0 : ℂ) • S.vac by simp, hz, zero_smul, h0, ite_self]
      rfl
  have hKick (d : ℝ) : P (A.W S B ((d : ℂ) • g) S.vac) = 0 := by
    let f := (d : ℂ) • g
    have hf : Amplitude f := amplitude_smul _ hg
    have hfBand (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : f k = 0 := by
      simp [f, hBand k hk]
    have hl : 1 ≤ rareReturn_annularLog δ L := le_max_left _ _
    have hr : r ≤ δ/L := by
      have hd : 0 < 2*L*rareReturn_annularLog δ L := by positivity [zero_lt_one.trans_le hl]
      apply (div_le_iff₀ hd).mpr
      have hm : δ ≤ δ * (2 * rareReturn_annularLog δ L) :=
        le_mul_of_one_le_right hδ.le (by linarith)
      convert hm using 1
      field_simp [hL.ne']
    have hR : M/L ≤ R := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact (show M ≤ 2*(1+M) by linarith).trans
        (le_mul_of_one_le_right (by positivity) hl)
    have hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0 := ae_of_all _ fun k hk =>
      hfBand k fun hin => hk ⟨hr.trans hin.1, hin.2.trans hR⟩
    obtain ⟨_, _, hContract⟩ := rareReturn_annular_linear_contraction A hδ hM
    have hZero := (hContract hL (shift f) B (shift_support hf hfBand)).2
    have hComm (e : Amp) (he : Amplitude e) (heV : ∀ᵐ k ∂volume, k ∈ V → e k = 0)
        (v : H.E) :
        A.W S B f (S.displacement e v) = S.displacement e (A.W S B f v) :=
      shearKick_commutes_of_support hf he hfV heV
        (fun z => (A.swap₂ _ _ _).trans (hZero z _ (shift_preserves_zeros he hSym heV))) v
    let w := bandIndicator Vᶜ
    have hw : Measurable w := bandIndicator_measurable hV.compl
    have hwV (k : Space3) (hk : k ∈ V) : w k = 0 := by simp [w, bandIndicator, hk]
    have hv : S.vac ∈ sharpOffBand S V :=
      offBand_exp_mem S zero_amplitude (ae_of_all _ fun _ _ => rfl)
    have hLaw : E.law (A.W S B f S.vac) = E.law S.vac :=
      sharpReturn_localKick_outside_law S hV hw hwV (A.W S B f) hComm hv
    apply (lawZero E hJ _).mp
    rw [hLaw]
    exact (lawZero E hJ _).mpr hVac
  have hOpen : P opening = 0 := by
    have h := QG.Cutoffs.fixedDerivative P hOpening
    simp only [hKick] at h
    exact h.unique (hasDerivAt_const _ _)
  have hPu : P u = 0 := by simp only [u, map_sub, map_smul, hKick, hVac, hOpen, sub_zero, smul_zero]
  have hOutside {v : H.E} (hPv : P v = 0) (n : ℕ) :
      ∀ᵐ k ∂volume, (∃ j : Fin n, ¬(r ≤ ‖k j‖ ∧ ‖k j‖ ≤ R)) → S.wave n v k = 0 := by
    filter_upwards [W.spectral_event S J hJ n v, S.wave_smul n (0 : ℂ) v] with k hk hz
    intro hn
    have he : W.value n k ∈ J := by
      change ¬ W.value n k = 0
      rw [sharpBandCount_eq_zero]
      obtain ⟨j, hj⟩ := hn
      exact fun h => h j hj
    change S.wave n (P v) k = _ at hk
    rw [hPv, ite_eq_left he, show (0 : H.E) = (0 : ℂ) • v by simp, hz, zero_smul] at hk
    exact hk.symm
  exact ⟨hOutside hOpen, hOutside hPu⟩


variable {x : Realized c} {M₀ : UpperMesh}

/-- For the assigned boundary and physical Weyl line the actual derivative
is confined to the one- and two-particle sectors. -/
theorem rareReturn_closing_incident_opening_occupations {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {g : Amp} (hg : Amplitude g)
    {opening : x.H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0) :
    ∀ n, n ≠ 1 → n ≠ 2 → S.wave n opening =ᵐ[volume] 0 := by
  obtain ⟨a, q, _, ha, _, hq, hGraph⟩ := rareReturn_opening_stone_column hAssigned w A S B hx hg
  have hx₀ : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := hx₀ ▸ fieldMap_preserves_vacuum hAssigned
  have hd := ((w.physical g hg).2 _ _).mpr hGraph
  have hPull := QG.Cutoffs.fixedDerivative (unitaryOp x.J.symm) hd
  have hCurve (b : ℝ) : x.J.symm (w.W (b • g) x.o) = A.W S B ((b : ℂ) • g) S.vac := by
    rw [← hJ, field_action x A S B hx w (line_valid hg b), LinearIsometryEquiv.symm_apply_apply]
    rfl
  let τ := ((-1/c.hbar : ℝ) : ℂ) * Complex.I
  have hExact : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) (a + τ • q) 0 := by
    change HasDerivAt (fun b => x.J.symm (w.W (b • g) x.o))
      (x.J.symm (Complex.I • x.J ((-Complex.I) • a + ((-1 / c.hbar : ℝ) : ℂ) • q))) 0 at hPull
    simpa only [hCurve, τ, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_add, smul_smul,
      mul_comm Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hPull
  rw [hOpening.unique hExact]
  intro n hn₁ hn₂
  filter_upwards [S.wave_add n a (τ • q), S.wave_smul n τ q, ha n hn₁, hq n hn₂]
    with k hs hq' ha' hq₀
  simp only [hs, hq', ha', hq₀, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, zero_add, smul_zero]

/-- Before the physical hard edge enters the enlarged first-kick annulus,
the true two-sided collision sandwich vanishes on the full signed orbit.
The middle operator is arbitrary, so the identity includes the paired
Cartesian collision sum at that radius. -/
theorem rareReturn_closing_incident_collision_zero (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {δ M L : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : x.H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (d : Design c M₀) (F : Profiles) (a start : ℝ) (i : ℕ)
    (hEdge : (c.hbar/c.mass) * (2*(1+M)*rareReturn_annularLog δ L/L) <
      (scale i)^(-(1/3) : ℝ))
    (χ : ℝ → ℝ) (C : Op x.H) (b s : ℝ) :
    let u := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
    movingOrderedWait_collisionSandwich x d F a start i χ C (x.F.free s u) = 0 := by
  intro u
  let P := movingOrderedWait_collisionProjection x d F a start i
  have hP : P u = 0 := by
    apply wave_eq_zero x.F
    intro n
    have hWave : ∀ᵐ k ∂volume,
        (∃ j : Fin n, 2*(1+M)*rareReturn_annularLog δ L/L < ‖k j‖) →
          x.F.wave n u k = 0 := by
      rw [hF]
      filter_upwards [(rareReturn_closing_incident_annulus A S B hδ hM hL hg hBand hOpening b).2 n]
        with k hk hu
      obtain ⟨j, hj⟩ := hu
      exact hk ⟨j, fun h => hj.not_ge h.2⟩
    filter_upwards [movingOrderedWait_collisionProjection_wave x d F a start i n u, hWave]
      with k hk hu
    change x.F.wave n (P u) k = 0
    rw [hk]
    by_cases hRegion : k ∈ movingOrderedWait_collisionRegion d F a start i n
    · rw [ite_eq_left hRegion]
      apply hu
      by_contra! hSoft
      have hWeight (j : Fin n) : movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i) (k j) = 0 := by
        have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
        have hMeas := mul_le_mul_of_nonneg_left (hSoft j) (div_nonneg c.quantum.le hMass)
        have hNo : k j ∉ {k : Space3 | (scale i)^(-(1/3) : ℝ) ≤ (c.hbar/c.mass)*‖k‖} :=
          (hMeas.trans_lt hEdge).not_ge
        exact indicator_of_notMem hNo (fun _ => (1 : ℝ))
      have hCount := hRegion.2.2.1
      simp only [hWeight, Finset.sum_const_zero] at hCount
      exact (not_le.mpr zero_lt_one) hCount
    · exact ite_eq_right hRegion
  have hFree := DFunLike.congr_fun
    (movingOrderedWait_collisionProjection_commutes x d F a start i (forwardBB c.hbar s)).eq u
  change P (x.F.free s u) = x.F.free s (P u) at hFree
  simp only [hP, map_zero] at hFree
  change (P * x.F.energy.bounded _) (C (x.F.energy.bounded _ (P (x.F.free s u)))) = 0
  rw [hFree, map_zero, map_zero, map_zero]

/-- The comparison with the hard edge holds on every dyadic radius up
to the manuscript's laboratory cutoff, simultaneously at large scales. -/
theorem rareReturn_closing_incident_hard_edge_eventually {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, scale i ≤ L^2 →
      (c.hbar/c.mass) * (2*(1+M)*rareReturn_annularLog δ L/L) <
        (scale i)^(-(1/3) : ℝ) := by
  let C := (c.hbar/c.mass) * (2*(1+M))
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hC : 0 ≤ C := by dsimp only [C]; positivity [c.quantum.le, hMass, hM]
  have hlog₁ (L : ℝ) : 1 ≤ rareReturn_annularLog δ L := le_max_left _ _
  have hLog : subpower atTop id (rareReturn_annularLog δ) 0 := by
    simpa only [one_mul, max_eq_right (hlog₁ _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hGrow : Filter.Tendsto (fun L : ℝ => L^(1/6 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLog (1/6) (by norm_num),
    hGrow.eventually_gt_atTop C] with L hL hlog hBig i hi
  have hlog₀ : 0 ≤ rareReturn_annularLog δ L := zero_le_one.trans (le_max_left _ _)
  simp only [id_eq, zero_add, abs_of_nonneg hlog₀] at hlog
  have h₁ : C * rareReturn_annularLog δ L < L^(1/3 : ℝ) := by
    calc
      _ ≤ C * L^(1/6 : ℝ) := mul_le_mul_of_nonneg_left hlog hC
      _ < L^(1/6 : ℝ) * L^(1/6 : ℝ) :=
        mul_lt_mul_of_pos_right hBig (Real.rpow_pos_of_pos hL _)
      _ = _ := by rw [← Real.rpow_add hL]; norm_num
  have h₂ : L^(1/3 : ℝ) / L = (L^2)^(-(1/3) : ℝ) := by
    calc
      _ = L^(1/3 : ℝ) / L^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le, ← Real.rpow_sub hL]
        norm_num
  have h₃ : (L^2)^(-(1/3) : ℝ) ≤ (scale i)^(-(1/3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by unfold scale; positivity) hi (by norm_num)
  have he := ((div_lt_div_iff_of_pos_right hL).mpr h₁).trans_le (h₂.trans_le h₃)
  simpa only [C, mul_div_assoc, mul_assoc] using he

end QG.Scalar.Fields
