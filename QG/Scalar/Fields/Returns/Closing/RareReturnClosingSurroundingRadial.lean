import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingGapNorm
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterRegistration
import QG.Scalar.Integration.SlowRows.RegisteredRareOpening

/-! Uniform rates and low laboratory caps for the installed surrounding factors. -/

noncomputable section
open Set Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  radialSubpower_one_add_of_one_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
open private radial_shear_ceiling_subpower radial_gap_ceiling_subpower
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private installed_price_mono from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledProduct
open private freeTotal_one from QG.Scalar.Fields.Returns.Laws.RareSingle
open private rareReturn_cutoff_sup rareReturn_full_collision_band_count
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
open private installedCollision_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c} {f : Factors x} {p : Packets x} {A : CollisionData}

/-- A subpower comoving cap eventually fits under any fixed positive
laboratory floor. -/
theorem rareReturn_closingSurrounding_eventual_floor {B : ℝ} (hB : 0 < B)
    {D : ℝ → ℝ} (hD : subpower atTop id D 0) :
    ∀ᶠ L : ℝ in atTop, D L / L ≤ B := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hD (1/2) (by norm_num),
    (tendsto_rpow_neg_atTop (show 0 < (1/2 : ℝ) by norm_num)).eventually_le_const hB]
    with L hL hSub hSmall
  have he : L^(-(1/2) : ℝ) = L^(1/2 : ℝ)/L := by
    rw [← Real.rpow_sub_one hL.ne']; congr 1; ring
  rw [he] at hSmall
  have hSub' : |D L| ≤ L^(1/2 : ℝ) := by simpa only [id_eq, zero_add] using hSub
  exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hSub') hL.le).trans hSmall

/-- Uniform form of the fixed-count radial rate. The graph bound
applies to every laboratory vector with the same cap, count and norm
majorants. The same explicit numerator works for either sign. -/
theorem rareReturn_closingSurrounding_radial_uniform
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (R : RadialProduct.Data p A f)
    {N b : ℕ} {a h₀ C : ℝ} (ha : 0 ≤ a) (hh₀ : 0 < h₀) (hC : 0 ≤ C)
    (h₀B : h₀ < c.mass * R.M.B) (hRate : RareReturnLowerFixedCount R N a h₀ C b)
    (D P : ℝ → ℝ) (hD₁ : ∀ᶠ L in atTop, 1 ≤ D L) (hD : subpower atTop id D 0)
    (hP : subpower atTop id P 0) :
    ∃ M : ℝ → ℝ, subpower atTop id M 0 ∧ ∀ᶠ L in atTop,
      ∀ v : x.H.E, boundedEnergy x (D L/L) v → finiteCount x N v → ‖v‖ ≤ P L →
      ∀ inv : Bool, let U := if inv then f.radial.symm else f.radial
      x.F.energy.graphBound a ((x.F.scaling L).symm (U v-v)) (M L/L) := by
  let B L := (1 + Real.log L)^b
  let M L := (2^a*(1+(D L)^a)*C*D L*B L*P L)
  have hDa := radialSubpower_rpow ha hD (hD₁.mono fun _ h => zero_le_one.trans h)
  have hDpa := radialSubpower_one_add_of_one_le hDa (hD₁.mono fun _ h => Real.one_le_rpow h ha)
  have hlog : subpower atTop id (fun L => 1 + Real.log L) 0 := by
    simpa only [one_mul] using affineLog_subpower (show (0 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num)
  have hB : subpower atTop id B 0 := by
    simp only [B, ← Real.rpow_natCast]
    exact radialSubpower_rpow (Nat.cast_nonneg _) hlog
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ h => by positivity [Real.log_nonneg h])
  refine ⟨M, radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const (2^a)) hDpa)
      (radialSubpower_const C)) hD) hB) hP, ?_⟩
  filter_upwards [hD₁, hD 1 one_pos, rareReturn_closingSurrounding_eventual_floor hh₀ hD,
    eventually_ge_atTop (1 : ℝ)] with L h₁ hDL hSmall hL v hvE hvN hvP inv
  have hL₀ := zero_lt_one.trans_le hL
  have hD₀ := zero_lt_one.trans_le h₁
  have hh : D L ≤ L := by
    simpa only [id_eq, zero_add, Real.rpow_one, abs_of_pos hD₀] using hDL
  have hLog : |Real.log (D L/L)| ≤ Real.log L := by
    rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hD₀.le hL₀.le) ((div_le_one hL₀).mpr hh)),
      Real.log_div hD₀.ne' hL₀.ne']
    linarith only [Real.log_nonneg h₁]
  have hRad := rareReturn_radial_fixedCount_comoving R S hF ha hL₀ hD₀ h₀B hSmall hRate hvE hvN inv
  apply installed_price_mono hRad
  apply div_le_div_of_nonneg_right _ hL₀.le
  dsimp only [M, B]
  gcongr; positivity [Real.log_nonneg hL]

/-- The exact single on the amplified laboratory annulus fits under its
one-particle upper edge. -/
theorem rareReturn_closingSurrounding_single_cap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L r R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {g : Amp}
    (hg : Amplitude g) (hs : ScalarOnly g)
    (hAnn : ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    {v : x.H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector (L • dilate L g))
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) :
    boundedEnergy x ((c.hbar*R)/L) v := by
  let u := (L : ℂ)⁻¹ • v
  obtain ⟨hAmp, _, _, hSupp, _, _, _⟩ :=
    rareReturn_matchedClosing_singleInput S c hL hR hg hs hAnn hv hv₀
  have he (n : ℕ) : x.F.wave n v = S.wave n v := by rw [hF]; rfl
  apply (boundedEnergy_iff _ _).mpr
  intro n
  rw [he]
  by_cases hn : n = 1
  · subst n
    have hScale := S.wave_smul 1 (L : ℂ) u
    rw [hAmp] at hScale
    filter_upwards [hScale, hSupp] with k hk hs' hE
    rw [hk]
    have hu : S.wave 1 u k = 0 := by
      by_contra hne
      rw [freeTotal_one] at hE
      exact hE.not_ge ((mul_div_assoc c.hbar R L) ▸
        mul_le_mul_of_nonneg_left (hs' hne).2 c.quantum.le)
    rw [Pi.smul_apply, hu, smul_zero]
  · filter_upwards [hv₀ n hn] with k hk _ using hk

/-- The installed graph comparison on the count-two window follows from the generator
identification. Its homogeneous carry uses the same angular operator, occupation screen and
hard shift. -/
theorem rareReturn_closingSurrounding_installed_radial
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (R : RadialProduct.Data p A f)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hrows : LowerOrdinaryRows p A) (hrsv : OrdinaryBandReserve p A)
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass / 2)
    (hShift : R.low.shifts = hardShiftData c hB hhalf) :
    (∃ η ∈ Ioo (0 : ℝ) (c.mass * R.M.B), ∃ C ≥ (0 : ℝ),
      RareReturnLowerFixedCount R 2 (1/2) η C 6) ∧
    (∃ K ≥ (0 : ℝ), ∀ {u w : x.H.E}, x.F.energy.P (Iio (c.mass * R.M.B)) u = u →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 (1/2))) u w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 (1/2))) (f.radial u) z ∧
        ‖z‖ ≤ K * ‖w‖) := by
  refine ⟨QG.Scalar.Integration.rareReturn_radial_fixedCount_of_installed_lower h g R G hrows hrsv hB hhalf hShift
    (by norm_num) 2, ?_⟩
  obtain ⟨M, hM, hPrice⟩ := rareReturn_full_collision_band_count h (c.mass * R.M.B)
  obtain ⟨D, hD, hCut⟩ := rareReturn_cutoff_sup R.ϑ
  have hK := installedCollision_operator_eq h g
  exact rareReturn_reached_radial_carry_homogeneous R G h.ratio_eq h.mark_radius hrows g
    (occupationRadialCarrier_restScreen x R.ϑ _) hB hhalf hShift
    hD hCut hM (by norm_num) (fun n u v hu hn hv => hPrice n u v hu hn (hK ▸ hv))

/-- An existing closed laboratory cap inside the radial lower interval
can be used in the carry theorem on the original carrier. -/
theorem rareReturn_closingSurrounding_lower_projection {d B : ℝ} (h : d < B)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    x.F.energy.P (Iio B) v = v := by
  have hmul : x.F.energy.P (Iio B) * x.F.energy.P (Iic d) = x.F.energy.P (Iic d) := by
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iic,
      inter_eq_right.mpr (fun _ he => he.trans_lt h)]
  have he := DFunLike.congr_fun hmul v
  change x.F.energy.P (Iio B) (x.F.energy.P (Iic d) v) = x.F.energy.P (Iic d) v at he
  rwa [hv] at he

end QG.Scalar.Fields
