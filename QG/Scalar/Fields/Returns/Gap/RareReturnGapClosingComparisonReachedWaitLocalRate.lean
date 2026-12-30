import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalMoment

/-! Rapid contribution of the checked hard collisions to the local generator error. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering Canonical.CellRegion Canonical.RadialDelay
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c} {M₀ : UpperMesh}

private theorem incident_cap_of_wave {B : ℝ} {v : x.H.E}
    (h : ∀ n, ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → x.F.wave n v k = 0) :
    x.F.energy.P (Iic B) v = v := by
  apply wave_extensionality x.F
  intro n
  have hc := fock_energy_bounded_wave x.F (indBB (measurableSet_Iic (a := B))) n v
  rw [boundedInd _ measurableSet_Iic] at hc
  filter_upwards [hc, h n] with k hk hz
  rw [hk]
  by_cases he : (freeTotal c.hbar k).1 ≤ B
  · simp [ind, he]
  · rw [hz (lt_of_not_ge he), smul_zero]

private theorem incident_subtractions_capped (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {factors : Factors x} (hAssigned : Assigned x factors)
    (w : Field x) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {δ M L : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : x.H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (hEdge : (c.hbar/c.mass)*(2*(1+M)*rareReturn_annularLog δ L/L) < 1) :
    x.F.energy.P (Iic (2*c.mass)) S.vac = S.vac ∧
      x.F.energy.P (Iic (2*c.mass)) opening = opening := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  constructor
  · apply incident_cap_of_wave
    intro n
    by_cases hn : n = 0
    · subst n
      exact ae_of_all _ fun k hk => by
        rw [freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty] at hk
        exact False.elim (not_lt_of_ge (by positivity : 0 ≤ 2*c.mass) hk)
    · rw [hF]
      exact (vacuum_positive (S.fock c.hbar) hn).mono fun _ hk _ => hk
  · apply incident_cap_of_wave
    intro n
    rw [hF]
    by_cases hn : n ≤ 2
    · let R := 2*(1+M)*rareReturn_annularLog δ L/L
      have hE : c.hbar*R < c.mass := by
        have hDiv : c.hbar*R/c.mass < 1 := by
          simpa only [R, div_mul_eq_mul_div] using hEdge
        simpa only [one_mul] using (div_lt_iff₀ hm).mp hDiv
      have hR : 0 ≤ R := by
        dsimp only [R]
        positivity [zero_le_one.trans (le_max_left 1 _ : (1 : ℝ) ≤ rareReturn_annularLog δ L)]
      filter_upwards [(rareReturn_closing_incident_annulus A S B hδ hM hL hg hBand hOpening 0).1 n]
        with k hk hTotal
      apply hk
      by_contra! hEach
      have hSum : (freeTotal c.hbar k).1 ≤ (n : ℝ)*(c.hbar*R) := by
        rw [freeTotal_time]
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
            mul_le_mul_of_nonneg_left (hEach j).2 c.quantum.le)
      have hN : (n : ℝ) ≤ 2 := by exact_mod_cast hn
      nlinarith only [hTotal, hE, hSum, mul_le_mul_of_nonneg_right hN (mul_nonneg c.quantum.le hR)]
    · have hp := rareReturn_closing_incident_opening_occupations hAssigned w A S B hx hg hOpening n
        (by omega) (by omega)
      exact hp.mono fun _ hk _ => hk

/-- At any prescribed inverse power the checked hard collision sum on
the literal compensated first-kick orbit is bounded in the joint graph.
The price is uniform over the unit count window, the two signed free
dates, and all middle rows obeying the stated common shell budget.
The dilation is the original physical inverse dilation after the remaining
free flight. -/
theorem rareReturn_closing_incident_collision_rapid
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (m q : ℕ)
    {δ M N a K : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        (d : Design c M₀) (F : Profiles) (start : ℝ)
        (χ : ℕ → ℝ → ℝ) (V : ℕ → Op x.H)
        {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ (b t σ : ℝ), L*b^2 ≤ 1 →
          let C i := movingOrderedWait_collisionSandwich x d F a start i (χ i) (V i)
          (∀ i, ‖C i‖ ≤ K*scale i) →
          let u := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
          let v := x.F.free (t*σ) u
          Summable (fun i => C i v) ∧
          (S.jointEnergy c.hbar 1).graphBound m
            ((x.F.scaling L).symm (x.F.free (t-t*σ) (∑' i, C i v))) (G L/L^q) := by
  let j := 4*m+2+q
  let k := 3*m+j+2
  let a₀ := c.mass*a
  let P := 2*((2+2*a₀)^m * K * (a₀/4)⁻¹^k)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hP : 0 ≤ P := by dsimp [P, a₀]; positivity
  have hF (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  by_cases hxExists : ∃ B : WhiteBasis, x.θ.boundary = A.boundary S B
  · obtain ⟨B₀, hB₀⟩ := hxExists
    obtain ⟨G₀, hG₀, hMoment⟩ := rareReturn_closing_incident_kick_power A S (hF B₀ hB₀) k hδ hM hN
    refine ⟨fun L => P*G₀ L, radialSubpower_mul (radialSubpower_const _) hG₀, ?_⟩
    filter_upwards [hMoment, rareReturn_closing_incident_hard_edge_eventually (c := c) hδ hM,
      eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (8/a)] with L hML hEdge hL hLarge
    intro B hx d F start χ V f hf hfBand hfN g opening hOpening b t σ hb C hC u v
    have hL₀ : 0 < L := zero_lt_one.trans_le hL
    have hg : Amplitude g := line_valid (dilate_valid hL₀ hf) L
    have hgBand (q : Space3) (hq : ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L)) : g q = 0 := by
      have hz : f (L • q) = 0 := by
        apply hfBand
        rw [norm_smul, Real.norm_of_nonneg hL₀.le]
        intro hp
        exact hq ⟨(div_le_iff₀ hL₀).mpr (by simpa only [mul_comm] using hp.1),
          (le_div_iff₀ hL₀).mpr (by simpa only [mul_comm] using hp.2)⟩
      funext i
      simp [g, dilate, hz]
    have hZero : scale 0 ≤ L^2 := by
      simpa only [scale, pow_zero] using (one_le_pow₀ hL : 1 ≤ L^2)
    have hEdge₀ := hEdge 0 hZero
    rw [scale, pow_zero, Real.one_rpow] at hEdge₀
    obtain ⟨hVac, hOpeningCap⟩ := incident_subtractions_capped A S (hF B hx) hAssigned w B hx
      hδ hM hL₀ hg hgBand hOpening hEdge₀
    let v₀ := A.W S B ((b : ℂ) • g) S.vac
    have hHigh (i : ℕ) (hi : L^2 < scale i) : C i v = C i (x.F.free (t*σ) v₀) := by
      have hFloor : 2*c.mass ≤ c.mass*a*scale i/4 := by
        have hSize : 8/a ≤ scale i := hLarge.trans
          ((le_mul_of_one_le_left hL₀.le hL).trans (by simpa only [pow_two] using hi.le))
        have hSize' := (div_le_iff₀ ha).mp hSize
        have h' := mul_le_mul_of_nonneg_left hSize' hm.le
        linarith [show c.mass * (scale i * a) = c.mass*a*scale i by ring]
      have hVac' := rareReturn_closing_incident_collision_capped_zero d F ha start i (χ i) (V i)
        hFloor hVac (t*σ)
      have hOpening' := rareReturn_closing_incident_collision_capped_zero d F ha start i (χ i) (V i)
        hFloor hOpeningCap (t*σ)
      change C i (x.F.free (t*σ) (v₀ - S.vac - (b : ℂ) • opening)) = _
      change C i (x.F.free (t*σ) S.vac) = 0 at hVac'
      change C i (x.F.free (t*σ) opening) = 0 at hOpening'
      simp only [map_sub, map_smul, hVac', hOpening', sub_zero, smul_zero]
    obtain ⟨z, hz, hzN⟩ := hML B hf hfBand hfN b hb
    obtain ⟨hs, y, hy, hyN⟩ := rareReturn_closing_incident_collision_sum A S (hF B hx) B hδ hM hL
      hg hgBand hOpening d F ha start hEdge χ V hK b t σ m j hC hz hHigh
    refine ⟨hs, y, hy, hyN.trans ?_⟩
    change 2*((2+2*a₀)^m * K * (a₀/4)⁻¹^k * (L^m/(L^2)^j) * ‖z‖) ≤ _
    have hEq : L^m * L^k * L^q = (L^2)^j := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      congr 1
      dsimp only [k, j]
      omega
    calc
      _ ≤ P * (L^m/(L^2)^j) * (G₀ L*L^k) := by
        have hPrice : 0 ≤ P*(L^m/(L^2)^j) := by positivity
        convert mul_le_mul_of_nonneg_left hzN hPrice using 1
        dsimp only [P]
        ring
      _ = P*G₀ L/L^q := by
        field_simp [hL₀.ne']
        linear_combination (P * G₀ L) * hEq
  · refine ⟨fun _ => 0, radialSubpower_const _, Eventually.of_forall fun _ B hx => ?_⟩
    exact False.elim (hxExists ⟨B, hx⟩)

end QG.Scalar.Fields
