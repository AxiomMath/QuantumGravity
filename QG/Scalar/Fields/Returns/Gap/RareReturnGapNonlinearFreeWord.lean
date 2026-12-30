import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearFreeJet
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-! A uniform phase-corrected free remainder for the actual scalar kicks. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private normAmp_flight normAmp_strength shift_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

variable {c : Constants} {x : Realized c}

/-- The bare free comparison on the registered two signed kicks has a
subpower remainder price in the half-order graph. Its constant term is
the true vacuum and its linear term is exactly the filtered bare shear
column. The ordinary displacement by the exact quadratic drift is removed
on the laboratory carrier before inverse scaling. -/
theorem rareReturn_gapNonlinear_free_word (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop (𝓝 0)) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      let g := L n • dilate (L n) (amplitude c.hbar z)
      let t := L n*T
      let q := freeFlight t g
      let τ := -1 / c.hbar
      let X := configuration ((A.form (shift q)).drift (-τ)) +
        freeFlight t (configuration ((A.form (shift g)).drift τ))
      let F := S.fock c.hbar
      let y := A.W S B (-((b n : ℂ) • q)) (F.free t (A.W S B ((b n : ℂ) • g) S.vac))
      ∃ (a : x.H.E) (phase : ℂ), ‖phase‖ = 1 ∧
        (S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
          (rareShearFilter x.θ.boundary.cut.cut (L n)) 0) ∧
        (∀ m, m ≠ 2 → S.wave m a =ᵐ[volume] 0) ∧
        F.energy.graphBound (1/2)
          ((S.scaling (L n)).symm
            ((S.displacement (((b n ^ 2 : ℝ) : ℂ) • X)).symm (phase⁻¹ • y)) -
              (S.vac + (b n : ℂ) • a))
          (E n * (b n ^ 2 + |b n| * countScale L b n)) := by
  let f := amplitude c.hbar z
  obtain ⟨δ, M, hδ, hδM, hfz⟩ := hz.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  obtain ⟨C, _, K₀, hK₀, hWord⟩ := rareReturn_centered_free_word_taylor A S hδ hM
  let τ := -1 / c.hbar
  let N := 2 * normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  let H u := rareReturn_annularLog δ u
  let r u := δ/(2*H u)
  let R u := 2*(1+M)*H u
  let D u := ∑ m ∈ Finset.range 4, C m *
    ((1+R u)^(m+1) * (1+(r u)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R u+1)^3) * R u / Real.sqrt ((r u)^3) * (|τ| * N)
  let K u := K₀ * ((1+R u)^2 * (1+(r u)^(-3/4 : ℝ))) * (H u)^8 * |τ|^2 * N^3
  obtain ⟨hD, hK⟩ := rareReturn_gapNonlinear_free_coefficients C K₀ τ N hδ hM
  have hD' : subpower atTop L (fun n => D (L n)) 0 :=
    fun ε hε => hsmall.1.eventually (hD ε hε)
  have hK' : subpower atTop L (fun n => K (L n)) 0 :=
    fun ε hε => hsmall.1.eventually (hK ε hε)
  have hKpos (u : ℝ) : 0 ≤ K u := by
    have hH : 0 ≤ H u := zero_le_one.trans (le_max_left _ _)
    dsimp [K, r]
    positivity
  obtain ⟨E, hE, hPrice⟩ := rareReturn_gapNonlinear_free_rate hsmall.1 hs hD' hK'
    (Eventually.of_forall fun n => hKpos (L n))
  refine ⟨E, hE, ?_⟩
  filter_upwards [hPrice, hsmall.1.eventually (eventually_gt_atTop (0 : ℝ))] with n hPriceₙ hL
  dsimp only
  let g := L n • dilate (L n) f
  let t := L n*T
  let q := freeFlight t g
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) _
  have hq : Amplitude q := freeFlight_valid t hg
  have hgzero (k : Space3) (hk : ¬(δ/L n ≤ ‖k‖ ∧ ‖k‖ ≤ M/L n)) : g k = 0 := by
    have hk' : ‖L n • k‖ ∉ Set.Icc δ M := by
      intro hp
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le] at hp
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm ‖k‖ (L n)] using hp.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm ‖k‖ (L n)] using hp.2)⟩
    have hzero := hfz (L n • k) hk'
    funext i
    simp [g, f, dilate, hzero]
  have hqzero (k : Space3) (hk : ¬(δ/L n ≤ ‖k‖ ∧ ‖k‖ ≤ M/L n)) : q k = 0 := by
    funext i
    simp [q, freeFlight, hgzero k hk]
  have hnorm (u : Amp) (he : normAmp u = normAmp g) (hu : Amplitude u) : ‖shift u‖ ≤ L n*N := by
    have hb := shift_bound hu
    have hn := normAmp_strength hL hz.1 1
    rw [mul_one, abs_of_pos hL] at hn
    have hn' : normAmp g = L n * normAmp f := by simpa only [g, f] using hn
    rw [he, hn'] at hb
    exact hb.trans_eq (by dsimp only [N]; ring)
  have hWordₙ := hWord hL B g hg T N hN (shift_support hg hgzero) (shift_support hq hqzero)
    (hnorm g rfl hg) (hnorm q (normAmp_flight t g) hq)
  obtain ⟨v₁, hv₁, hW⟩ := hWordₙ
  obtain ⟨hv₀, a, ha, hwave, hzero⟩ := rareReturn_gapNonlinear_free_jet A S B hx z hz hscalar T hL
  have hvEq : v₁ = a := hv₁.unique ha
  obtain ⟨phase, hPhase, hWb⟩ := hW (b n)
  rw [hvEq, hv₀] at hWb
  refine ⟨a, phase, hPhase, hwave, hzero, ?_⟩
  obtain ⟨u, hu, hNu⟩ := hWb
  exact ⟨u, hu, hNu.trans hPriceₙ⟩

end QG.Scalar.Fields
