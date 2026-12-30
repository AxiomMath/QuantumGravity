import QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalGapDerivative
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

/-! The first column and its quantitative half-energy graph on the signed
quadratic free-wait word. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private normAmp_flight normAmp_strength shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

variable {H : Hilbert}

private theorem closing_nonlinear_vac_graph (S : Sectors H) (h p : ℝ) :
    Graph ((S.fock h).energy.power p) S.vac S.vac := by
  let F := S.fock h
  change Graph (F.energy.power p) F.o F.o
  rw [charge_power]
  refine (graphCongr _ ((powerMeas p).comp measurable_fst) bbOne.1 ?_).mpr (graphOne _ _)
  filter_upwards [vacuum_charge_ae F] with e he
  simp [he, powerSymbol]

/-- One Wick insertion on each side of the free wait supplies the exact
initial derivative and its half-order energy graph price. -/
theorem rareReturn_closing_quadratic_jet_price (S : Sectors H) (B : WhiteBasis)
    (P Q : WickForm) (K₁ K₂ : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (T : ℝ)
    (hP : P.GraphControl S B (S.fock h).energy K₁)
    (hQ : Q.GraphControl S B (S.fock h).energy K₂) :
    ∃ a, HasDerivAt (fun β => Q.action S B β ((S.fock h).free T (P.action S B β S.vac))) a 0 ∧
      (S.fock h).energy.graphBound (1/2) a (K₁ 1 + K₂ 1) := by
  let F := S.fock h
  let E := F.energy
  let V := (freeOrbit F hh).V (-T, 0)
  have hV (v : H.E) : V v = F.free T v := translations_time F T v
  have hVac : V S.vac = S.vac := vacuum_character F (-T, 0)
  have hE := (S.energyScale hh).nonnegative
  have hVacS : SmoothFamily E (fun _ : ℝ => S.vac) := (S.energyScale hh).vacuum
  obtain ⟨y, _, hy⟩ := hP.smooth_insert hE hVacS
  obtain ⟨z, _, hz⟩ := hQ.smooth_insert hE hVacS
  have hp := hP.insert_bound hE 1 (closing_nonlinear_vac_graph S h 2) (hy (0 : ℝ))
  have hq := hQ.insert_bound hE 1 (closing_nonlinear_vac_graph S h 2) (hz (0 : ℝ))
  let a := Complex.I • (z 0 + V (y 0))
  have hFirst := Cutoffs.fixedDerivative (unitaryOp V) (((P.stone_action S B).2 _ _).mpr (hy (0 : ℝ)))
  change HasDerivAt (fun β => V (P.action S B β S.vac)) (V (Complex.I • y 0)) 0 at hFirst
  have hSecond : HasDerivAt (fun β => Q.action S B β (V (P.action S B 0 S.vac)))
      (Complex.I • z 0) 0 := by
    simpa only [P.action_zero, hVac] using (((Q.stone_action S B).2 _ _).mpr (hz (0 : ℝ)))
  have hJet := moving_action_derivative (Q.action S B)
    (fun w => (Q.continuous_action S B w).continuousAt) hFirst hSecond
  refine ⟨a, by simpa only [hV, Q.action_zero, map_smul, ← smul_add, a] using hJet, ?_⟩
  obtain ⟨y', hy', hyN⟩ := hp
  obtain ⟨z', hz', hzN⟩ := hq
  simp only [Nat.cast_one] at hy' hz'
  rw [S.vac_norm, mul_one] at hyN hzN
  have hyF' : Graph (E.power 1) (F.free T (y 0)) (F.free T y') :=
    boundedPreserves (powerMeas 1) (forwardBB h T) hy'
  rw [← hV, ← hV] at hyF'
  have hSum : Graph (E.power 1) a (Complex.I • (z' + V y')) :=
    graphMem.mpr ((E.power 1).graph.smul_mem _
      ((E.power 1).graph.add_mem (graphMem.mp hz') (graphMem.mp hyF')))
  obtain ⟨u, hu, huN⟩ := powerMono hE (by norm_num : (1/2 : ℝ) ≤ 1) hSum
  refine ⟨u, hu, huN.trans ?_⟩
  rw [norm_smul, Complex.norm_I, one_mul]
  rw [add_comm (K₁ 1)]
  rw [← V.norm_map y'] at hyN
  exact (norm_add_le _ _).trans (add_le_add hzN hyN)

variable {c : Constants} {x : Realized c}

/-- The aperture and size assumptions for both signed original kicks on a
fixed annulus. The positive laboratory scale cancels the explicit loss
of the annular quadratic graph. -/
private theorem closing_nonlinear_lab_inputs {f : Amp} (hf : Amplitude f)
    {δ R : ℝ} (hfSupp : ∀ k, ‖k‖ ∉ Set.Icc δ R → f k = 0)
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let g := L • dilate L f
    let q := freeFlight (L*T) g
    Amplitude g ∧ Amplitude q ∧
    (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → g k = 0) ∧
    (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → q k = 0) ∧
    ‖shift g‖ ≤ L * (2*normAmp f) ∧ ‖shift q‖ ≤ L * (2*normAmp f) := by
  intro g q
  have hg : Amplitude g := line_valid (dilate_valid hL hf) L
  have hq : Amplitude q := freeFlight_valid _ hg
  have hgs (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)) : g k = 0 := by
    have h : ‖L • k‖ ∉ Set.Icc δ R := by
      intro h'
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le] at h'
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using h'.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using h'.2)⟩
    funext i
    simp [g, dilate, hfSupp _ h]
  have hqs (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)) : q k = 0 := by
    funext i
    simp [q, freeFlight, hgs k hk]
  have hgn : normAmp g = L*normAmp f := by
    simpa only [g, mul_one, abs_of_pos hL] using normAmp_strength hL hf 1
  have hn {u : Amp} (hu : Amplitude u) (he : normAmp u = normAmp g) : ‖shift u‖ ≤ L*(2*normAmp f) := by
    refine (shift_bound hu).trans_eq ?_
    rw [he, hgn]
    ring
  exact ⟨hg, hq, hgs, hqs, hn hg rfl, hn hq (normAmp_flight _ g)⟩

/-- The zero jet of the signed bare word has a subpower graph bound, on the
original comoving carrier and the same annular input. -/
theorem rareReturn_closing_nonlinear_bare_jet (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) :
    ∃ E : ℝ → ℝ, subpower atTop id E 0 ∧ ∀ {L : ℝ}, 0 < L →
      let g := L • dilate L (amplitude c.hbar z)
      let t := L*T
      let q := freeFlight t g
      let τ := -1 / c.hbar
      let F := S.fock c.hbar
      ∃ a, HasDerivAt (fun β => (S.scaling L).symm
          ((A.form (shift q)).quadraticPart.action S B ((-τ)*β)
            (F.free t ((A.form (shift g)).quadraticPart.action S B (τ*β) S.vac)))) a 0 ∧
        (S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
          (rareShearFilter x.θ.boundary.cut.cut L) 0) ∧
        (∀ m, m ≠ 2 → S.wave m a =ᵐ[volume] 0) ∧
        F.energy.graphBound (1/2) a (E L) := by
  obtain ⟨δ, M, hδ, hδM, hfSupp⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  let f := amplitude c.hbar z
  let τ := -1 / c.hbar
  let N := 2*normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  obtain ⟨C, hC, hControl⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  let H L := rareReturn_annularLog δ L
  let r L := δ/(2*H L)
  let R L := 2*(1+M)*H L
  let cost L (m : ℕ) := C m * ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R L+1)^3)*R L / Real.sqrt ((r L)^3)
  let D (L : ℝ) := ∑ m ∈ Finset.range 4, cost L m * (|τ| * N)
  have hD : subpower atTop id D 0 := (rareReturn_gapNonlinear_free_coefficients C 0 τ N hδ hM).1
  refine ⟨fun L => 2*D L, radialSubpower_mul (radialSubpower_const 2) hD, ?_⟩
  intro L hL g t q τ' F
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hfSupp T hL
  let U := dilationFrame hL
  let P := (A.form (shift ((τ : ℂ) • g))).quadraticPart
  let Q := (A.form (shift (((-τ : ℝ) : ℂ) • q))).quadraticPart
  let Cg m := cost L m / L * ‖shift ((τ : ℂ) • g)‖
  let Cq m := cost L m / L * ‖shift (((-τ : ℝ) : ℂ) • q)‖
  have hSupp {u : Amp} (hu : Amplitude u) (σ : ℝ)
      (hsupport : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → u k = 0) :
      ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift (σ • u)) k = 0 := by
    apply shift_support (line_valid hu σ)
    intro k hk
    simp only [Pi.smul_apply, hsupport k hk, smul_zero]
  have hP : (P.pullback U).GraphControl S B F.energy Cg := by
    convert hControl hL (shift ((τ : ℂ) • g)) B (hSupp hg τ hgs) using 2
    dsimp only [Cg, cost, r, R, H]
    ring
  have hQ : (Q.pullback U).GraphControl S B F.energy Cq := by
    convert hControl hL (shift (((-τ : ℝ) : ℂ) • q)) B (hSupp hq (-τ) hqs) using 2
    dsimp only [Cq, cost, r, R, H]
    ring
  have hCov (β : ℝ) :
      (S.scaling L).symm (((A.form (shift q)).quadraticPart).action S B ((-τ')*β)
        (F.free t (((A.form (shift g)).quadraticPart).action S B (τ'*β) S.vac))) =
      (Q.pullback U).action S B β (F.free T ((P.pullback U).action S B β S.vac)) := by
    have hPc := WickForm.action_dilation S B hL (P.pullback U) P (fun _ _ => rfl) (fun _ => rfl) rfl β S.vac
    change (S.scaling L) ((P.pullback U).action S B β S.vac) =
      (A.form (shift ((τ : ℂ) • g))).quadraticPart.action S B β ((S.scaling L) S.vac) at hPc
    rw [S.scaling_vac hL, A.wick_quadratic_smul S B hg, mul_comm β τ] at hPc
    have hQb (u : x.H.E) : Q.action S B β u =
        ((A.form (shift q)).quadraticPart).action S B ((-τ)*β) u := by
      change (A.form (shift (((-τ : ℝ) : ℂ) • q))).quadraticPart.action S B β u = _
      rw [A.wick_quadratic_smul S B hq, mul_comm β (-τ)]
    rw [show τ' = τ from rfl]
    rw [← hPc, show t = L*T from rfl, S.free_scaling c.quantum hL, ← hQb,
      WickForm.action_pullback_dilation S B hL]
  obtain ⟨a, hj, hjN⟩ := rareReturn_closing_quadratic_jet_price S B (P.pullback U) (Q.pullback U)
    Cg Cq c.quantum T hP hQ
  rw [← funext hCov] at hj
  obtain ⟨_, a', ha', haw, ha₀⟩ := rareReturn_gapNonlinear_free_jet A S B hx z hz hs T hL
  have ha : a = a' := hj.unique ha'
  refine ⟨a, hj, ?_, ?_, ?_⟩
  · rw [ha]; exact haw
  · rw [ha]; exact ha₀
  · obtain ⟨u, hu, huN⟩ := hjN
    refine ⟨u, hu, huN.trans ?_⟩
    have hH : 0 < H L := zero_lt_one.trans_le (le_max_left _ _)
    have hCost (m : ℕ) : 0 ≤ cost L m := by dsimp only [cost, r, R]; positivity [hC m]
    have hBound {v : Amp} (hv : Amplitude v) {σ : ℝ} (hσ : |σ| = |τ|)
        (hvN : ‖shift v‖ ≤ L*N) : cost L 1 / L * ‖shift ((σ : ℂ) • v)‖ ≤ D L := by
      rw [shift_smul σ hv, norm_smul, Real.norm_eq_abs, hσ]
      calc
        _ ≤ cost L 1 / L * (|τ| * (L*N)) := by gcongr; positivity [hCost 1]
        _ = cost L 1 * (|τ| * N) := by field_simp
        _ ≤ D L := Finset.single_le_sum (f := fun m => cost L m * (|τ| * N))
          (fun m _ => by positivity [hCost m]) (by decide : 1 ∈ Finset.range 4)
    have hCg : Cg 1 ≤ D L := hBound hg (σ := τ) rfl hNg
    have hCq : Cq 1 ≤ D L := hBound hq (abs_neg _) hNq
    exact (add_le_add hCg hCq).trans_eq (by ring)

end QG.Scalar.Fields
