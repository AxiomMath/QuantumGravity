import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearFreeJet
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-! The positive vacuum overlap of the exact centered free-wait word. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

variable {H : Hilbert}

/-- Fix the common scalar by making the vacuum overlap positive wherever
   it is nonzero. The value on zero overlap can be chosen arbitrarily. -/
def vacuumPositive (Ω u : H.E) : H.E :=
  (if ⟪Ω,u⟫_ℂ = 0 then 1 else (‖⟪Ω,u⟫_ℂ‖ : ℂ) / ⟪Ω,u⟫_ℂ) • u

private theorem vacuumPositive_smul (Ω u : H.E) {p : ℂ} (hp : ‖p‖ = 1) :
    vacuumPositive Ω (p • u) = vacuumPositive Ω u ∨ ⟪Ω,u⟫_ℂ = 0 := by
  by_cases h : ⟪Ω,u⟫_ℂ = 0
  · exact Or.inr h
  left
  have hp₀ : p ≠ 0 := by intro he; simp [he] at hp
  simp only [vacuumPositive, inner_smul_right, mul_ne_zero hp₀ h, h, ite_false,
    norm_mul, hp, one_mul, smul_smul]
  congr 1
  field_simp

/-- A quadratic remainder up to a phase gives a quadratic remainder in
   the phase with positive vacuum overlap. The graph may have any fixed
   weight dominating Hilbert norm. -/
private theorem vacuumPositive_graph_remainder {A : PartialOp H} {Ω a a' u z : H.E}
    (hΩ : ‖Ω‖ = 1) (hVac : Graph A Ω Ω) (ha : ⟪Ω,a⟫_ℂ = 0) (ha' : Graph A a a')
    (hDom : ∀ v w, Graph A v w → ‖v‖ ≤ ‖w‖) {b R : ℝ}
    (hz : Graph A (u - (Ω + (b : ℂ) • a)) z) (hR : ‖z‖ ≤ R) (hSmall : R < 1) :
    ⟪Ω, u⟫_ℂ ≠ 0 ∧
    (0 < (⟪Ω, vacuumPositive Ω u⟫_ℂ).re ∧ (⟪Ω, vacuumPositive Ω u⟫_ℂ).im = 0) ∧
    ∃ y, Graph A (vacuumPositive Ω u - (Ω + (b : ℂ) • a)) y ∧
      ‖y‖ ≤ (1 + 2*(1 + |b| * ‖a'‖))*R := by
  let w := u - (Ω + (b : ℂ) • a)
  let v := ⟪Ω,u⟫_ℂ
  have hvac : ⟪Ω,Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have hv : v - 1 = ⟪Ω,w⟫_ℂ := by
    simp only [v, w, inner_sub_right, inner_add_right, inner_smul_right, ha, mul_zero, add_zero, hvac]
  have hvR : ‖v - 1‖ ≤ R := by
    rw [hv]
    exact (norm_inner_le_norm Ω w).trans (by rw [hΩ, one_mul]; exact (hDom _ _ hz).trans hR)
  have hv₀ : v ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, norm_one] at hvR
    exact hSmall.not_ge hvR
  let σ := (‖v‖ : ℂ) / v
  have hNorm : ‖σ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), div_self (norm_ne_zero_iff.mpr hv₀)]
  have hσv : σ * v = (‖v‖ : ℂ) := div_mul_cancel₀ _ hv₀
  have hPos : ⟪Ω, vacuumPositive Ω u⟫_ℂ = (‖v‖ : ℂ) := by
    simp only [vacuumPositive, ← show v = ⟪Ω,u⟫_ℂ from rfl, hv₀, ite_false,
      inner_smul_right]
    exact hσv
  have hPhase : ‖σ - 1‖ ≤ 2*R := by
    have he : σ - 1 = σ * (1-v) + ((‖v‖ : ℂ) - 1) := by
      rw [mul_sub, mul_one, hσv]
      ring
    have hAbs : ‖((‖v‖ : ℂ) - 1)‖ ≤ R := by
      have hle := (abs_norm_sub_norm_le v (1 : ℂ)).trans hvR
      rw [norm_one] at hle
      simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        using hle
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hNorm, one_mul, norm_sub_rev 1 v, two_mul]
    exact add_le_add hvR hAbs
  have hLin : Graph A (Ω + (b : ℂ) • a) (Ω + (b : ℂ) • a') :=
    graphMem.mpr (A.graph.add_mem (graphMem.mp hVac) (A.graph.smul_mem _ (graphMem.mp ha')))
  have hSum := graphMem.mpr (A.graph.add_mem (A.graph.smul_mem σ (graphMem.mp hz))
    (A.graph.smul_mem (σ-1) (graphMem.mp hLin)))
  refine ⟨hv₀, ?_, σ • z + (σ-1) • (Ω + (b : ℂ) • a'), ?_, ?_⟩
  · rw [hPos, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨norm_pos_iff.mpr hv₀, rfl⟩
  · convert hSum using 1
    change vacuumPositive Ω u - (Ω + (b : ℂ) • a) =
      σ • (u - (Ω + (b : ℂ) • a)) + (σ-1) • (Ω + (b : ℂ) • a)
    rw [show vacuumPositive Ω u = σ • u by simp only [vacuumPositive, hv₀, ite_false, σ, v],
      smul_sub, sub_smul, one_smul]
    abel
  · calc
      _ ≤ ‖σ • z‖ + ‖(σ-1) • (Ω + (b : ℂ) • a')‖ := norm_add_le _ _
      _ ≤ R + (2*R)*(1 + |b| * ‖a'‖) := by
        simp only [norm_smul, hNorm, one_mul]
        refine add_le_add hR (mul_le_mul hPhase ?_ (norm_nonneg _) (by linarith [norm_nonneg z]))
        simpa only [hΩ, norm_smul, Complex.norm_real, Real.norm_eq_abs] using
          norm_add_le Ω ((b : ℂ) • a')
      _ = _ := by ring

theorem vacuumPositive_derivative_of_quadratic {A : PartialOp H} {Ω a a' : H.E}
    {v : ℝ → H.E} (hΩ : ‖Ω‖ = 1) (hVac : Graph A Ω Ω) (ha : ⟪Ω,a⟫_ℂ = 0)
    (ha' : Graph A a a') (hDom : ∀ v w, Graph A v w → ‖v‖ ≤ ‖w‖) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ b in 𝓝 0, ∃ p : ℂ, ‖p‖ = 1 ∧ ∃ w,
      Graph A (p • v b - (Ω + (b : ℂ) • a)) w ∧ ‖w‖ ≤ K*b^2) :
    let V (b : ℝ) := vacuumPositive Ω (v b)
    (∀ᶠ b in 𝓝 0, (0 < (⟪Ω,V b⟫_ℂ).re ∧ (⟪Ω,V b⟫_ℂ).im = 0) ∧
      ∃ w, Graph A (V b - (Ω + (b : ℂ) • a)) w ∧
        ‖w‖ ≤ (1 + 2*(1 + ‖a'‖))*K*b^2) ∧
    HasDerivAt V a 0 ∧ ∃ Z : ℝ → H.E, (∀ᶠ b in 𝓝 0, Graph A (V b) (Z b)) ∧
      HasDerivAt Z a' 0 := by
  classical
  intro V
  let C := (1 + 2*(1 + ‖a'‖))*K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : ∀ᶠ b : ℝ in 𝓝 0, K*b^2 < 1 := by
    apply ContinuousAt.eventually_lt (g := fun _ => (1 : ℝ)) <;> (try fun_prop)
    simp
  have hU : ∀ᶠ b : ℝ in 𝓝 0, |b| < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < (1 : ℝ) by norm_num)] with b hb
    simpa [Metric.mem_ball, Real.dist_eq] using hb
  have hStrong : ∀ᶠ b in 𝓝 0, (0 < (⟪Ω,V b⟫_ℂ).re ∧ (⟪Ω,V b⟫_ℂ).im = 0) ∧
      ∃ w, Graph A (V b - (Ω + (b : ℂ) • a)) w ∧ ‖w‖ ≤ C*b^2 := by
    filter_upwards [hB, hU, h] with b hb hu he
    obtain ⟨p, hp, w, hw, hwN⟩ := he
    obtain ⟨hn, hPos, u, hh, huN⟩ := vacuumPositive_graph_remainder hΩ hVac ha ha' hDom hw hwN hb
    have hO : ⟪Ω,v b⟫_ℂ ≠ 0 := by intro he; exact hn (by rw [inner_smul_right, he, mul_zero])
    have hV : vacuumPositive Ω (p • v b) = V b := (vacuumPositive_smul Ω (v b) hp).resolve_right hO
    rw [hV] at hPos hh
    refine ⟨hPos, u, hh, huN.trans ?_⟩
    dsimp [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      have hMul := mul_le_mul_of_nonneg_right hu.le (norm_nonneg a')
      nlinarith only [hMul]) (by positivity)
  have hLift : ∀ᶠ b in 𝓝 0, ∃ y, Graph A (V b) y ∧ ‖y - (Ω + (b : ℂ) • a')‖ ≤ C*b^2 := by
    filter_upwards [hStrong] with b hb
    obtain ⟨w, hw, hwN⟩ := hb.2
    have hl : Graph A (Ω + (b : ℂ) • a) (Ω + (b : ℂ) • a') :=
      graphMem.mpr (A.graph.add_mem (graphMem.mp hVac) (A.graph.smul_mem _ (graphMem.mp ha')))
    refine ⟨w + (Ω + (b : ℂ) • a'), ?_, by rwa [add_sub_cancel_right]⟩
    have hg := graphMem.mpr (A.graph.add_mem (graphMem.mp hw) (graphMem.mp hl))
    simpa only [sub_add_cancel] using hg
  let Z (b : ℝ) : H.E := if hb : V b ∈ A.domain then A ⟨V b,hb⟩ else 0
  have hZ : ∀ᶠ b in 𝓝 0, Graph A (V b) (Z b) ∧ ‖Z b - (Ω + (b : ℂ) • a')‖ ≤ C*b^2 := by
    filter_upwards [hLift] with b hb
    obtain ⟨y, hy, hyN⟩ := hb
    have he : Z b = y := by
      dsimp [Z]
      rw [dite_eq_left hy.choose]
      exact hy.choose_spec
    exact he ▸ ⟨hy, hyN⟩
  have hDeriv {W : ℝ → H.E} {d : H.E}
      (hW : ∀ᶠ b in 𝓝 0, ‖W b - (Ω + (b : ℂ) • d)‖ ≤ C*b^2) : HasDerivAt W d 0 := by
    have hZero : W 0 = Ω := by
      have h₀ := mem_of_mem_nhds (s := {b : ℝ | ‖W b - (Ω + (b : ℂ) • d)‖ ≤ C*b^2}) hW
      change ‖W 0 - (Ω + ((0 : ℝ) : ℂ) • d)‖ ≤ C*(0 : ℝ)^2 at h₀
      exact sub_eq_zero.mp (by simpa using h₀)
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hW, Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε/(C+1) by positivity)] with b hb hr
    have hr' : |b| < ε/(C+1) := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hM : C*|b| ≤ ε := by
      have hle := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hr'
      nlinarith [abs_nonneg b]
    simpa only [zero_add, hZero, ← sub_sub, ← Complex.coe_smul, Real.norm_eq_abs] using
      hb.trans (calc
        C*b^2 = (C*|b|)*|b| := by rw [← sq_abs b, pow_two]; ring
        _ ≤ ε*|b| := mul_le_mul_of_nonneg_right hM (abs_nonneg _))
  refine ⟨hStrong, hDeriv ?_, Z, hZ.mono fun _ hb => hb.1, hDeriv (hZ.mono fun _ hb => hb.2)⟩
  filter_upwards [hStrong] with b hb
  obtain ⟨w, hw, hwN⟩ := hb.2
  exact (hDom _ _ hw).trans hwN

open private normAmp_flight normAmp_strength shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private smooth_fixed_free from QG.Scalar.Fields.Returns.Closing.RareReturnWickControl

variable {c : Constants} {x : Realized c}

/-- At fixed cutoff, the derivative of the two comoving quadratic factors has
   a half-order graph image. This uses the graph of the product at unit strength
   and the signed Taylor estimate on the same product. -/
private theorem quadratic_product_derivative_half (S : Sectors x.H) (B : WhiteBasis)
    (P Q : WickForm) (K₁ K₂ : ℕ → ℝ) (T : ℝ)
    (hP : P.GraphControl S B (S.fock c.hbar).energy K₁)
    (hQ : Q.GraphControl S B (S.fock c.hbar).energy K₂) {a : x.H.E}
    (ha : HasDerivAt (fun b => Q.action S B b ((S.fock c.hbar).free T
      (P.action S B b S.vac))) a 0) :
    ∃ y, Graph ((S.fock c.hbar).energy.power (1/2)) a y := by
  let F := S.fock c.hbar
  let E := F.energy
  let w (b : ℝ) := Q.action S B b (F.free T (P.action S B b S.vac))
  have hE := (S.energyScale c.quantum).nonnegative
  have hVac : SmoothFamily E (fun _ : ℝ => S.vac) := (S.energyScale c.quantum).vacuum
  have hSmooth : SmoothFamily E w := hQ.smooth_action hE continuous_id
    (smooth_fixed_free F T (hP.smooth_action hE continuous_id hVac))
  obtain ⟨y, _, hy⟩ := hSmooth.power hE (by norm_num : (0 : ℝ) ≤ 1/2)
  let D := ∑ k ∈ Finset.range 4, (K₁ k + K₂ k)
  have hNonneg (k : ℕ) : 0 ≤ K₁ k + K₂ k := add_nonneg (hP.nonneg k) (hQ.nonneg k)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => hNonneg _
  have hB (k : ℕ) (hk : k ≤ 3) : K₁ k + K₂ k ≤ D :=
    Finset.single_le_sum (f := fun k => K₁ k + K₂ k) (fun k _ => hNonneg k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  obtain ⟨d, hd, hR⟩ := rareReturn_quadratic_product_taylor S B P Q K₁ K₂ c.quantum T hP hQ D hD
    (fun k hk => (le_add_of_nonneg_right (hQ.nonneg k)).trans (hB k hk))
    (fun k hk => (le_add_of_nonneg_left (hP.nonneg k)).trans (hB k hk))
  obtain ⟨u, hu, _⟩ := hR 1
  have hdA : d = a := hd.unique ha
  change Graph (E.power (1/2)) (w 1 - (w 0 + ((1 : ℝ) : ℂ) • d)) u at hu
  rw [hdA, Complex.ofReal_one, one_smul] at hu
  refine ⟨y 1 - y 0 - u, ?_⟩
  convert graphMem.mpr ((E.power (1/2)).graph.sub_mem
    ((E.power (1/2)).graph.sub_mem (graphMem.mp (hy 1)) (graphMem.mp (hy 0)))
    (graphMem.mp hu)) using 1
  change a = (w 1 - w 0) - (w 1 - (w 0 + a))
  abel

/-- The literal centered free-wait two-kick word, given positive vacuum
   overlap, has the already identified bare pair as its first derivative.
   Its lift to each weighted graph through the half-energy endpoint has the
   corresponding derivative and a signed local quadratic remainder. The
   pointwise Taylor and cubic prices transfer to the positive vacuum phase
   whenever their sum is less than one. -/
theorem rareReturn_centered_free_positive_derivative (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) {j : ℝ} (hj : j ∈ Icc (0 : ℝ) 1) :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let τ := -1 / c.hbar
    let X := configuration ((A.form (shift q)).drift (-τ)) +
      freeFlight t (configuration ((A.form (shift g)).drift τ))
    let F := S.fock c.hbar
    let V (b : ℝ) := vacuumPositive S.vac ((S.scaling L).symm
      ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm
        (A.W S B (-((b : ℂ) • q)) (F.free t (A.W S B ((b : ℂ) • g) S.vac)))))
    ∃ (a a' : x.H.E) (K D M : ℝ), 0 ≤ K ∧ 0 ≤ D ∧ 0 ≤ M ∧
      (S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
        (rareShearFilter x.θ.boundary.cut.cut L) 0) ∧
      (∀ n, n ≠ 2 → S.wave n a =ᵐ[volume] 0) ∧
      Graph (F.energy.power (j/2)) a a' ∧
      HasDerivAt V a 0 ∧
      (∀ᶠ b in 𝓝 0, (0 < (⟪S.vac,V b⟫_ℂ).re ∧ (⟪S.vac,V b⟫_ℂ).im = 0) ∧
        F.energy.graphBound (j/2) (V b - (S.vac + (b : ℂ) • a)) (K*b^2)) ∧
      (∀ b, let B₃ := |b| * (L*b^2) * M
        let R := 2*D^2*Real.exp (2*D*|b|)*b^2 + B₃*Real.exp B₃*Real.exp (2*D*|b|)
        R < 1 → (0 < (⟪S.vac,V b⟫_ℂ).re ∧ (⟪S.vac,V b⟫_ℂ).im = 0) ∧
          F.energy.graphBound (j/2) (V b - (S.vac + (b : ℂ) • a))
            ((1 + 2*(1 + |b| * ‖a'‖))*R)) ∧
      ∃ Z : ℝ → x.H.E, (∀ᶠ b in 𝓝 0, Graph (F.energy.power (j/2)) (V b) (Z b)) ∧
        HasDerivAt Z a' 0 := by
  intro t g q τ X F V
  let f := amplitude c.hbar z
  obtain ⟨δ, M, hδ, hδM, hfz⟩ := hz.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  let N := 2*normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) L
  have hq : Amplitude q := freeFlight_valid t hg
  have hgzero (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : g k = 0 := by
    have hk' : ‖L • k‖ ∉ Icc δ M := by
      intro hp
      rw [mem_Icc, norm_smul, Real.norm_of_nonneg hL.le] at hp
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hp.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hp.2)⟩
    have hz' := hfz (L • k) hk'
    funext i
    simp [g, dilate, hz']
  have hqzero (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : q k = 0 := by
    funext i
    simp [q, freeFlight, hgzero k hk]
  have hnorm (u : Amp) (he : normAmp u = normAmp g) (hu : Amplitude u) : ‖shift u‖ ≤ L*N := by
    have hn := normAmp_strength hL hz.1 1
    rw [mul_one, abs_of_pos hL] at hn
    have hng : normAmp g = L*normAmp f := by simpa only [g, f] using hn
    exact (shift_bound hu).trans_eq (by rw [he, hng]; dsimp only [N]; ring)
  obtain ⟨C, hC, K₀, hK₀, hWord⟩ := rareReturn_centered_free_word_taylor A S hδ hM
  let R₀ := rareReturn_annularLog δ L
  let r := δ/(2*R₀)
  let R := 2*(1+M)*R₀
  let D := ∑ m ∈ Finset.range 4, C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3)*R / Real.sqrt (r^3) * (|τ| * N)
  let M₀ := K₀ * ((1+R)^2 * (1+r^(-3/4 : ℝ))) * R₀^8 * |τ|^2 * N^3
  have hR₀ : 0 ≤ R₀ := zero_le_one.trans (le_max_left _ _)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun m _ => by positivity [hC m]
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  obtain ⟨v₁, hv₁, hRem⟩ := hWord hL B g hg T N hN (shift_support hg hgzero)
    (shift_support hq hqzero) (hnorm g rfl hg) (hnorm q (normAmp_flight t g) hq)
  obtain ⟨hZero, a, ha, haw, ha₀⟩ := rareReturn_gapNonlinear_free_jet A S B hx z hz hs T hL
  have hSame : v₁ = a := hv₁.unique ha
  let P := (A.form (shift ((τ : ℂ) • g))).quadraticPart
  let Q := (A.form (shift ((-τ : ℝ) • q))).quadraticPart
  let U := dilationFrame hL
  let P' := P.pullback U
  let Q' := Q.pullback U
  obtain ⟨_, _, hControl⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  have hsupp {u : Amp} (hu : Amplitude u) (σ : ℝ)
      (hsupport : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → u k = 0) :
      ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift (σ • u)) k = 0 := by
    apply shift_support (line_valid hu σ)
    intro k hk
    simp only [Pi.smul_apply, hsupport k hk, smul_zero]
  have hP := hControl hL (shift ((τ : ℝ) • g)) B (hsupp hg τ hgzero)
  have hQ := hControl hL (shift ((-τ : ℝ) • q)) B (hsupp hq (-τ) hqzero)
  have hCov (b : ℝ) :
      (S.scaling L).symm (((A.form (shift q)).quadraticPart).action S B ((-τ)*b)
        (F.free t (((A.form (shift g)).quadraticPart).action S B (τ*b) S.vac))) =
      Q'.action S B b (F.free T (P'.action S B b S.vac)) := by
    have hPc := WickForm.action_dilation S B hL P' P (fun _ _ => rfl) (fun _ => rfl) rfl b S.vac
    change (S.scaling L) (P'.action S B b S.vac) = P.action S B b ((S.scaling L) S.vac) at hPc
    rw [S.scaling_vac hL] at hPc
    simp only [P, A.wick_quadratic_smul S B hg, mul_comm b τ] at hPc
    have hQb (u : x.H.E) : Q.action S B b u =
        ((A.form (shift q)).quadraticPart).action S B ((-τ)*b) u := by
      simp only [Q, ← Complex.coe_smul, A.wick_quadratic_smul S B hq, mul_comm b (-τ)]
    rw [← hPc, show t = L*T from rfl, S.free_scaling c.quantum hL, ← hQb,
      WickForm.action_pullback_dilation S B hL]
  have hHalf : ∃ y, Graph (F.energy.power (1/2)) a y := by
    apply quadratic_product_derivative_half S B P' Q' _ _ T hP hQ
    rw [← funext hCov]
    exact ha
  let K := 2*D^2*Real.exp 2 + M₀*Real.exp 1*Real.exp 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let v (b : ℝ) := (S.scaling L).symm ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm
    (A.W S B (-((b : ℂ) • q)) (F.free t (A.W S B ((b : ℂ) • g) S.vac))))
  have hE : F.energy.nonnegative := (S.energyScale c.quantum).nonnegative
  have hP₀ : 0 ≤ j/2 := by linarith only [hj.1]
  have hP₁ : j/2 ≤ 1/2 := by linarith only [hj.2]
  let cubic (b : ℝ) := |b| * (L*b^2) * M₀
  let error (b : ℝ) := 2*D^2*Real.exp (2*D*|b|)*b^2 + cubic b * Real.exp (cubic b)*Real.exp (2*D*|b|)
  have hBareTaylor (b : ℝ) : ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∃ y,
      Graph (F.energy.power (j/2)) (phase • v b - (S.vac + (b : ℂ) • a)) y ∧ ‖y‖ ≤ error b := by
    obtain ⟨phase, hPhase, y, hy, hyN⟩ := hRem b
    rw [hSame, hZero] at hy
    simp only [map_smul] at hy
    change Graph (F.energy.power (1/2)) (phase⁻¹ • v b - (S.vac + (b : ℂ) • a)) y at hy
    obtain ⟨y', hy', hyN'⟩ := powerMono hE hP₁ hy
    exact ⟨phase⁻¹, by simp [norm_inv, hPhase], y', hy', hyN'.trans hyN⟩
  have hSmall {u : ℝ → ℝ} (hu : Continuous u) (h₀ : u 0 = 0) : ∀ᶠ b in 𝓝 0, u b < 1 :=
    hu.continuousAt.eventually_lt continuousAt_const (by rw [h₀]; norm_num)
  have hTaylor : ∀ᶠ b in 𝓝 0, ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∃ y,
      Graph (F.energy.power (j/2)) (phase • v b - (S.vac + (b : ℂ) • a)) y ∧ ‖y‖ ≤ K*b^2 := by
    filter_upwards [hSmall (u := fun b => D * |b|) (by fun_prop) (by simp),
      hSmall (u := cubic) (by dsimp [cubic]; fun_prop) (by simp [cubic]),
      hSmall (u := fun b => L * |b|) (by fun_prop) (by simp)] with b hD' hM' hB
    obtain ⟨phase, hPhase, y, hy, hyN⟩ := hBareTaylor b
    refine ⟨phase, hPhase, y, hy, hyN.trans ?_⟩
    calc
      error b ≤ 2*D^2*Real.exp 2*b^2 + (M₀*b^2)*Real.exp 1*Real.exp 2 := by
        have hExp₁ : Real.exp (2*D*|b|) ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          linarith only [hD']
        have hExp₂ : Real.exp (cubic b) ≤ Real.exp 1 := Real.exp_le_exp.mpr hM'.le
        have hStrength : cubic b ≤ M₀*b^2 := by
          rw [show cubic b = (L*|b|)*(M₀*b^2) by dsimp only [cubic]; ring]
          exact (mul_le_mul_of_nonneg_right hB.le (by positivity)).trans_eq (one_mul _)
        have hCubic : 0 ≤ cubic b := by dsimp only [cubic]; positivity
        dsimp only [error]
        gcongr
      _ = K*b^2 := by dsimp only [K]; ring
  have hOrth : ⟪S.vac,a⟫_ℂ = 0 := by
    have he := inner_empty F a S.vac (fun n => vacuum_positive F (n := n))
    have h₀ := ha₀ 0 (by decide)
    rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at h₀
    have hZ : S.wave 0 a 0 default = 0 := congrFun h₀ default
    change F.wave 0 a 0 default = 0 at hZ
    have he' : ⟪a,S.vac⟫_ℂ = 0 := by simpa only [hZ, map_zero, zero_mul] using he
    rw [← inner_conj_symm, he', map_zero]
  obtain ⟨half, hHalf⟩ := hHalf
  obtain ⟨a', ha', _⟩ := powerMono hE hP₁ hHalf
  have hVac : Graph (F.energy.power (j/2)) S.vac S.vac := by
    change Graph (F.energy.power (j/2)) F.o F.o
    rw [charge_power]
    refine (graphCongr _ ((powerMeas (j/2)).comp measurable_fst) bbOne.1 ?_).mpr (graphOne _ _)
    filter_upwards [vacuum_charge_ae F] with p hp
    simp [hp, powerSymbol]
  have hDom (w y : x.H.E) (h : Graph (F.energy.power (j/2)) w y) : ‖w‖ ≤ ‖y‖ := by
    obtain ⟨p, hp, hn⟩ := powerMono hE hP₀ h
    rwa [← (powerZero F.energy _ _).mp hp] at hn
  obtain ⟨hRem', hDeriv, Z, hZ, hZ'⟩ :=
    vacuumPositive_derivative_of_quadratic S.vac_norm hVac hOrth ha' hDom hK hTaylor
  refine ⟨a, a', (1 + 2*(1 + ‖a'‖))*K, D, M₀, by positivity, hD, hM₀, haw, ha₀,
    ha', hDeriv, hRem', ?_, Z, hZ, hZ'⟩
  intro b B₃ R hR
  change error b < 1 at hR
  obtain ⟨p, hp, u, hu, huN⟩ := hBareTaylor b
  obtain ⟨hOverlap, hPos, y, hy, hyN⟩ :=
    vacuumPositive_graph_remainder S.vac_norm hVac hOrth ha' hDom hu huN hR
  have hRaw : ⟪S.vac,v b⟫_ℂ ≠ 0 := by
    intro h
    exact hOverlap (by rw [inner_smul_right, h, mul_zero])
  have hPhase : vacuumPositive S.vac (p • v b) = V b :=
    (vacuumPositive_smul S.vac (v b) hp).resolve_right hRaw
  rw [hPhase] at hPos hy
  exact ⟨hPos, y, hy, hyN⟩

end QG.Scalar.Fields
