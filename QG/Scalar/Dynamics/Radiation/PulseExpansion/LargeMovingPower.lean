import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCut
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerCut

/-! Finite colour approximation on the moving power-small columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private movingPowerCentre_lab movingPowerCentre_square
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ}

/-- The reference family is fixed before the label bounds, rate and incident graph order. -/
def PulseColourApproxPower (S : Sectors x.H) (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op x.H)
    (T : ℕ → Fin 2 → (((S.fock c.hbar).energy.power 253).domain →ₗ[ℂ] x.H.E)) (δ : ℝ) : Prop :=
  ∀ (A : ℕ → ℝ) (j p₀ : ℕ), ∃ p : ℕ, p₀ ≤ p ∧
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ i {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
        (S.fock c.hbar).energy.graphBound p v (B*(L^(181/200:ℝ))^p) →
        ∀ {y}, MovingPowerCentre c L A δ y →
        let u := S.scaling L (S.displacement (L • toAmp c y) v)
        ∃ hu : u ∈ ((S.fock c.hbar).energy.power 253).domain,
          ‖idealColourFinitePrefix w S U i M k u - T M i ⟨u,hu⟩‖ ≤ L^(-(j:ℝ))*B

set_option maxHeartbeats 1600000 in
/-- The original reference rows give rapid approximation also on the power-small columns. -/
theorem pulseColour_approx_power
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (S : Sectors x.H) (U : Fin 2 → ℕ → ℕ → Op x.H)
    (hRows : ∀ (i : Fin 2) (k n : ℕ), IdealColourCutRow P R ρ w S ((2*w.C₁+1)*((k : ℝ)+1))
      n (w.cap n) (w.F n) (U i k n)) :
    let E := (S.fock c.hbar).energy
    ∃ (V : ℕ → ℕ → Op x.H) (T : ℕ → Fin 2 → ((E.power 253).domain →ₗ[ℂ] x.H.E)),
      (∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
        IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
          (idealColourCutReferenceProfile w d n) (V k n)) ∧
      (∀ M i (u : (E.power 253).domain),
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (u : x.H.E))
          atTop (𝓝 (T M i u))) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/8 → PulseColourApproxPower S w U T δ := by
  intro E
  obtain ⟨V,C,hC,hV,hCap,hZero⟩ := idealColourCut_installed_prefix_power P R hρ hρ₀ hρ₁ w hw S U hRows
  choose T b hb hlim hT hRate using
    idealColourUncut_prefix_limit_colours P R hρ hρ₀ hρ₁ w S V hV
  refine ⟨V,T,hV,hT,?_⟩
  intro δ hδ hδ' A j p₀
  let a := p₀+200*(j+503)
  let p := 252+a
  have hp : 253 ≤ (p:ℝ) := by
    have : 253 ≤ p := by dsimp only [p,a]; omega
    exact_mod_cast this
  have hp' : (p:ℝ) = 252+(a:ℝ) := by simp [p]
  have hOrder : 200*((j+503)+1) ≤ p := by dsimp only [p,a]; omega
  have hExp : (p:ℝ)-2*(a:ℝ) ≤ -((j:ℝ)+2) := by
    have : 252+(j+2) ≤ a := by dsimp only [a]; omega
    have h : (252:ℝ)+((j:ℝ)+2) ≤ a := by exact_mod_cast this
    linarith
  refine ⟨p, by dsimp only [p,a]; omega, ?_⟩
  obtain ⟨K,hK,hLab⟩ := movingPowerCentre_lab (c := c) S A p
  let F := (2:ℝ)^251*C*K + C*(2:ℝ)^250
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop F,
    movingPowerCentre_square S c A hδ hδ' (j+503), hZero hδ]
    with L hL hF hSquare hSame
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hR : L^(181/200:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num : (181/200:ℝ) ≤ 1)
  intro M
  have hKlim : Tendsto (fun k => b M k * (K*L^p)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hlim M).mul_const (K*L^p)
  filter_upwards [hKlim.eventually_le_const (Real.rpow_pos_of_pos hL₀ (-((j:ℝ)+1)))]
    with k hk
  intro i v B hv hTop y hy u
  have hB := (norm_nonneg _).trans hv
  obtain ⟨z,hz,hn⟩ := id hTop
  obtain ⟨s,hs,hsN⟩ : E.graphBound p u (K*L^p*B) :=
    hLab hL₁ hy hv ⟨z,hz,hn.trans (by gcongr)⟩
  obtain ⟨t,ht,htN⟩ := powerMono (S.energyScale c.quantum).nonnegative hp hs
  refine ⟨ht.choose,?_⟩
  have hQ := hSquare hy hOrder hv hTop
  rw [Nat.cast_add, Nat.cast_ofNat] at hQ
  let Δ := idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k
  have hs' : Graph (E.power (252+(a:ℝ))) u s := by
    rw [← hp']
    exact hs
  have hSplit := idealColourCut_split_bound S Δ hC (fun D hD => hCap D hD i M k)
    (sq_nonneg L) (L^(-δ))
    (fun v he hq => sub_eq_zero.mpr (hSame i M k v he hq)) a hs'
  have hEnergy : (1+L^2)^(-(a:ℝ))*‖s‖ ≤ K*(L^(-((j:ℝ)+2))*B) := by
    have hWeight : (1+L^2)^(-(a:ℝ)) ≤ L^(-2*(a:ℝ)) := by
      calc
        _ ≤ (L^2)^(-(a:ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hL₀) (by linarith)
            (neg_nonpos.mpr (Nat.cast_nonneg a))
        _ = _ := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL₀.le]
          norm_num
    calc
      _ ≤ L^(-2*(a:ℝ))*(K*L^p*B) :=
        mul_le_mul hWeight hsN (norm_nonneg _) (by positivity)
      _ = K*(L^((p:ℝ)-2*(a:ℝ))*B) := by
        rw [← Real.rpow_natCast L p, show (p:ℝ)-2*(a:ℝ) = -2*(a:ℝ)+(p:ℝ) by ring,
          Real.rpow_add hL₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL₁ hExp) hB) (zero_le_one.trans hK)
  have hSquareTail :
      (1+L^2)^250 * ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-δ))) u‖ ≤
        (2:ℝ)^250*(L^(-((j:ℝ)+2))*B) := by
    calc
      _ ≤ (2*L^2)^250 * (L^(-((j:ℝ)+503))*B) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ hL₁ (n := 2)]) 250)
          hQ (norm_nonneg _) (by positivity)
      _ = (2:ℝ)^250*(L^(-((j:ℝ)+3))*B) := by
        rw [mul_pow, ← pow_mul, show (2*250:ℕ) = 500 by decide, ← Real.rpow_natCast L 500]
        rw [mul_assoc, ← mul_assoc (L^((500:ℕ):ℝ)), ← Real.rpow_add hL₀]
        congr 3
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)) hB) (by positivity)
  have hRescale : L*(L^(-((j:ℝ)+2))*B) = L^(-((j:ℝ)+1))*B := by
    rw [← mul_assoc]
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀, show 1 + -((j:ℝ)+2) = -((j:ℝ)+1) by ring]
  have hFirst : ‖Δ u‖ ≤ L^(-((j:ℝ)+1))*B := calc
    _ ≤ (2:ℝ)^251*C*((1+L^2)^(-(a:ℝ))*‖s‖) +
        C*((1+L^2)^250 * ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-δ))) u‖) :=
      by simpa only [mul_assoc] using hSplit
    _ ≤ (2:ℝ)^251*C*(K*(L^(-((j:ℝ)+2))*B)) + C*((2:ℝ)^250*(L^(-((j:ℝ)+2))*B)) :=
      add_le_add (mul_le_mul_of_nonneg_left hEnergy
        (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 251) hC))
        (mul_le_mul_of_nonneg_left hSquareTail hC)
    _ = F*(L^(-((j:ℝ)+2))*B) := by dsimp only [F]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hF (by positivity)).trans_eq hRescale
  have hSecond := hRate M i k ⟨u,ht.choose⟩ ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (idealColourCutReferencePrefix w S V i M k u) _).trans
    ((add_le_add hFirst (hSecond.trans (show b M k * ‖t‖ ≤ L^(-((j:ℝ)+1))*B from ?_))).trans ?_)
  · exact (mul_le_mul_of_nonneg_left (htN.trans hsN) (hb M k)).trans
      ((mul_assoc (b M k) (K*L^p) B).ge.trans (mul_le_mul_of_nonneg_right hk hB))
  · rw [← two_mul]
    calc
      _ ≤ L*(L^(-((j:ℝ)+1))*B) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by
        rw [← mul_assoc]
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀, show 1 + -((j:ℝ)+1) = -(j:ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
