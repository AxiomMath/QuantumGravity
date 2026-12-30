import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph

/-! The active graph price and high-active-energy tails for the signed cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private impulse_adjoint_exterior_displacement from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal

variable {H : Hilbert} {c : Constants}

/-- Both orientations of the actual impulse have the shifted price on
the active energy alone. The measurable region may be any enlargement
of the physical annulus. -/
theorem shifted_impulse_active (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) {δ R q ζ K M : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hq : 0 ≤ q) (hζ : 0 < ζ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K* |b| →
      ∀ (B : WhiteBasis) {V : Set Space3} (hV : MeasurableSet V),
        impulseAnnulus δ R L ⊆ V →
        let E := impulseActiveEnergy S c.hbar hV
        let U := a.W S B (dilate L ((L*t) • f))
        let g (e : ℝ) := powerSymbol q (L*b^2+e)
        ∀ {v z : H.E}, Graph (E.mult g) v z →
          (∃ y, Graph (E.mult g) (U v) y ∧ ‖y‖ ≤ C*L^ζ*‖z‖) ∧
          (∃ y, Graph (E.mult g) (U.symm v) y ∧ ‖y‖ ≤ C*L^ζ*‖z‖) := by
  obtain ⟨C₁,hC₁,h₁⟩ := shifted_impulse a S hf hq hζ hK hM
  obtain ⟨C₂,hC₂,h₂⟩ := shifted_impulse_adjoint a S hf hq hζ hK hM
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans (le_max_left _ _), ?_⟩
  intro L b t hL hb ht B V hV hSub E U g v z hz
  let F := (S.fock c.hbar).energy
  let s := L*b^2
  let G (e : ℝ) := powerSymbol q (s + max e 0)
  have hg : Measurable g := (powerMeas q).comp (by fun_prop)
  have hG : Measurable G := (powerMeas q).comp (by fun_prop)
  have hG₁ (e : ℝ) : 1 ≤ ‖G e‖ := by
    have hs : 0 ≤ s := mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)
    have hBase : 1 ≤ 1+(s+max e 0) := by linarith [le_max_right e 0]
    simpa [G, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hBase) q)] using Real.one_le_rpow hBase hq
  have hPosE := impulseActiveEnergy_nonnegative S c.quantum.le hV
  have hPosF := (S.energyScale c.quantum).nonnegative
  have hAgree (A : Spectrum H) (hA : A.nonnegative) (w : H.E) :
      g =ᵐ[A.law w] G := by
    filter_upwards [positiveAE hA w] with e he
    simp [g, G, s, max_eq_left he]
  have hU (u : Amp) (hu : Amplitude u) (huV : ∀ᵐ k ∂volume, k ∈ V → u k = 0) (w : H.E) :
      U (S.displacement u w) = S.displacement u (U w) :=
    impulse_exterior_displacement a S B hδ hR (zero_lt_one.trans_le hL) hf.1 hBand t hu
      (huV.mono fun _ hk hin => hk (hSub hin)) w
  have hD : 0 ≤ C*L^ζ := mul_nonneg
    (zero_le_one.trans (hC₁.trans (le_max_left _ _))) (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hGraph (D : Unitary H H)
      (hDComm : ∀ u : Amp, Amplitude u → (∀ᵐ k ∂volume, k ∈ V → u k = 0) → ∀ w,
        D (S.displacement u w) = S.displacement u (D w))
      {C₀ : ℝ} (hC₀ : C₀ ≤ C)
      (hd : ∀ {w p}, Graph (F.mult g) w p →
        ∃ y, Graph (F.mult g) (D w) y ∧ ‖y‖ ≤ C₀*L^ζ*‖p‖) :
      ∃ y, Graph (E.mult g) (D v) y ∧ ‖y‖ ≤ C*L^ζ*‖z‖ := by
    have hFull {w p} (hp : Graph (F.mult G) w p) :
        ∃ y, Graph (F.mult G) (D w) y ∧ ‖y‖ ≤ C*L^ζ*‖p‖ := by
      obtain ⟨y, hy, hyN⟩ := hd ((graphCongr F hg hG (hAgree F hPosF w)).mpr hp)
      exact ⟨y, (graphCongr F hg hG (hAgree F hPosF (D w))).mp hy,
        hyN.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg (zero_le_one.trans hL) _)) (norm_nonneg _))⟩
    obtain ⟨y, hy, hyN⟩ := impulse_active_graph_of_physical S c.hbar hV D hDComm hG hG₁ hD hFull
      ((graphCongr E hg hG (hAgree E hPosE v)).mp hz)
    exact ⟨y, (graphCongr E hg hG (hAgree E hPosE (D v))).mpr hy, hyN⟩
  exact ⟨hGraph U hU (le_max_left _ _) (h₁ hL hb ht B),
    hGraph U.symm (impulse_adjoint_exterior_displacement S U hU)
      (le_max_right _ _) (h₂ hL hb ht B)⟩

/-- An active-energy graph gives the inverse-power tail on the exact
physical active-energy projection. -/
theorem impulse_active_tail_of_graph (E : Spectrum H)
    {s q d : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hd : 0 ≤ d) {v z : H.E}
    (hz : Graph (E.mult fun e => powerSymbol q (s+e)) v z) :
    ‖E.P (Ioi d) v‖ ≤ (1+s+d)^(-q) * ‖z‖ := by
  let g (e : ℝ) := powerSymbol q (s+e)
  have hg : Measurable g := (powerMeas q).comp (by fun_prop)
  have hP := projectionGraph (measurableSet_Ioi (a := d)) hg hz
  have hSupp : ∀ᵐ e ∂E.law (E.P (Ioi d) v), e ∈ Ioi d := by
    rw [projLaw E measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  have hBase : 0 < 1+s+d := by positivity
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (S := E) bbOne.1 hg hP
    (Real.rpow_nonneg hBase.le (-q)) (by
      filter_upwards [hSupp] with e he
      have he' : d < e := he
      have hB : 0 < 1+(s+e) := by linarith
      have hp : 0 < (1+s+d)^q := Real.rpow_pos_of_pos hBase _
      simp only [Pi.one_apply, norm_one, g, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hB.le q), Real.rpow_neg hBase.le]
      rw [← div_eq_inv_mul, le_div_iff₀ hp, one_mul]
      exact Real.rpow_le_rpow hBase.le (by linarith) hq)
  have hy' := graphUnique hy (graphOne E _)
  rw [hy'] at hyN
  refine hyN.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← boundedInd E measurableSet_Ioi]
  exact (E.bounded (ind (Ioi d))).le_of_opNorm_le
    (boundedNorm E (indBB measurableSet_Ioi) zero_le_one
      (fun e => by by_cases he : e ∈ Ioi d <;> simp [ind, he])) z |>.trans_eq (one_mul _)

end QG.Scalar.Dynamics.Radiation
