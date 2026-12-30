import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullHigh

/-! Signed integration of the full kick's high incident radial column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private closing_clock_free_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c} {factors : Factors x}

private theorem closing_energy_orbit {v : ℝ → x.H.E} (hv : Continuous v)
    {K : ℝ} (h₂ : ∀ s, x.F.energy.graphBound 2 (v s) K) :
    ∃ y : ℝ → x.H.E, Continuous y ∧ ∀ s, Graph x.F.energy.operator (v s) (y s) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  have h₁ (s : ℝ) : E.graphBound 1 (v s) K := by
    obtain ⟨a,ha,haN⟩ := h₂ s
    obtain ⟨b,hb,hbN⟩ := powerMono hE (by norm_num : (1 : ℝ) ≤ 2) ha
    exact ⟨b,hb,hbN.trans haN⟩
  obtain ⟨z,hz,hGraph⟩ := rareReturn_ordered_powerOrbit hE (p := 1) zero_le_one
    (s := univ) hv.continuousOn (fun s _ => h₁ s)
    (fun s _ => by simpa only [mul_one] using h₂ s)
  refine ⟨fun s => z s - v s, (continuousOn_univ.mp hz).sub hv, fun s => ?_⟩
  apply (powerOne E _ _).mp
  rw [sub_add_cancel]
  exact (hGraph s (mem_univ s)).1

private theorem closing_radial_source_continuous (R : Unitary x.H x.H) (L t : ℝ)
    {k : ℝ → x.H.E} (hk : Continuous k) :
    Continuous (fun s => (x.F.scaling L).symm (x.F.free (t-s) (R (k s)))) := by
  apply (x.F.scaling L).symm.continuous.comp
  simp_rw [← translations_time x.F]
  apply Recognition.continuousAction
  · intro v
    simp_rw [translations_time x.F]
    exact (closing_clock_free_continuous v).comp (continuous_const.sub continuous_id)
  · exact R.continuous.comp hk

set_option maxHeartbeats 1800000 in
private theorem closing_full_radial_integral
    (hfactors : Assigned x factors) (shear : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (J : Op x.H)
    (hR : GraphControl x.F.energy factors.radial) (m j : ℕ)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hRapid : ∀ {p : ℝ}, 0 ≤ p → ∀ n : ℕ,
      ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
        ∀ (B : WhiteBasis), x.θ.boundary = shear.boundary S B →
        ∀ {f : Amp}, Amplitude f →
        (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ {b : ℝ}, L*b^2 ≤ min 1 (d/(2*(1+c.hbar*M*N^2))) →
          let u := shear.W S B ((b : ℂ) • g) S.vac
          ∀ s : ℝ, x.F.energy.graphBound p (J (x.F.free s u)) (G L/L^n*|b|)) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis), x.θ.boundary = shear.boundary S B →
      ∀ {f : Amp}, Amplitude f →
      (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
      let g := L • dilate L f
      ∀ {opening : x.H.E},
        HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
        ∀ b T : ℝ, L*b^2 ≤ min 1 (d/(2*(1+c.hbar*M*N^2))) →
          let E := x.F.energy
          let R := factors.radial
          let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
          let t := L*T
          let u := shear.W S B ((b : ℂ) • g) S.vac
          let v (s : ℝ) := J (x.F.free s u)
          let D := (x.F.scaling L).symm
          let U := x.J.trans x.energyMap
          let q := freeFlight t g
          let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
          ∃ y k : ℝ → x.H.E, Continuous k ∧
            let source (s : ℝ) := D (x.F.free (t-s) (R (k s)))
            Continuous source ∧
            (∀ s, Graph E.operator (v s) (y s) ∧
              Graph Hₚ.operator (v s) (y s+k s) ∧
              E.graphBound m (Q (source s)) (G L/L^(j+1)*|b|)) ∧
            E.graphBound m (Q (∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s)))
              ((|T|/c.hbar)*(G L/L^j*|b|)) := by
  let E := x.F.energy
  let R := factors.radial
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨p,a,C,hC,hp,hCarry⟩ := rareReturn_closing_radial_column_after_carry
    hfactors S hF hR m hδ hM hN
  obtain ⟨q,D₀,_,hD₀,hCtrl⟩ := hR 2 (by norm_num)
  let q₀ := max 2 q
  let p₀ := max p q₀
  have hp₀ : 0 ≤ p₀ := hp.trans (le_max_left _ _)
  obtain ⟨G,hG,hTail⟩ := hRapid hp₀ (a+3*m+(j+1))
  have hAbs : subpower atTop id (fun L => |G L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hG ε hε
  let F (L : ℝ) := C*|G L|
  refine ⟨F,radialSubpower_mul (radialSubpower_const _) hAbs,
    fun L => by dsimp only [F]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hTail] with L hL hTail
  intro B hx f hf hBand hfN g opening hOpen b T hb _ _ Hₚ t u v D U Qlabel Q
  have hL₀ := zero_lt_one.trans_le hL
  let P₀ := |G L|/L^(a+3*m+(j+1))*|b|
  have hvGraph (s : ℝ) : E.graphBound p₀ (v s) P₀ := by
    obtain ⟨z,hz,hzN⟩ := hTail B hx hf hBand hfN hOpen hb s
    refine ⟨z,hz,hzN.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (abs_nonneg _)
  have hv : Continuous v := J.continuous.comp (closing_clock_free_continuous u)
  have hv₂ (s : ℝ) : E.graphBound 2 (v s) P₀ := by
    obtain ⟨z,hz,hzN⟩ := hvGraph s
    obtain ⟨r,hr,hrN⟩ := powerMono hE ((le_max_left 2 q).trans (le_max_right p q₀)) hz
    exact ⟨r,hr,hrN.trans hzN⟩
  have hRv₂ (s : ℝ) : E.graphBound 2 (R (v s)) (D₀*P₀) := by
    obtain ⟨z,hz,hzN⟩ := hvGraph s
    obtain ⟨r,hr,hrN⟩ := powerMono hE ((le_max_right 2 q).trans (le_max_right p q₀)) hz
    obtain ⟨u,hu,huN⟩ := closing_apply_graphControl hCtrl hr
    exact ⟨u,hu,huN.trans (mul_le_mul_of_nonneg_left (hrN.trans hzN) hD₀.le)⟩
  obtain ⟨y,hyCont,hy⟩ := closing_energy_orbit hv hv₂
  obtain ⟨z,hzCont,hz⟩ := closing_energy_orbit (R.continuous.comp hv) hRv₂
  let k (s : ℝ) := R.symm (z s) - y s
  have hkCont : Continuous k := (R.symm.continuous.comp hzCont).sub hyCont
  have hTransport : Transported Hₚ E R := by
    simpa only [Hₚ, LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried R.symm E)
  have hk (s : ℝ) : Graph Hₚ.operator (v s) (y s+k s) := by
    apply (transportGraph hTransport freqMeas _ _).mpr
    rw [show y s + k s = R.symm (z s) by dsimp only [k]; abel,
      LinearIsometryEquiv.apply_symm_apply]
    exact hz s
  let source (s : ℝ) := D (x.F.free (t-s) (R (k s)))
  have hSource : Continuous source := closing_radial_source_continuous R L t hkCont
  let α := (-((L*b : ℝ) : ℂ)) • freeFlight T f
  obtain ⟨hα,hαBand,hαNorm,hαLabel⟩ :=
    rareReturn_closing_inverse_label hf hL₀ hBand b T
  have hB : |b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) hL).trans (hb.trans (min_le_left _ _))
  have hαN : normAmp α ≤ L*N := by
    rw [hαNorm, ← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hL₀, ampLp_norm hf, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hB).trans hfN) hL₀.le
  have hPoint (s : ℝ) : E.graphBound m (Q (source s)) (F L/L^(j+1)*|b|) := by
    obtain ⟨u₀,hu₀,hu₀N⟩ := hvGraph s
    obtain ⟨u₁,hu₁,hu₁N⟩ := powerMono hE (le_max_left p q₀) hu₀
    obtain ⟨y',k',hy',hk',u₂,hu₂,hu₂N⟩ := hCarry hL hα hαBand hαN (t-s) hu₁
    have hEq : k' = k s :=
      add_left_cancel (by simpa only [graphUnique hy' (hy s)] using graphUnique hk' (hk s))
    rw [hEq,hαLabel] at hu₂
    refine ⟨u₂,hu₂,?_⟩
    calc
      _ ≤ C*L^(a+3*m)*P₀ :=
        hu₂N.trans (mul_le_mul_of_nonneg_left (hu₁N.trans hu₀N) (by positivity))
      _ = F L/L^(j+1)*|b| := by
        dsimp only [P₀,F]
        rw [pow_add L (a+3*m) (j+1)]
        field_simp
  refine ⟨y,k,hkCont,hSource,fun s => ⟨hy s,hk s,hPoint s⟩,?_⟩
  have hPrice : 0 ≤ F L/L^(j+1)*|b| := by dsimp only [F]; positivity
  obtain ⟨y₀,hy₀,hy₀N⟩ := rareReturn_closing_signed_source_graph E m t Q
    hSource hPrice (fun σ _ => hPoint (t*σ))
  refine ⟨y₀,hy₀,hy₀N.trans_eq ?_⟩
  dsimp only [t]
  rw [abs_mul, abs_of_pos hL₀, pow_succ]
  field_simp

set_option maxHeartbeats 1800000 in
/-- The exact high incident radial defect in any measurable spectral output
slice. The primitive has the same relative strength factor and any requested
inverse power after integration over the original signed duration. -/
theorem rareReturn_closing_full_high_radial_integral
    (hfactors : Assigned x factors) (w : Field x) (shear : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (V : Unitary x.H x.H) (hV : GraphControl x.F.energy V)
    (hR : GraphControl x.F.energy factors.radial) (m j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hd : 0 < d) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis), x.θ.boundary = shear.boundary S B →
      ∀ {f : Amp}, Amplitude f →
      (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
      let g := L • dilate L f
      ∀ {opening : x.H.E},
        HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
        ∀ b T : ℝ, L*b^2 ≤ min 1 (d/(2*(1+c.hbar*M*N^2))) →
          let E := x.F.energy
          let R := factors.radial
          let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
          let t := L*T
          let u := shear.W S B ((b : ℂ) • g) S.vac
          let v (s : ℝ) := E.P I (V (E.P (Ioi d) (x.F.free s u)))
          let D := (x.F.scaling L).symm
          let U := x.J.trans x.energyMap
          let q := freeFlight t g
          let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
          ∃ y k : ℝ → x.H.E, Continuous k ∧
            let source (s : ℝ) := D (x.F.free (t-s) (R (k s)))
            Continuous source ∧
            (∀ s, Graph E.operator (v s) (y s) ∧
              Graph Hₚ.operator (v s) (y s+k s) ∧
              E.graphBound m (Q (source s)) (G L/L^(j+1)*|b|)) ∧
            E.graphBound m (Q (∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s)))
              ((|T|/c.hbar)*(G L/L^j*|b|)) := by
  let J := (x.F.energy.P I).comp ((unitaryOp V).comp (x.F.energy.P (Ioi d)))
  apply closing_full_radial_integral hfactors shear S hF J hR m j hδ hM hN
  intro p hp n
  obtain ⟨k,K,hK,hMap⟩ := rareReturn_closing_radial_projected_input V hV hI hp
  obtain ⟨G,hG,hTail⟩ := rareReturn_closing_full_high_tail hfactors w shear S hF k n hδ hM hN hd
  refine ⟨fun L => K*G L,radialSubpower_mul (radialSubpower_const _) hG,?_⟩
  filter_upwards [hTail] with L hTail
  intro B hx f hf hBand hfN g opening hOpen b hb u s
  obtain ⟨z,hz,hzN⟩ := hTail B hx hf hBand hfN hOpen hb s
  obtain ⟨y,hy,hyN⟩ := hMap hz
  exact ⟨y,hy,hyN.trans ((mul_le_mul_of_nonneg_left hzN hK.le).trans_eq (by ring))⟩

end QG.Scalar.Fields
