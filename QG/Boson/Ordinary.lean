import QG.Boson.AmpSpace
import QG.Boson.Actions
import QG.ScalarModel.Realization

/-! Ordinary Weyl multiplication and strong continuity in amplitude norm. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {f g : Amp} {ι : Type} {l : Filter ι}

def ordinaryPhase (f g : Amp) : ℂ := Complex.exp (-Complex.I * (pairAmp f g).im)

theorem pair_skew (f g : Amp) :
    pairAmp g f - pairAmp f g = -2 * Complex.I * (pairAmp f g).im := by
  rw [← pair_conj]
  apply Complex.ext <;> simp
  ring

theorem ordinaryPhase_eq (f g : Amp) :
    ordinaryPhase f g = Complex.exp ((pairAmp g f - pairAmp f g) / 2) := by
  rw [ordinaryPhase, pair_skew]
  congr 1
  ring

theorem real_phase {f g : Amp} (h : pairAmp f g = pairAmp g f) :
    ordinaryPhase f g = 1 := by simp [ordinaryPhase_eq, h]

theorem shift_coeff_product {u : Amp} (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    shiftCoeff g u * shiftCoeff f (g + u) = ordinaryPhase f g * shiftCoeff (f + g) u := by
  rw [ordinaryPhase_eq, shiftCoeff, shiftCoeff, shiftCoeff, ← Complex.exp_add, ← Complex.exp_add,
    pair_add_right hg hu hf, pair_add_left hf hg (amplitude_add hf hg),
    pair_add_left hf hg hu, pair_add_right hf hg hf, pair_add_right hf hg hg]
  congr 1
  ring

theorem unitary_tendsto_of_total {J : Type} {x : J → H.E} (hx : Total x)
    (U : ι → Unitary H H) (V : Unitary H H)
    (hl : ∀ j, Tendsto (fun i => U i (x j)) l (𝓝 (V (x j)))) (v : H.E) :
    Tendsto (fun i => U i v) l (𝓝 (V v)) :=
  contractionsOnTotal hx (fun i => unitaryOp (U i)) (unitaryOp V)
    (fun i w => ((U i).norm_map w).le) (fun w => (V.norm_map w).le) hl v

theorem unitary_tendsto_apply {U : ι → Unitary H H} {V : Unitary H H}
    {u : ι → H.E} {v : H.E}
    (h : ∀ x, Tendsto (fun i => U i x) l (𝓝 (V x))) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => U i (u i)) l (𝓝 (V v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hv := tendsto_iff_dist_tendsto_zero.mp (h v)
  have he : Tendsto (fun i => dist (u i) v + dist (U i v) (V v)) l (𝓝 0) := by
    simpa only [zero_add] using (tendsto_iff_dist_tendsto_zero.mp hu).add hv
  apply squeeze_zero (fun _ => dist_nonneg) _ he
  intro i
  simpa only [LinearIsometryEquiv.dist_map] using dist_triangle (U i (u i)) (U i v) (V v)

namespace Sectors
variable (S : Sectors H)

theorem displacement_mul (hf : Amplitude f) (hg : Amplitude g) (v : H.E) :
    S.displacement f (S.displacement g v) =
      ordinaryPhase f g • S.displacement (f + g) v := by
  have he : unitaryOp (S.displacement f) * unitaryOp (S.displacement g) =
      ordinaryPhase f g • unitaryOp (S.displacement (f + g)) := by
    apply onTotal S.total
    rintro ⟨u, hu⟩
    change S.displacement f (S.displacement g (S.expVec u)) =
      ordinaryPhase f g • S.displacement (f + g) (S.expVec u)
    rw [S.ordinary hg hu, map_smul, S.ordinary hf (amplitude_add hg hu),
      S.ordinary (amplitude_add hf hg) hu, smul_smul, smul_smul, shift_coeff_product hf hg hu,
      add_assoc]
  exact DFunLike.congr_fun he v

theorem displacement_zero (v : H.E) : S.displacement 0 v = v := by
  have he : S.displacement 0 = LinearIsometryEquiv.refl ℂ H.E := by
    apply unitaryOnTotal S.total
    rintro ⟨g, hg⟩
    change S.displacement 0 (S.expVec g) = S.expVec g
    rw [S.ordinary zero_amplitude hg]
    simp [shiftCoeff, pairAmp]
  rw [he]
  rfl

theorem displacement_inv (hf : Amplitude f) (v : H.E) :
    S.displacement f (S.displacement (-f) v) = v := by
  rw [S.displacement_mul hf (amplitude_neg hf), real_phase, add_neg_cancel,
    S.displacement_zero, one_smul]
  simp [pairAmp]

theorem displacement_symm (hf : Amplitude f) :
    (S.displacement f).symm = S.displacement (-f) :=
  LinearIsometryEquiv.ext fun v => (S.displacement f).symm_apply_eq.mpr (S.displacement_inv hf v).symm

theorem displacement_vac (hf : Amplitude f) :
    S.displacement f (S.expVec 0) = Complex.exp (-pairAmp f f / 2) • S.expVec f := by
  rw [S.ordinary hf zero_amplitude, add_zero, shiftCoeff]
  simp [pairAmp]

theorem displacement_expect (hf : Amplitude f) :
    ⟪S.expVec 0, S.displacement f (S.expVec 0)⟫_ℂ = Complex.exp (-pairAmp f f / 2) := by
  rw [S.displacement_vac hf, inner_smul_right, S.coherent_pair zero_amplitude hf]
  simp [pairAmp]

theorem displacement_diagonal (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec g, S.displacement f (S.expVec g)⟫_ℂ =
      Complex.exp (pairAmp g g - pairAmp f f / 2 - 2 * Complex.I * (pairAmp f g).im) := by
  rw [S.ordinary hf hg, inner_smul_right, S.coherent_pair hg (amplitude_add hf hg),
    shiftCoeff, ← Complex.exp_add, pair_add_right hf hg hg]
  congr 1
  linear_combination pair_skew f g

theorem expVec_tendsto {u : ι → Amp} (hu : ∀ i, Amplitude (u i)) (hf : Amplitude f)
    (h : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f))) :
    Tendsto (fun i => S.expVec (u i)) l (𝓝 (S.expVec f)) := by
  have he (a b : Amp) (ha : Amplitude a) (hb : Amplitude b) :
      dist (S.expVec a) (S.expVec b) = Real.sqrt ((Complex.exp (pairAmp a a)).re +
        (Complex.exp (pairAmp b b)).re - 2 * (Complex.exp (pairAmp a b)).re) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ) (S.expVec a), norm_sq_eq_re_inner (𝕜 := ℂ) (S.expVec b),
      S.coherent_pair ha ha, S.coherent_pair hb hb, S.coherent_pair ha hb]
    rw [sub_add_eq_add_sub]
    rfl
  have hu₁ := (Complex.continuous_re.tendsto _).comp (pair_tendsto hu hu hf hf h h).cexp
  have hu₂ := (Complex.continuous_re.tendsto _).comp
    (pair_tendsto hu (fun _ => hf) hf hf h tendsto_const_nhds).cexp
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun i => he (u i) f (hu i) hf]
  have hlim := ((hu₁.add_const (Complex.exp (pairAmp f f)).re).sub (hu₂.const_mul 2)).sqrt
  simpa only [Function.comp_apply, two_mul, sub_self, Real.sqrt_zero] using hlim

theorem displacement_tendsto {u : ι → Amp} (hu : ∀ i, Amplitude (u i)) (hf : Amplitude f)
    (h : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f))) (v : H.E) :
    Tendsto (fun i => S.displacement (u i) v) l (𝓝 (S.displacement f v)) := by
  apply unitary_tendsto_of_total S.total
  rintro ⟨g, hg⟩
  change Tendsto (fun i => S.displacement (u i) (S.expVec g)) l (𝓝 (S.displacement f (S.expVec g)))
  simp_rw [S.ordinary hf hg, S.ordinary (hu _) hg, shiftCoeff]
  apply Tendsto.smul
  · exact (((pair_tendsto hu hu hf hf h h).neg.div_const 2).sub
      (pair_tendsto hu (fun _ => hg) hf hg h tendsto_const_nhds)).cexp
  apply S.expVec_tendsto (fun i => amplitude_add (hu i) hg) (amplitude_add hf hg)
  simp_rw [ampLp_add (hu _) hg, ampLp_add hf hg]
  exact h.add_const _

theorem displacement_congr (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    S.displacement f = S.displacement g := by
  apply unitaryOnTotal S.total
  rintro ⟨a, ha⟩
  change S.displacement f (S.expVec a) = S.displacement g (S.expVec a)
  rw [S.ordinary hf ha, S.ordinary hg ha, shiftCoeff, shiftCoeff, realFrame_pair_congr he he,
    realFrame_pair_congr he (EventuallyEq.rfl (f := a)), S.expVec_congr (amplitude_add hf ha)
      (amplitude_add hg ha) (he.add EventuallyEq.rfl)]

end Sectors
end QG.Boson
