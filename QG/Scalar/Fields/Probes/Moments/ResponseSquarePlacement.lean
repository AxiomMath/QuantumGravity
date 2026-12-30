import QG.Scalar.Fields.Probes.Moments.ResponseSquareProducts
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseWeakProbe

/-! Centered square moments on the exact residuals, consumed by weak placement. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_square_dilate_displacement from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

variable {H : Hilbert} {c : Constants}

/-- A norm bound and one top shifted-energy graph give every intermediate
    real graph on the same scale, with a factor of two independent of order. -/
theorem response_energy_graphs_from_endpoints (E : Spectrum H) (hE : E.nonnegative)
    {q R B : ℝ} (hR : 1 ≤ R) {v y : H.E} (hy : Graph (E.power q) v y)
    (hv : ‖v‖ ≤ B) (hyn : ‖y‖ ≤ B * R^q) {p : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    E.graphBound p v ((2*B)*R^p) := by
  have hR' : 0 < R := one_pos.trans_le hR
  let x := R^p
  let z := R^(p-q)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  let f : ℝ → ℂ := (fun _ => (x : ℂ)) + (z : ℂ) • powerSymbol q
  have hf : Measurable f := measurable_const.add ((powerMeas q).const_smul (z : ℂ))
  have hG : Graph (E.mult f) v ((x : ℂ) • v + (z : ℂ) • y) :=
    graphAdd measurable_const ((powerMeas q).const_smul (z : ℂ))
      (graphConst E v (x : ℂ)) (graphSmul (powerMeas q) hy (z : ℂ))
  have hDom : ∀ᵐ e ∂E.law v, ‖powerSymbol p e‖ ≤ 1 * ‖f e‖ := by
    filter_upwards [positiveAE hE v] with e he
    have he' : 0 < 1+e := by linarith
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerSymbol,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg he'.le _),
      Real.norm_of_nonneg (add_nonneg hx (mul_nonneg hz (Real.rpow_nonneg he'.le _)))]
    rcases le_total (1+e) R with h | h
    · exact (Real.rpow_le_rpow he'.le h hp).trans
        (le_add_of_nonneg_right (mul_nonneg hz (Real.rpow_nonneg he'.le _)))
    · refine le_add_of_nonneg_left hx |>.trans' ?_
      have hmono : ((1+e)/R)^p ≤ ((1+e)/R)^q :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hR').mpr h) hpq
      rw [Real.div_rpow he'.le hR'.le, Real.div_rpow he'.le hR'.le,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hR' _) (Real.rpow_pos_of_pos hR' _)] at hmono
      dsimp [z]
      rw [Real.rpow_sub hR', div_mul_eq_mul_div]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hR' _)).mpr
      exact hmono.trans_eq (mul_comm _ _)
  obtain ⟨u, hu, hun⟩ := graphOfDomination (powerMeas p) hf hG zero_le_one hDom
  refine ⟨u, hu, hun.trans ?_⟩
  rw [one_mul]
  calc
    _ ≤ ‖(x : ℂ) • v‖ + ‖(z : ℂ) • y‖ := norm_add_le _ _
    _ ≤ x*B + z*(B*R^q) := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hx, Real.norm_of_nonneg hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hv hx) (mul_le_mul_of_nonneg_left hyn hz)
    _ = _ := by
      have he : z * R^q = x := by
        dsimp [z,x]
        rw [← Real.rpow_add hR', sub_add_cancel]
      rw [mul_left_comm z B, he]
      ring

/-- Every fixed centered moment on the physical displaced column, with
    losses of two and one half at the successive comoving insertions. -/
theorem response_dilated_centered_square_moment (S : Sectors H) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L R : ℝ}, 0 < L → 1 ≤ R →
      ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (fun k => ‖k‖ ^ (2 : ℕ)) f) →
      Amplitude (weightAmp (labelWeight 3) f) →
      Amplitude (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) →
      ∀ {v : H.E} {B : ℝ}, 0 ≤ B →
      (∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
        (S.fock c.hbar).energy.graphBound p v (B * R^p)) →
      let U := (S.displacement (L • f)).trans (S.scaling L)
      ∃ z, Graph (responseSquareMoment S (responseCoherentSquareCenter f) N) (U v) z ∧
        ‖z‖ ≤ B * (((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 +
          (L⁻¹ * C * normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f))) *
          R^(1/2 : ℝ))^N := by
  obtain ⟨C, hC, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S (2*N)
  refine ⟨C, hC, fun {L R} hL hR {f} hf hfw hhigh hw {v B} hB hv => ?_⟩
  let E := (S.fock c.hbar).energy
  let W := normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f))
  let D := (L^2)⁻¹ * (c.hbar^2)⁻¹
  let F := L⁻¹ * C * W
  let U := (S.displacement (L • f)).trans (S.scaling L)
  have hW : 0 ≤ W := by
    dsimp only [W]
    rw [← ampLp_norm hw]
    exact norm_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hE := (S.energyScale c.quantum).nonnegative
  have hl : Amplitude (responseSquareLinearLabel f) := amplitude_smul Complex.I hfw
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hl) (ordinary_continuous S hl)
  have hStep (p : ℝ) (hp : 0 ≤ p) (hpm : p ≤ 2 * (N : ℝ)) {v a b : H.E}
      (ha : Graph (E.power (p+2)) v a) (hb : Graph (E.power (p+1/2)) v b) :
      ∃ z, Graph ((responseSquareSpectrum S).mult fun e =>
        ((e-responseCoherentSquareCenter f : ℝ) : ℂ)) (U v) (U z) ∧
        E.graphBound p z (D * ‖a‖ + F * ‖b‖) := by
    obtain ⟨d, hd, d', hd', hdn⟩ := response_square_diagonal_lift (c := c) S p hp ha
    obtain ⟨z, hz, z', hz', hzn⟩ := hLinear p hp (by exact_mod_cast hpm) hl hw hX
      (show Graph (E.power (p+(1/2 : ℝ))) v b from hb)
    obtain ⟨w, hv₂, _⟩ := powerMono hE (show 2 ≤ p + 2 by linarith) ha
    have h := response_dilated_square_conjugation S hL hf hfw hhigh hX hv₂ hd hz
    refine ⟨(L^2)⁻¹ • d + L⁻¹ • z, ?_, (L^2)⁻¹ • d' + L⁻¹ • z', ?_, ?_⟩
    · simpa only [responseSquareMoment, pow_one, responseSquareSpectrum] using h
    · exact graphMem.mpr ((E.power p).graph.add_mem
        ((E.power p).graph.smul_mem (((L^2)⁻¹ : ℝ) : ℂ) (graphMem.mp hd'))
        ((E.power p).graph.smul_mem ((L⁻¹ : ℝ) : ℂ) (graphMem.mp hz')))
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L^2)⁻¹),
        Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹)]
      calc
        _ ≤ (L^2)⁻¹ * ((c.hbar^2)⁻¹ * ‖a‖) + L⁻¹ * (C * W * ‖b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hdn (by positivity))
            (mul_le_mul_of_nonneg_left hzn (by positivity))
        _ = _ := by dsimp only [D, F]; ring
  obtain ⟨z, hz, hzn⟩ := response_square_mixed_iteration E (responseSquareSpectrum S) U
    (responseCoherentSquareCenter f) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) ≤ 2) D F hD hF N hStep R hR B hB hv
  refine ⟨U z, hz, ?_⟩
  rw [U.norm_map]
  exact hzn

/-- The moment bound on the exact first physical kick after pulling back the
    installed field identification and retaining the actual shear residual. -/
theorem response_first_kick_centered_square_moment {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L R : ℝ}, 0 < L → 1 ≤ R →
      ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (fun k => ‖k‖ ^ (2 : ℕ)) f) →
      Amplitude (weightAmp (labelWeight 3) f) →
      Amplitude (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) →
      ∀ (v : x.H.E) {P : ℝ}, 0 ≤ P →
      let g := dilate L (L • f)
      let r := (S.scaling L).symm (a.twist S B (shift g) v)
      (∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
        (S.fock c.hbar).energy.graphBound p r (P * R^p)) →
      ∃ z, Graph (responseSquareMoment S (responseCoherentSquareCenter f) N)
        (x.J.symm (w.W g (x.J v))) z ∧
        ‖z‖ ≤ P * (((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 +
          (L⁻¹ * C * normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f))) *
          R^(1/2 : ℝ))^N := by
  obtain ⟨C, hC, hm⟩ := response_dilated_centered_square_moment (c := c) S N
  refine ⟨C, hC, fun {L R} hL hR {f} hf hfw hhigh hw v {P} hP => ?_⟩
  dsimp only
  intro hRes
  let g := dilate L (L • f)
  let r := (S.scaling L).symm (a.twist S B (shift g) v)
  have hgf : Amplitude (L • f) := amplitude_smul (L : ℂ) hf
  obtain ⟨z, hz, hn⟩ := hm hL hR hf hfw hhigh hw hP hRes
  change Graph _ (S.scaling L (S.displacement (L • f) r)) z at hz
  rw [response_square_dilate_displacement S hL hgf, LinearIsometryEquiv.apply_symm_apply] at hz
  rw [field_action x a S B hx w (dilate_valid hL hgf), x.J.symm_apply_apply, a.W_apply]
  exact ⟨z, hz, hn⟩

/-- Feed the first-kick moment into the installed two-end Stone estimate.
    The outgoing moment and the placed and unplaced ordinary graphs are
    measured on the actual columns of that estimate. -/
theorem response_first_kick_placed_probe {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {probe : Amp} (hprobe : Amplitude probe)
    (h₁ : Amplitude (weightAmp (labelWeight 1) probe))
    (h₀ : Amplitude (weightAmp (labelWeight 0) probe))
    (N : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ (P : Unitary x.H x.H) {L R J η η' β q M : ℝ},
      0 < L → 1 ≤ R → 0 < η → 0 < η' → β + η' ≤ J → 1 ≤ q → 1 ≤ M →
      (∀ v, P ((responseSquareObservable.spectral S).P (Set.Iio J) v) =
        (responseSquareObservable.spectral S).P (Set.Iio J) v) →
      ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (fun k => ‖k‖ ^ (2 : ℕ)) f) →
      Amplitude (weightAmp (labelWeight 3) f) →
      Amplitude (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) →
      responseCoherentSquareCenter f + η ≤ J →
      ∀ (v : x.H.E) {B₀ : ℝ}, 0 ≤ B₀ →
      let g := dilate L (L • f)
      let r := (S.scaling L).symm (a.twist S B (shift g) v)
      let ψ := x.J.symm (w.W g (x.J v))
      (∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
        (S.fock c.hbar).energy.graphBound p r (B₀ * R^p)) →
      ∀ (N' : ℕ) {b z' y y' : x.H.E},
      Graph ((S.fock c.hbar).energy.power q) ψ y →
      Graph ((S.fock c.hbar).energy.power q) (P ψ) y' →
      Graph (w.Φ probe).operator (x.J ψ) b →
      Graph (responseSquareMoment S β N') (x.J.symm b) z' →
      ∃ b', Graph (w.Φ probe).operator (x.J (P ψ)) b' ∧
        ‖x.J (P.symm (x.J.symm b')) - b‖ ≤
          C₁ * (M * (2 * (η ^ N)⁻¹ * (B₀ *
            (((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 +
              (L⁻¹ * C₂ * normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f))) *
              R^(1/2 : ℝ))^N)) + M ^ (1-q) * (‖y'‖ + ‖y‖)) +
          2 * (η' ^ N')⁻¹ * ‖z'‖ := by
  obtain ⟨C₁, hC₁, hp⟩ := response_weak_placement_physical_stone_two_ends
    w S a B hx hprobe h₁ h₀
  obtain ⟨C₂, hC₂, hm⟩ := response_first_kick_centered_square_moment w a S B hx N
  refine ⟨C₁, hC₁, C₂, hC₂, fun P {L R J η η' β q M} hL hR hη hη' hβ hq hM hP
    {f} hf hfw hhigh hw hfGap v {B₀} hB₀ => ?_⟩
  dsimp only
  intro hRes N' b z' y y' hy hy' hb hz'
  obtain ⟨z, hz, hn⟩ := hm hL hR hf hfw hhigh hw v hB₀ hRes
  obtain ⟨b', hb', hbn⟩ := hp P hη hη' hfGap hβ hq hM hP N N' hy hy' hb hz hz'
  refine ⟨b', hb', hbn.trans ?_⟩
  gcongr

end QG.Scalar.Fields
