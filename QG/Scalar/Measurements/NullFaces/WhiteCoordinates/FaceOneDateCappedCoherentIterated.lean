import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedNormalRow
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCoherent
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCoherentGraphs

/-! Iterated physical ladders on coherent columns. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private faceStoneDomain_of_smooth_diagonal from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCoherentGraphs

private theorem amplitudeCoherent_total {H : Hilbert} (S : Sectors H) :
    Total (fun h : {h : Amp // Amplitude h} => S.expVec h.val) := by
  rw [totalSpan]
  have hRange : Set.range (fun h : {h : Amp // Amplitude h} => S.expVec h.val) =
      S.expVec '' {h | Amplitude h} := by
    ext w
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.val, h.property, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  rw [hRange]
  exact S.expVec_total

private theorem complex_real_deriv : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp

private theorem coherentCreator_tangent {H : Hilbert} (S : Sectors H) {g r : Amp}
    (hg : Amplitude g) (hr : Amplitude r) {b : H.E}
    (hb : ∀ {h : Amp}, Amplitude h →
      ⟪S.expVec h, b⟫_ℂ = pairAmp h g * Complex.exp (pairAmp h r)) :
    HasDerivAt (fun t : ℝ => S.expVec ((t : ℂ) • g + r)) b 0 := by
  obtain ⟨L⟩ := oneDateLadder_exists S hg
  obtain ⟨y, hy, hY⟩ := ordinary_graph S hg hr L.horizontal
  let p (t : ℝ) := (t : ℂ)^2 * pairAmp g g / 2 + (t : ℂ) * pairAmp g r
  have hShift (t : ℝ) : S.expVec ((t : ℂ) • g + r) =
      Complex.exp (p t) • S.displacement (t • g) (S.expVec r) := by
    have ht := amplitude_smul (t : ℂ) hg
    have hInv : Complex.exp (p t) * shiftCoeff ((t : ℂ) • g) r = 1 := by
      rw [shiftCoeff, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp only [p, pair_smul_left, pair_smul_right, Complex.conj_ofReal]
      ring
    change _ = Complex.exp (p t) • S.displacement ((t : ℂ) • g) (S.expVec r)
    rw [S.ordinary ht hr, smul_smul, hInv, one_smul]
  have hPhase : HasDerivAt (fun t => Complex.exp (p t)) (pairAmp g r) 0 := by
    have hp := (((complex_real_deriv.pow 2).mul_const (pairAmp g g)).div_const 2).add
      (complex_real_deriv.mul_const (pairAmp g r))
    simpa [p] using hp.cexp
  have hy' := (L.horizontal.2 (S.expVec r) y).mpr hy
  have hd := hPhase.fun_smul hy'
  simp only [← hShift, p, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_div, zero_add, Complex.exp_zero, one_smul, zero_smul, S.displacement_zero] at hd
  have he : Complex.I • y + pairAmp g r • S.expVec r = b := by
    apply eqByTotal (amplitudeCoherent_total S)
    intro h
    rw [inner_add_right, inner_smul_right, inner_smul_right, hY h.property,
      S.coherent_pair h.property hr, hb h.property]
    ring_nf
    rw [Complex.I_sq]
    ring
  rwa [he] at hd

private theorem coherentCreator_orbit {H : Hilbert} (S : Sectors H)
    {u g r h : Amp} (hu : Amplitude u) (hg : Amplitude g) (hr : Amplitude r) (hh : Amplitude h)
    {b : H.E} (hb : ∀ {h : Amp}, Amplitude h →
      ⟪S.expVec h, b⟫_ℂ = pairAmp h g * Complex.exp (pairAmp h r)) :
    ⟪S.expVec h, S.displacement u b⟫_ℂ =
      (pairAmp h g - pairAmp u g) *
        Complex.exp (pairAmp h r + (pairAmp h u - pairAmp u r) - pairAmp u u / 2) := by
  have hU := (S.displacement u).inner_map_map ((S.displacement u).symm (S.expVec h)) b
  rw [LinearIsometryEquiv.apply_symm_apply, S.displacement_symm hu,
    S.ordinary (amplitude_neg hu) hh, inner_smul_left, hb (amplitude_add (amplitude_neg hu) hh),
    pair_add_left (amplitude_neg hu) hh hr, pair_add_left (amplitude_neg hu) hh hg] at hU
  rw [hU]
  have hNeg (v : Amp) : pairAmp (-u) v = -pairAmp u v := by
    rw [← neg_one_smul ℂ u, pair_smul_left]
    simp
  have hSelf : pairAmp (-u) (-u) = pairAmp u u := by
    rw [← neg_one_smul ℂ u, pair_smul_left, pair_smul_right]
    simp
  change conj (shiftCoeff (-u) h) *
    ((pairAmp (-u) g + pairAmp h g) * Complex.exp (pairAmp (-u) r + pairAmp h r)) = _
  rw [shiftCoeff, hSelf, hNeg, ← Complex.exp_conj,
    map_sub, map_div₀, map_neg, map_neg, pair_conj, pair_conj, map_ofNat, hNeg, hNeg]
  calc
    _ = (pairAmp h g - pairAmp u g) *
        (Complex.exp (-pairAmp u u / 2 - -pairAmp h u) *
          Complex.exp (-pairAmp u r + pairAmp h r)) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

private theorem coherentCreator_stone {H : Hilbert} (S : Sectors H) {f g r : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hr : Amplitude r) {A : Spectrum H}
    (hA : Stone A (fun t : ℝ => S.displacement (t • f))) {b : H.E}
    (hb : ∀ {h : Amp}, Amplitude h →
      ⟪S.expVec h, b⟫_ℂ = pairAmp h g * Complex.exp (pairAmp h r)) :
    ∃ y, Graph A.operator b y ∧ ∀ {h : Amp}, Amplitude h →
      ⟪S.expVec h, y⟫_ℂ = -Complex.I *
        ((pairAmp h f - pairAmp f r) * pairAmp h g - pairAmp f g) *
          Complex.exp (pairAmp h r) := by
  let P (t : ℝ) (h : Amp) := pairAmp h r + (t : ℂ) *
    (pairAmp h f - pairAmp f r) - (t : ℂ)^2 * pairAmp f f / 2
  have hOrbit (t : ℝ) {h : Amp} (hh : Amplitude h) :
      ⟪S.expVec h, S.displacement (t • f) b⟫_ℂ =
        (pairAmp h g - (t : ℂ) * pairAmp f g) * Complex.exp (P t h) := by
    change ⟪S.expVec h, S.displacement ((t : ℂ) • f) b⟫_ℂ = _
    rw [coherentCreator_orbit S (amplitude_smul (t : ℂ) hf) hg hr hh hb]
    simp only [P, pair_smul_left, pair_smul_right, Complex.conj_ofReal]
    congr 1
    congr 1
    ring
  let B (t : ℝ) := pairAmp r g - (t : ℂ) * pairAmp f g
  let C (t : ℝ) := pairAmp g r + (t : ℂ) * pairAmp g f
  have hDiagonal (t : ℝ) : ⟪b, S.displacement (t • f) b⟫_ℂ =
      (pairAmp g g + B t * C t) * Complex.exp (P t r) := by
    have hInner := (coherentCreator_tangent S hg hr hb).inner ℂ
      (hasDerivAt_const (0 : ℝ) (S.displacement (t • f) b))
    have hFormula (s : ℝ) :
        ⟪S.expVec ((s : ℂ) • g + r), S.displacement (t • f) b⟫_ℂ =
          ((s : ℂ) * pairAmp g g + B t) * Complex.exp (P t r + (s : ℂ) * C t) := by
      rw [hOrbit t (amplitude_add (amplitude_smul (s : ℂ) hg) hr)]
      have hPair (k : Amp) (hk : Amplitude k) :
          pairAmp ((s : ℂ) • g + r) k = (s : ℂ) * pairAmp g k + pairAmp r k := by
        rw [pair_add_left (amplitude_smul (s : ℂ) hg) hr hk, pair_smul_left, Complex.conj_ofReal]
      simp only [P, B, C, hPair _ hg, hPair _ hr, hPair _ hf]
      congr 1
      · ring
      · congr 1
        ring
    have hDeriv := ((complex_real_deriv.mul_const (pairAmp g g)).add_const (B t)).mul
      ((complex_real_deriv.mul_const (C t)).const_add (P t r)).cexp
    simp only [hFormula, inner_zero_right, zero_add] at hInner
    have he := hInner.unique hDeriv
    simpa only [Complex.ofReal_zero, zero_mul, zero_add, add_zero, one_mul, add_mul,
      mul_assoc, mul_comm (Complex.exp (P t r)) (C t)] using he
  have hDom : b ∈ A.operator.domain := by
    apply faceStoneDomain_of_smooth_diagonal hA b
    simp_rw [hDiagonal]
    have hCast : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    have hP : ContDiff ℝ 2 (fun t => P t r) := by
      exact (contDiff_const.add (hCast.mul contDiff_const)).sub
        (((hCast.pow 2).mul contDiff_const).div_const 2)
    have hB : ContDiff ℝ 2 B := contDiff_const.sub (hCast.mul contDiff_const)
    have hC : ContDiff ℝ 2 C := contDiff_const.add (hCast.mul contDiff_const)
    exact Complex.reCLM.contDiff.comp ((contDiff_const.add (hB.mul hC)).mul hP.cexp)
  let y := A.operator ⟨b, hDom⟩
  have hy : Graph A.operator b y := ⟨hDom, rfl⟩
  refine ⟨y, hy, fun {h} hh => ?_⟩
  have hd := ((innerSL ℂ (S.expVec h)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hA.2 b y).mpr hy)
  change HasDerivAt (fun t => ⟪S.expVec h, S.displacement (t • f) b⟫_ℂ)
    ⟪S.expVec h, Complex.I • y⟫_ℂ 0 at hd
  simp only [hOrbit _ hh, inner_smul_right] at hd
  have hp := ((complex_real_deriv.mul_const (pairAmp h f - pairAmp f r)).const_add (pairAmp h r)).sub
    (((complex_real_deriv.pow 2).mul_const (pairAmp f f)).div_const 2)
  have hd' := ((complex_real_deriv.mul_const (pairAmp f g)).const_sub (pairAmp h g)).mul hp.cexp
  have he := hd.unique hd'
  apply mul_left_cancel₀ Complex.I_ne_zero
  change _ = -(1 * pairAmp f g) * Complex.exp (P 0 h) +
    (pairAmp h g - (0 : ℝ) * pairAmp f g) * (Complex.exp (P 0 h) *
      (1 * (pairAmp h f - pairAmp f r) - (2 : ℕ) * ((0 : ℝ) : ℂ) ^ (2 - 1) *
        1 * pairAmp f f / 2)) at he
  norm_num [P] at he
  rw [he]
  linear_combination
    ((pairAmp h f - pairAmp f r) * pairAmp h g - pairAmp f g) *
      Complex.exp (pairAmp h r) * Complex.I_sq

/-- On a one-creator coherent column both maximal ladder domains are
attained. The annihilator has the coherent eigenvalue and the physical
contraction. The creation output has the exact two-creator symbol. -/
theorem oneDateLadder_on_coherentCreator {H : Hilbert} {S : Sectors H} {f g r : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hr : Amplitude r) (L : OneDateLadder S f)
    {b : H.E} (hb : ∀ {h : Amp}, Amplitude h →
      ⟪S.expVec h, b⟫_ℂ = pairAmp h g * Complex.exp (pairAmp h r)) :
    ∃ d, L.graph b (pairAmp f r • b + pairAmp f g • S.expVec r) d ∧
      ∀ {h : Amp}, Amplitude h →
        ⟪S.expVec h, d⟫_ℂ = pairAmp h f * pairAmp h g * Complex.exp (pairAmp h r) := by
  obtain ⟨x, hx, hX⟩ := coherentCreator_stone S hf hg hr L.horizontal hb
  obtain ⟨y, hy, hY⟩ := coherentCreator_stone S (amplitude_smul Complex.I hf) hg hr L.vertical hb
  refine ⟨(1/2 : ℂ) • (y + Complex.I • x), ⟨x, y, hx, hy, ?_, rfl⟩, ?_⟩
  · apply eqByTotal (amplitudeCoherent_total S)
    intro h
    simp only [inner_smul_right, inner_add_right, inner_sub_right, hX h.property, hY h.property,
      hb h.property, S.coherent_pair h.property hr, pair_smul_left, pair_smul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro h hh
    rw [inner_smul_right, inner_add_right, inner_smul_right, hX hh, hY hh,
      pair_smul_left, pair_smul_right, pair_smul_left, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring

end QG.Scalar.Laboratory
