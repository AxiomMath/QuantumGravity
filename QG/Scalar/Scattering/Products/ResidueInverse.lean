import QG.Scalar.Scattering.Products.SingleRange
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Boson.AmpSpace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Order

/-! Inversion and positivity of the residue on physical amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexOrder InnerProductSpace NNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c} (p : Packets x)

theorem single_norm {f : Amp} (hf : Amplitude f) : ‖p.single f‖ = normAmp f := by
  rw [normAmp, ← single_inner p hf hf, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem single_eq_iff {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    p.single f = p.single g ↔ f =ᵐ[volume] g := by
  have hEval : MeasurePreserving (fun k : Shell 1 => k 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  constructor
  · intro h
    have he : oneBody f =ᵐ[volume] oneBody g := by
      exact (single_wave p hf).symm.trans (h ▸ single_wave p hg)
    let e := (MeasurableEquiv.funUnique (Fin 1) Space3).symm
    have hInv : MeasurePreserving e volume volume :=
      (volume_preserving_funUnique (Fin 1) Space3).symm _
    filter_upwards [hInv.quasiMeasurePreserving.ae he] with k hk
    funext i
    exact congrFun hk (fun _ => i)
  · intro h
    apply wave_extensionality x.F
    intro n
    by_cases hn : n = 1
    · subst n
      have hWave : oneBody f =ᵐ[volume] oneBody g := by
        filter_upwards [hEval.quasiMeasurePreserving.ae h] with k hk
        funext i
        exact congrFun hk (i 0)
      exact (single_wave p hf).trans (hWave.trans (single_wave p hg).symm)
    · exact (single_wave_others p hf n hn).trans (single_wave_others p hg n hn).symm

theorem single_sub {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    p.single (f - g) = p.single f - p.single g := by
  let S := fockSectorCoordinates x.F
  have hSub (n : ℕ) (u v : x.H.E) :
      x.F.wave n (u - v) =ᵐ[volume] x.F.wave n u - x.F.wave n v := by
    have hNeg : S.wave n (-v) =ᵐ[volume] -S.wave n v := by
      simpa only [neg_one_smul] using S.wave_smul n (-1 : ℂ) v
    change S.wave n (u - v) =ᵐ[volume] S.wave n u - S.wave n v
    simpa only [sub_eq_add_neg] using (S.wave_add n u (-v)).trans (EventuallyEq.rfl.add hNeg)
  apply wave_extensionality x.F
  intro n
  by_cases hn : n = 1
  · subst n
    exact (single_wave p (amplitude_sub hf hg)).trans
      ((hSub 1 _ _).trans ((single_wave p hf).sub (single_wave p hg))).symm
  · have h : x.F.wave n (p.single f - p.single g) =ᵐ[volume] 0 := by
      simpa only [sub_zero] using (hSub n _ _).trans
        ((single_wave_others p hf n hn).sub (single_wave_others p hg n hn))
    exact (single_wave_others p (amplitude_sub hf hg) n hn).trans h.symm

/-- A residue within the stated norm gap of the identity is onto on physical amplitudes. -/
theorem residue_inverse (p : Packets x) (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      z (a • g + h) =ᵐ[volume] a • z g + z h)
    (hc : ∀ g h, Amplitude g → Amplitude h → g =ᵐ[volume] h → z g =ᵐ[volume] z h)
    {δ : ℝ} (hd : δ < 1/2)
    (hgap : ∀ g, Amplitude g → normAmp (z g - g) ≤ δ * normAmp g) :
    ∃ u : Amp → Amp, ∀ g, Amplitude g → Amplitude (u g) ∧ z (u g) =ᵐ[volume] g := by
  classical
  let P := x.F.number.P {1}
  let V := (P - 1).ker
  let _ : CompleteSpace V := (P - 1).isClosed_ker.completeSpace_coe
  have hMem (v : x.H.E) : v ∈ V ↔ P v = v := by
    change (P - 1) v = 0 ↔ _
    change P v - v = 0 ↔ _
    exact sub_eq_zero
  let put {g : Amp} (hg : Amplitude g) : V :=
    ⟨p.single g, (hMem _).mpr ((single_range p _).mpr ⟨g, hg, rfl⟩)⟩
  have hRange (v : V) : ∃ g, Amplitude g ∧ (v : x.H.E) = p.single g :=
    (single_range p _).mp ((hMem _).mp v.property)
  let Z (v : V) : V := put (hz _ (hRange v).choose_spec.1)
  have hZ (v : V) {g : Amp} (hg : Amplitude g) (hvg : (v : x.H.E) = p.single g) :
      (Z v : x.H.E) = p.single (z g) := by
    let a := (hRange v).choose
    have ha : Amplitude a := (hRange v).choose_spec.1
    have he : p.single a = p.single g := (hRange v).choose_spec.2.symm.trans hvg
    exact (single_eq_iff p (hz a ha) (hz g hg)).mpr (hc a g ha hg ((single_eq_iff p ha hg).mp he))
  have hLip (u v : V) : ‖(Z u - u) - (Z v - v)‖ ≤ (1/2 : ℝ) * ‖u - v‖ := by
    obtain ⟨a, ha, hua⟩ := hRange u
    obtain ⟨b, hb, hvb⟩ := hRange v
    let D := (z a - a) - (z b - b)
    have hD : Amplitude D := amplitude_sub (amplitude_sub (hz a ha) ha) (amplitude_sub (hz b hb) hb)
    have hAB : Amplitude (a - b) := amplitude_sub ha hb
    have hErr : z (a - b) =ᵐ[volume] z a - z b := by
      simpa only [neg_one_smul, sub_eq_neg_add] using hl b a hb ha (-1)
    have hDefect : D =ᵐ[volume] z (a - b) - (a - b) := by
      filter_upwards [hErr] with k hk
      change (z a k - a k) - (z b k - b k) = z (a - b) k - (a k - b k)
      rw [hk]
      change (z a k - a k) - (z b k - b k) = (z a k - z b k) - (a k - b k)
      abel
    have he := (single_eq_iff p hD (amplitude_sub (hz (a - b) hAB) hAB)).mpr hDefect
    change ‖((Z u : x.H.E) - (u : x.H.E)) - ((Z v : x.H.E) - (v : x.H.E))‖ ≤
      (1/2 : ℝ) * ‖(u : x.H.E) - (v : x.H.E)‖
    rw [hZ u ha hua, hZ v hb hvb, hua, hvb, ← single_sub p (hz a ha) ha,
      ← single_sub p (hz b hb) hb, ← single_sub p (amplitude_sub (hz a ha) ha)
        (amplitude_sub (hz b hb) hb), he, ← single_sub p ha hb,
      single_norm p (amplitude_sub (hz (a - b) hAB) hAB), single_norm p hAB]
    exact (hgap _ hAB).trans (mul_le_mul_of_nonneg_right hd.le (Real.sqrt_nonneg _))
  have hOnto (g : Amp) (hg : Amplitude g) : ∃ a, Amplitude a ∧ z a =ᵐ[volume] g := by
    let F (v : V) := put hg - (Z v - v)
    have hF : ContractingWith (1/2 : ℝ≥0) F := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      change dist (F u) (F v) ≤ (1/2 : ℝ) * dist u v
      rw [dist_eq_norm, dist_eq_norm, show F u - F v = -((Z u - u) - (Z v - v)) by
        dsimp only [F]; abel, norm_neg]
      exact hLip u v
    let v := hF.fixedPoint
    have hFix : put hg - (Z v - v) = v := hF.fixedPoint_isFixedPt
    have he := sub_eq_iff_eq_add.mp hFix
    rw [add_comm v, sub_add_cancel] at he
    obtain ⟨a, ha, hva⟩ := hRange v
    have hVec : (Z v : x.H.E) = p.single g := congrArg Subtype.val he.symm
    exact ⟨a, ha, (single_eq_iff p (hz a ha) hg).mp ((hZ v ha hva).symm.trans hVec)⟩
  refine ⟨fun g => if hg : Amplitude g then (hOnto g hg).choose else 0, ?_⟩
  intro g hg
  simpa only [dite_eq_left hg] using (hOnto g hg).choose_spec

theorem residue_positive (z : Amp → Amp) (hz : ∀ g, Amplitude g → Amplitude (z g))
    {δ : ℝ} (hd : δ < 1/2)
    (hgap : ∀ g, Amplitude g → normAmp (z g - g) ≤ δ * normAmp g)
    (hreal : ∀ g, Amplitude g → (pairAmp g (z g)).im = 0) :
    ∀ g, Amplitude g → 0 < normAmp g → 0 < pairAmp g (z g) := by
  intro g hg hPos
  have hDiff := amplitude_sub (hz g hg) hg
  have hPair : pairAmp g (z g - g) = pairAmp g (z g) - pairAmp g g := by
    rw [← ampLp_inner hg hDiff, ampLp_sub (hz g hg) hg, inner_sub_right, ampLp_inner hg (hz g hg),
      ampLp_inner hg hg]
  have hCS := (pair_bound hg hDiff).trans
    (mul_le_mul_of_nonneg_left (hgap g hg) hPos.le)
  have hRe : -(normAmp g * (δ * normAmp g)) ≤ (pairAmp g (z g - g)).re :=
    (neg_le_neg hCS).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [hPair, Complex.sub_re, pair_norm_sq hg, ← Complex.ofReal_pow, Complex.ofReal_re] at hRe
  refine Complex.lt_def.mpr ⟨?_, (hreal g hg).symm⟩
  change 0 < (pairAmp g (z g)).re
  calc
    0 < (1 - δ) * normAmp g ^ 2 := mul_pos (by linarith) (pow_pos hPos _)
    _ ≤ (pairAmp g (z g)).re := by linarith

end QG.Scalar.Scattering
