import QG.Scalar.Dynamics.Einstein.Fluctuations.MeasuredWeyl
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedInverse
import QG.Scalar.Dynamics.Einstein.Fluctuations.ExtractedWord

/-! Fitted and exact inverse labels along the same marked Weyl word. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Geometry.DifferenceProof (mapValid)
open private norm_fluctuation from QG.Scalar.Fields.Operators.MarkedGaussian

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

private theorem moving_pair_zero {a b : ℕ → Amp} (ha : ∀ n, Amplitude (a n))
    (hb : ∀ n, Amplitude (b n)) {C : ℝ} (hB : ∀ n, normAmp (b n) ≤ C)
    (h : Tendsto (fun n => normAmp (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => pairAmp (a n) (b n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hUpper : Tendsto (fun n => normAmp (a n) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using h.mul_const C
  apply squeeze_zero (fun _ => norm_nonneg _) _ hUpper
  intro n
  exact (pair_bound (ha n) (hb n)).trans
    (mul_le_mul_of_nonneg_left (hB n) (Real.sqrt_nonneg _))

/-- A small change of the leading displacement is stable on a moving
coherent column when the two reference labels have bounded amplitude norms. -/
private theorem coherent_displacement_change {H : Hilbert} (S : Sectors H)
    (v : H.E) {a b u : ℕ → Amp}
    (ha : ∀ n, Amplitude (a n)) (hb : ∀ n, Amplitude (b n))
    (hu : ∀ n, Amplitude (u n)) {Cb Cu : ℝ}
    (hB : ∀ n, normAmp (b n) ≤ Cb) (hU : ∀ n, normAmp (u n) ≤ Cu)
    (h : Tendsto (fun n => normAmp (a n - b n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      ‖S.displacement (a n) (S.displacement (u n) v) -
        S.displacement (b n) (S.displacement (u n) v)‖) atTop (𝓝 0) := by
  let δ (n : ℕ) := a n - b n
  have hδ (n : ℕ) : Amplitude (δ n) := amplitude_sub (ha n) (hb n)
  have hL2 : L2Limit (atTop : Filter ℕ) δ 0 :=
    ⟨zero_amplitude, Eventually.of_forall hδ, by simpa only [sub_zero] using h⟩
  have hD : Tendsto (fun n => S.displacement (δ n) v) atTop (𝓝 v) := by
    simpa only [S.displacement_zero] using ordinary_strong S hL2 v
  have hbδ : Tendsto (fun n => pairAmp (b n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hUpper : Tendsto (fun n => Cb * normAmp (δ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h.const_mul Cb
    apply squeeze_zero (fun _ => norm_nonneg _) _ hUpper
    intro n
    exact (pair_bound (hb n) (hδ n)).trans
      (mul_le_mul_of_nonneg_right (hB n) (Real.sqrt_nonneg _))
  have hδu := moving_pair_zero hδ hu hU h
  let φ (n : ℕ) := ordinaryPhase (b n) (δ n)
  let ψ (n : ℕ) := Complex.exp (-2 * Complex.I * (pairAmp (δ n) (u n)).im)
  have hφ : Tendsto φ atTop (𝓝 1) := by
    have hc : Continuous (fun z : ℂ => Complex.exp (-Complex.I * z.im)) := by fun_prop
    simpa [φ, ordinaryPhase, Function.comp_def] using (hc.tendsto 0).comp hbδ
  have hψ : Tendsto ψ atTop (𝓝 1) := by
    have hc : Continuous (fun z : ℂ => Complex.exp (-2 * Complex.I * z.im)) := by fun_prop
    simpa [ψ, Function.comp_def] using (hc.tendsto 0).comp hδu
  have hLimit : Tendsto (fun n => ‖ψ n • S.displacement (δ n) v - φ n • v‖) atTop (𝓝 0) := by
    simpa only [one_smul, sub_self, norm_zero] using
      ((hψ.smul hD).sub (hφ.smul (tendsto_const_nhds (x := v)))).norm
  refine hLimit.congr fun n => ?_
  let D := S.displacement (b n)
  let U := S.displacement (u n)
  have hφN : ‖φ n‖ = 1 := by
    simpa only [φ, ordinaryPhase, Complex.ofReal_neg, mul_neg, neg_mul] using
      Complex.norm_exp_I_mul_ofReal (-(pairAmp (b n) (δ n)).im)
  have hProd : D (S.displacement (δ n) (U v)) = φ n • S.displacement (a n) (U v) := by
    rw [S.displacement_mul (hb n) (hδ n)]
    rw [show b n + δ n = a n by dsimp only [δ]; abel]
  have hSwap : S.displacement (δ n) (U v) = ψ n • U (S.displacement (δ n) v) :=
    S.displacement_swap (hδ n) (hu n) v
  rw [← (U.norm_map (_ - _)), map_sub, map_smul, map_smul, ← hSwap,
    ← (D.norm_map (_ - _)), map_sub, hProd, map_smul, ← smul_sub, norm_smul, hφN, one_mul]

private def inverseLabels (T : History → Tangent) (s : List (History × Amp)) : List Amp :=
  s.map fun a => (T a.1).inverse a.2

private def inverseWeylWord (S : Sectors x.H) (T : History → Tangent)
    (s : List (History × Amp)) : Op x.H :=
  ((inverseLabels T s).map fun a => unitaryOp (S.displacement a)).prod

/-- A common extraction for the marked letters supplies the uniform
characteristic for every fixed list of probes. -/
theorem uniform_characteristic_of_extracted
    {w : Field x} {T : History → Tangent} {S : Sectors x.H}
    {A : Shear c} {B₀ : WhiteBasis} (hx : x.θ.boundary = A.boundary S B₀)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) {U : Set History}
    {B : ℝ} (hB : 1 ≤ B)
    (hBound : ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((T h).inverse f) ≤ B * normAmp f)
    (hInsert : CutInsertions w S) {e : Canonical.Background x} (ht : ExtractedTransport w e S T U) :
    ∀ F : List Amp, (∀ f ∈ F, Probe c f) → ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ d ∈ U, ∀ h : List History, h.length = F.length → (∀ a ∈ h, Mark d a) →
        let s := h.zip F
        ‖ev x.o (s.map (fluctuation w L)).prod -
          gaussianWord (s.map fun a => (T a.1).inverse a.2)‖ < ε := by
  classical
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hNorm : ‖x.o‖ = 1 := by rw [ho, S.vac_norm]
  have hAmp (F : List Amp) (hProbe : ∀ f ∈ F, Probe c f) (h : List History) :
      ∀ a ∈ inverseLabels T (h.zip F), Amplitude a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact mapValid (T b.1).continuous.2 (hProbe b.2 (List.of_mem_zip hb).2).1
  have hWords (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hPos : ∀ n, 0 < L n)
      (d : ℕ → History) (hd : ∀ n, d n ∈ U) :
      ∀ (F : List Amp), (∀ f ∈ F, Probe c f) → ∀ (h : ℕ → List History),
        (∀ n, (h n).length = F.length) → (∀ n a, a ∈ h n → Mark (d n) a) →
        WordTransport w e S T L F h →
        ∃ v : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L v ∧ (∀ n, ‖v n‖ = 1) ∧
          Tendsto (fun n => ‖(((h n).zip F).map (fluctuation w (L n))).prod x.o -
            cutEntry x (L n) (v n)‖) atTop (𝓝 0) ∧
          Tendsto (fun n => ‖v n - inverseWeylWord S T ((h n).zip F) x.o‖) atTop (𝓝 0) := by
    intro F
    induction F with
    | nil =>
      intro _ h _ _ _
      refine ⟨fun _ => x.o, ho.symm ▸ ?_, fun _ => hNorm, ?_, ?_⟩
      · exact JointColumn.vacuum S c.hbar hL
      · apply tendsto_const_nhds.congr
        intro n
        simp [cutEntry_vacuum hJ (hPos n)]
      · apply tendsto_const_nhds.congr
        intro n
        simp [inverseWeylWord, inverseLabels]
    | cons f F ih =>
      intro hProbe h hLen hMark hTransport
      have hf := hProbe f List.mem_cons_self
      have hTailProbe (a : Amp) (ha : a ∈ F) : Probe c a :=
        hProbe a (List.mem_cons_of_mem _ ha)
      let head (n : ℕ) := (h n).headD []
      let tail (n : ℕ) := (h n).tail
      obtain ⟨hFirst, hRest⟩ := hTransport
      change MarkTransport w e S T L head at hFirst
      have hSplit (n : ℕ) : h n = head n :: tail n := by
        cases he : h n with
        | nil => have hl := hLen n; simp [he] at hl
        | cons a l => simp [head, tail, he]
      have hTailLen (n : ℕ) : (tail n).length = F.length := by
        have hl := hLen n
        rw [hSplit n] at hl
        exact Nat.succ.inj hl
      have hHead (n : ℕ) : Mark (d n) (head n) := hMark n _ (by rw [hSplit n]; exact List.mem_cons_self)
      have hTail (n : ℕ) (a : History) (ha : a ∈ tail n) : Mark (d n) a :=
        hMark n a (by rw [hSplit n]; exact List.mem_cons_of_mem _ ha)
      obtain ⟨v, hv, hvN, hPhy, hOrd⟩ := ih hTailProbe tail hTailLen hTail hRest
      obtain ⟨R,_⟩ := hFirst.read hf
      let g := R.g
      let a (n : ℕ) := (T (head n)).inverse f
      let s (n : ℕ) := (tail n).zip F
      let u (n : ℕ) := (inverseLabels T (s n)).sum
      have ha (n : ℕ) : Amplitude (a n) := mapValid (T (head n)).continuous.2 hf.1
      have haB (n : ℕ) : normAmp (a n) ≤ B * normAmp f :=
        hBound (d n) (hd n) (head n) (hHead n) f hf.1
      have huB (n : ℕ) : Amplitude (u n) ∧ normAmp (u n) ≤ B * (F.map normAmp).sum :=
        markedInverseZipBound T (hBound (d n) (hd n)) F (fun b hb => (hTailProbe b hb).1)
          (tail n) (hTailLen n) (hTail n)
      obtain ⟨hv', hStep'⟩ := R.displacement hx hF hJ hPos hL hf (hInsert L hL hPos f hf)
        (mul_nonneg (zero_le_one.trans hB) (Real.sqrt_nonneg _)) haB hv hvN
      have hMove := coherent_displacement_change S x.o R.label ha (fun n => (huB n).1)
        haB (fun n => (huB n).2) R.limit
      have hOrdMove : Tendsto (fun n =>
          ‖S.displacement (g n) (inverseWeylWord S T (s n) x.o) -
            S.displacement (a n) (inverseWeylWord S T (s n) x.o)‖) atTop (𝓝 0) := by
        refine hMove.congr fun n => ?_
        rw [inverseWeylWord, ordinary_displacement_word S _ (hAmp F hTailProbe (tail n)),
          map_smul, map_smul, ← smul_sub, norm_smul,
          show ∀ r : ℝ, ‖cis r‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]
      refine ⟨fun n => S.displacement (g n) (v n), hv',
        fun n => ((S.displacement (g n)).norm_map _).trans (hvN n), ?_, ?_⟩
      · have hlim := hPhy.add hStep'
        rw [zero_add] at hlim
        apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
        intro n
        simp only [hSplit n, List.zip_cons_cons, List.map_cons, List.prod_cons,
          mul_apply_eq_comp]
        refine (norm_sub_le_norm_sub_add_norm_sub _
          (fluctuation w (L n) (head n,f) (cutEntry x (L n) (v n))) _).trans ?_
        rw [← map_sub, norm_fluctuation]
      · have hlim := hOrd.add hOrdMove
        rw [zero_add] at hlim
        apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
        intro n
        have he : inverseWeylWord S T ((h n).zip (f :: F)) x.o =
            S.displacement (a n) (inverseWeylWord S T (s n) x.o) := by
          rw [hSplit n]
          rfl
        rw [he]
        refine (norm_sub_le_norm_sub_add_norm_sub _
          (S.displacement (g n) (inverseWeylWord S T (s n) x.o)) _).trans ?_
        rw [← map_sub, LinearIsometryEquiv.norm_map]
  intro F hProbe ε hε
  refine ht.eventually_zip F (fun L s =>
    ‖ev x.o (s.map (fluctuation w L)).prod - gaussianWord (inverseLabels T s)‖ < ε) ?_
  intro L d h hL hPos hd hLen hMarks hTransport
  obtain ⟨v, _, _, hPhysical, hOrdinary⟩ := hWords L hL hPos d hd F hProbe h hLen hMarks hTransport
  have hlim := hPhysical.add hOrdinary
  rw [zero_add] at hlim
  have hBounded (n : ℕ) :
      ‖ev x.o (((h n).zip F).map (fluctuation w (L n))).prod -
        gaussianWord (inverseLabels T ((h n).zip F))‖ ≤
      ‖(((h n).zip F).map (fluctuation w (L n))).prod x.o - cutEntry x (L n) (v n)‖ +
        ‖v n - inverseWeylWord S T ((h n).zip F) x.o‖ := by
    have hGauss : ev x.o (inverseWeylWord S T ((h n).zip F)) =
        gaussianWord (inverseLabels T ((h n).zip F)) := by
      rw [ho]
      exact ordinary_gaussian_word S _ (hAmp F hProbe (h n))
    have hInner : ⟪x.o,inverseWeylWord S T ((h n).zip F) x.o⟫_ℂ =
        ⟪x.o,cutEntry x (L n) (inverseWeylWord S T ((h n).zip F) x.o)⟫_ℂ := by
      rw [← (cutEntry x (L n)).inner_map_map x.o (inverseWeylWord S T ((h n).zip F) x.o),
        cutEntry_vacuum hJ (hPos n)]
    rw [← hGauss, ev, ev, hInner, ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hNorm, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (cutEntry x (L n) (v n)) _).trans ?_
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact (hlim.eventually (gt_mem_nhds hε)).mono fun n hn => (hBounded n).trans_lt hn

/-- Full marked transport supplies the uniform characteristic by taking
the identity extraction. -/
theorem uniform_characteristic_of_transport
    {w : Field x} {T : History → Tangent} {S : Sectors x.H}
    {A : Shear c} {B₀ : WhiteBasis} (hx : x.θ.boundary = A.boundary S B₀)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) {U : Set History}
    {B : ℝ} (hB : 1 ≤ B)
    (hBound : ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((T h).inverse f) ≤ B * normAmp f)
    (hInsert : CutInsertions w S) {e : Canonical.Background x} (ht : FamilyTransport w e S T U) :
    ∀ F : List Amp, (∀ f ∈ F, Probe c f) → ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ d ∈ U, ∀ h : List History, h.length = F.length → (∀ a ∈ h, Mark d a) →
        let s := h.zip F
        ‖ev x.o (s.map (fluctuation w L)).prod -
          gaussianWord (s.map fun a => (T a.1).inverse a.2)‖ < ε :=
  uniform_characteristic_of_extracted hx hF hJ hB hBound hInsert ht.extract

end QG.Scalar.Dynamics.Einstein
