import QG.Scalar.Fields.Slices.Source
import QG.Scalar.Fields.Reconstruction.RankTests
import QG.Spectral.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Macroscopic marked Fourier readings from the individual field fluctuations. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Spectral

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem cis_mul (s t : ℝ) : cis (s + t) = cis s * cis t := by
  rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem cis_dist_le (s t : ℝ) : ‖cis s - cis t‖ ≤ ‖s - t‖ := by
  have he : cis s = cis (s - t) * cis t := by rw [← cis_mul, sub_add_cancel]
  have hh : cis s - cis t = (cis (s - t) - 1) * cis t := by rw [he, sub_mul, one_mul]
  rw [hh, norm_mul, cis_norm, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A first spectral graph controls the phase error with the same constant. -/
theorem spectral_phase_error (A : Spectrum H) {v u : H.E}
    (hu : Graph A.operator v u) (a : ℝ) :
    ‖A.bounded (wave 1) v - cis a • v‖ ≤ ‖u - a • v‖ := by
  have he (t : ℝ) : wave 1 t = cis t := by simp [wave,cis]
  have h1 := graphAdd (waveBB 1).1 measurable_const (graphBounded A (waveBB 1) v)
    (graphConst A v (-cis a))
  have h2 := graphAdd freqMeas measurable_const hu (graphConst A v (-(a : ℂ)))
  have he1 : wave 1 + (fun _ => -cis a) = fun t => cis t - cis a := by
    funext t
    simp [he, sub_eq_add_neg]
  have he2 : freq + (fun _ => -(a : ℂ)) = fun t : ℝ => ((t - a : ℝ) : ℂ) := by
    funext t
    simp [freq, sub_eq_add_neg]
  rw [he1, neg_smul, ← sub_eq_add_neg] at h1
  rw [he2, neg_smul, ← sub_eq_add_neg, Complex.coe_smul] at h2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [graphNorm A _ h1, graphNorm A _ h2]
  · apply integral_mono
    · exact (A.domain _ (by unfold cis; fun_prop) v).mp h1.choose
    · exact (A.domain _ (by fun_prop) v).mp h2.choose
    · intro t
      change ‖cis t - cis a‖ ^ 2 ≤ ‖((t - a : ℝ) : ℂ)‖ ^ 2
      rw [Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (cis_dist_le t a) 2
  · fun_prop
  · unfold cis
    fun_prop

private def macroUnitary (w : Field x) (L : ℝ) (h : History) (f : Amp) : Unitary x.H x.H :=
  ((run w L h).trans (w.W (responseProbe L f))).trans (run w L h).symm

private theorem macroUnitary_op (w : Field x) (L : ℝ) (h : History) (f : Amp) :
    unitaryOp (macroUnitary w L h f) = macroscopic w L h f := rfl

/-- The prescribed macroscopic marked unitary is controlled by the rms of the
actual physical generator on the reached state. -/
theorem macroscopic_of_rms (w : Field x) {L : ℝ} (hL : 0 < L) (h : History)
    {f : Amp} (hf : Amplitude f) {a δ : ℝ}
    (hr : rms (w.Φ (responseProbe L f)) (run w L h x.o) a δ) :
    ‖macroscopic w L h f x.o - cis a • x.o‖ < δ := by
  obtain ⟨u,hu,hδ⟩ := hr
  have hφ : Amplitude (responseProbe L f) := line_valid (dilate_valid hL hf) _
  have hphase := (w.physical _ hφ).1 1 (run w L h x.o)
  simp only [one_smul] at hphase
  change w.W (responseProbe L f) (run w L h x.o) =
    (w.Φ (responseProbe L f)).bounded (wave 1) (run w L h x.o) at hphase
  have he : macroscopic w L h f x.o - cis a • x.o =
      (run w L h).symm ((w.Φ (responseProbe L f)).bounded (wave 1) (run w L h x.o) -
        cis a • run w L h x.o) := by
    rw [← hphase, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [he, LinearIsometryEquiv.norm_map]
  exact (spectral_phase_error _ hu a).trans_lt hδ

private theorem word_isometry (U : List (Unitary H H)) :
    ∃ V : Unitary H H, (U.map unitaryOp).prod = unitaryOp V := by
  induction U with
  | nil => exact ⟨LinearIsometryEquiv.refl ℂ H.E,rfl⟩
  | cons u U ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨v.trans u, by rw [List.map_cons,List.prod_cons,hv]; rfl⟩

private theorem unitary_phase_adjoint (U : Unitary H H) (a : ℂ) (ha : ‖a‖ = 1) (v : H.E) :
    ‖(unitaryOp U).adjoint v - conj a • v‖ = ‖U v - a • v‖ := by
  have he : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  rw [he, ← U.norm_map, map_sub, map_smul]
  change ‖U (U.symm v) - conj a • U v‖ = _
  rw [U.apply_symm_apply]
  have hu : conj a * a = 1 := by
    rw [mul_comm, Complex.mul_conj', ha, Complex.ofReal_one, one_pow]
  rw [norm_sub_rev, ← show conj a • (U v - a • v) = conj a • U v - v by
    rw [smul_sub, smul_smul, hu, one_smul], norm_smul, Complex.norm_conj, ha, one_mul]

private theorem cis_product {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (L.map (cis ∘ f)).prod = cis ((L.map f).sum) := by
  induction L with
  | nil => simp [cis]
  | cons i L ih => simp [ih,cis_mul]

/-- Ordered macroscopic words do not accumulate any loss beyond the sum of the
individual phase errors on the same input vector. -/
theorem ordered_phase_error {ι : Type*} (L : List ι) (U : ι → Unitary H H)
    (p : ι → ℝ) (v : H.E) :
    ‖(L.map (unitaryOp ∘ U)).prod v - (L.map (cis ∘ p)).prod • v‖ ≤
      (L.map fun i => ‖U i v - cis (p i) • v‖).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    let B := (L.map (unitaryOp ∘ U)).prod
    let b := (L.map (cis ∘ p)).prod
    have hb : ‖b‖ = 1 := by dsimp only [b]; rw [cis_product, cis_norm]
    have hs : U i (B v) - (cis (p i) * b) • v =
        U i (B v - b • v) + b • (U i v - cis (p i) • v) := by
      rw [map_sub,map_smul,smul_sub,smul_smul,mul_comm b]
      abel
    change ‖U i (B v) - (cis (p i) * b) • v‖ ≤ _
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,norm_smul,hb,one_mul,add_comm]
    exact add_le_add_right ih _

private theorem word_phase_adjoint (U : List (Unitary H H)) (a : ℂ) (ha : ‖a‖ = 1)
    (v : H.E) :
    ‖((U.map unitaryOp).prod).adjoint v - conj a • v‖ =
      ‖(U.map unitaryOp).prod v - a • v‖ := by
  obtain ⟨V, hV⟩ := word_isometry U
  rw [hV]
  exact unitary_phase_adjoint V a ha v

private theorem norm_sum_smul_error {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : List (ℂ × ι)) (A B : ι → E) :
    ‖(P.map fun q => q.1 • A q.2).sum - (P.map fun q => q.1 • B q.2).sum‖ ≤
      (P.map fun q => ‖q.1‖ * ‖A q.2 - B q.2‖).sum := by
  induction P with
  | nil => simp
  | cons q P ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, ← smul_sub]
    exact (norm_add_le _ _).trans (by rw [norm_smul]; exact add_le_add_right ih _)

private theorem weighted_list_error {ι : Type*} (P : List (ℂ × ι)) (f : ι → ℝ) (t : ℝ)
    (hf : ∀ q ∈ P, f q.2 ≤ t) :
    (P.map fun q => ‖q.1‖ * f q.2).sum ≤ t * (P.map fun q => ‖q.1‖).sum := by
  rw [mul_comm, ← List.sum_map_mul_right]
  exact List.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hf q hq) (norm_nonneg _)

private theorem sum_apply {ι : Type*} (P : List ι) (A : ι → Op H) (v : H.E) :
    (P.map A).sum v = (P.map fun q => A q v).sum := by
  induction P with
  | nil => simp
  | cons q P ih => simp [ih]

private theorem sum_smul {ι : Type*} (P : List ι) (a : ι → ℂ) (v : H.E) :
    (P.map a).sum • v = (P.map fun q => a q • v).sum := by
  induction P with
  | nil => simp
  | cons q P ih => simp [add_smul, ih]

/-- The real part of a weighted unitary word sum has the same approximation
bound as the original sum on the given vector. -/
theorem real_word_sum_error {ι : Type*} (P : List (ℂ × ι)) (U : ι → List (Unitary H H))
    (p : ι → ℝ) (v : H.E) (t : ℝ)
    (h : ∀ q ∈ P, ‖((U q.2).map unitaryOp).prod v - cis (p q.2) • v‖ ≤ t) :
    let O := (P.map fun q => q.1 • ((U q.2).map unitaryOp).prod).sum
    let a := (P.map fun q => q.1 * cis (p q.2)).sum
    ‖((2 : ℝ)⁻¹ • (O + O.adjoint)) v - a.re • v‖ ≤ t * (P.map fun q => ‖q.1‖).sum := by
  let B (i : ι) := ((U i).map unitaryOp).prod
  let O := (P.map fun q => q.1 • B q.2).sum
  let a := (P.map fun q => q.1 * cis (p q.2)).sum
  let M := t * (P.map fun q => ‖q.1‖).sum
  have h₁ : ‖O v - a • v‖ ≤ M := by
    dsimp only [O,a]
    rw [sum_apply, sum_smul]
    simp only [smul_apply, mul_smul]
    exact (norm_sum_smul_error P (fun i => B i v) (fun i => cis (p i) • v)).trans
      (weighted_list_error P (fun i => ‖B i v - cis (p i) • v‖) t h)
  have h₂ : ‖O.adjoint v - conj a • v‖ ≤ M := by
    have ho : O.adjoint = (P.map fun q => conj q.1 • (B q.2).adjoint).sum := by
      change (ContinuousLinearMap.adjoint (P.map fun q => q.1 • B q.2).sum) = _
      rw [map_list_sum]
      simp only [List.map_map, Function.comp_def, map_smulₛₗ]
    have ha : conj a = (P.map fun q => conj q.1 * conj (cis (p q.2))).sum := by
      dsimp only [a]
      rw [map_list_sum]
      simp only [List.map_map, Function.comp_def, map_mul]
    rw [ho,ha,sum_apply,sum_smul]
    simp only [smul_apply, mul_smul]
    let Q := P.map fun q => (conj q.1, q.2)
    have hQ : ∀ q ∈ Q, ‖(B q.2).adjoint v - conj (cis (p q.2)) • v‖ ≤ t := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact (word_phase_adjoint (U r.2) _ (cis_norm _) v).le.trans (h r hr)
    have hb := (norm_sum_smul_error Q (fun i => (B i).adjoint v)
      (fun i => conj (cis (p i)) • v)).trans (weighted_list_error Q (fun i => ‖(B i).adjoint v - conj (cis (p i)) • v‖) t hQ)
    simpa only [Q, List.map_map, Function.comp_def, Complex.norm_conj, M] using hb
  change ‖((2 : ℝ)⁻¹ • (O + O.adjoint)) v - a.re • v‖ ≤ M
  have he : ((2 : ℝ)⁻¹ • (O + O.adjoint)) v - a.re • v =
      (2 : ℝ)⁻¹ • ((O v - a • v) + (O.adjoint v - conj a • v)) := by
    have hs : (2 : ℝ)⁻¹ • ((a + conj a) • v) = a.re • v := by
      rw [Complex.add_conj, Complex.coe_smul, smul_smul]
      congr 1
      ring
    rw [smul_apply, add_apply, ← add_sub_add_comm, ← add_smul, smul_sub, hs]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)).trans
    (by ring_nf; rfl)

/-- Basis coordinates on the actual reached slices at the sampling nodes. -/
def readingCoordinates (e : Canonical.Background x) (b : ℕ → Amp) (d : History) (i : ℕ)
    (p : Four) {n : ℕ} (a : Sampling n) : SampleSpace a :=
  fun j k => ell c (coordinate c b k.val) (Canonical.segment e d i (p + a.offset j).1)

/-- The physical field reading at every mark of a history. The energy and
momentum measurements in `Canonical.Moves` are separate requirements. -/
def MarkedFieldRms (w : Field x) (e : Canonical.Background x)
    (L δ : ℝ) (d : History) (f : Amp) : Prop :=
  ∀ h, Mark d h →
    rms (w.Φ (responseProbe L f)) (run w L h x.o) (ell c f (Canonical.follow e h)) δ

theorem markedFieldRms_of_moves (w : Field x) (e : Canonical.Background x)
    {L δ : ℝ} {d : History} {f : Amp} (hm : Canonical.Moves w e L δ d f) :
    MarkedFieldRms w e L δ d f :=
  fun h hh => (hm h hh).1

/-- The prescribed quantum reading is controlled by the coordinate-probe rms
errors at the sampling nodes, with the exact coefficient cost of its list. -/
theorem quantizeRead_error (w : Field x) (e : Canonical.Background x)
    {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} {a : Sampling n} (P : PolynomialRead a)
    {L : ℝ} (hL : 0 < L) {d : History} (hd : Canonical.Regular e d)
    {i : ℕ} (hi : i < d.length) (p : Four)
    (hnode : ∀ j, (p + a.offset j).1 ∈ interior d i) {δ : ℝ}
    (hm : ∀ q ∈ P, ∀ j, MarkedFieldRms w e L δ d (rankTest c b (q.2 j))) :
    ‖quantizeRead w b L d i p P x.o -
      (FourierRead P (readingCoordinates e b d i p a)).re • x.o‖ ≤
      (a.count * δ) * (P.map fun q => ‖q.1‖).sum := by
  let h (j : Fin a.count) := atDate d i (p + a.offset j).1
  let U (u : SampleSpace a) (j : Fin a.count) := macroUnitary w L (h j) (rankTest c b (u j))
  let f (u : SampleSpace a) (j : Fin a.count) := ∑ k, u j k * readingCoordinates e b d i p a j k
  have hletter (q : ℂ × SampleSpace a) (hq : q ∈ P) (j : Fin a.count) :
      ‖U q.2 j x.o - cis (f q.2 j) • x.o‖ ≤ δ := by
    have hp := rankTest_probe c hb (q.2 j)
    have hr := hm q hq j (h j) (date_mark d hi (hnode j)).1
    have hy := (segment_branch e hd hi (hnode j)).ball.1
    rw [show h j = atDate d i (p + a.offset j).1 from rfl, follow_date e hi (hnode j),
      ell_rankTest c hb (q.2 j) hy] at hr
    exact (macroscopic_of_rms w hL (h j) hp.1 hr).le
  have hw (q : ℂ × SampleSpace a) (hq : q ∈ P) :
      ‖((List.ofFn (U q.2)).map unitaryOp).prod x.o - cis (∑ j, f q.2 j) • x.o‖ ≤
        (a.count : ℝ) * δ := by
    have hh := ordered_phase_error (List.finRange a.count) (U q.2) (f q.2) x.o
    have hsum : ((List.finRange a.count).map (f q.2)).sum = ∑ j, f q.2 j := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [cis_product, hsum] at hh
    have hh' : (List.finRange a.count).map (unitaryOp ∘ U q.2) =
        (List.ofFn (U q.2)).map unitaryOp := by
      rw [List.ofFn_eq_map, List.map_map]
    rw [hh'] at hh
    refine hh.trans ?_
    have hconst : (List.finRange a.count).map (fun _ => δ) = List.replicate a.count δ := by simp
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← hconst]
    exact List.sum_le_sum fun j _ => hletter q hq j
  have hr := real_word_sum_error P (fun u => List.ofFn (U u)) (fun u => ∑ j, f u j) x.o
    ((a.count : ℝ) * δ) hw
  have hmap (u : SampleSpace a) :
      (List.ofFn (U u)).map unitaryOp =
        List.ofFn (fun j => macroscopic w L (h j) (rankTest c b (u j))) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
    rfl
  simpa only [hmap, quantizeRead, FourierRead, f, h] using hr

theorem goodFamily_regular (e : Canonical.Background x) {D : Set History}
    (hD : Canonical.GoodFamily e D) {d : History} (hd : d ∈ D) : Canonical.Regular e d := by
  rcases hD with hD | ⟨d₀, hd₀, rfl⟩
  · obtain ⟨η, hη, hstart⟩ := hD.2.1
    intro i
    obtain ⟨hy, δ, hδ, hb, hsmall, htime⟩ := hstart d hd i
    exact ⟨hy, δ, hδ, hb, by linarith, by linarith⟩
  · have he : d = d₀ := hd
    exact he ▸ hd₀

/-- Individual rms limits suffice for the prescribed finite quantum reading.
The estimate is uniform over histories and centres with interior nodes. -/
theorem quantizeRead_tendsto_of_field_rms (w : Field x) (e : Canonical.Background x)
    {b : ℕ → Amp} (hb : XBasis b) {D : Set History} (hD : Canonical.GoodFamily e D)
    (hm : ∀ f, Probe c f → ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    {n : ℕ} {a : Sampling n} (P : PolynomialRead a) {i : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ D, i < d.length → ∀ p : Four,
      (∀ j, (p + a.offset j).1 ∈ interior d i) →
      ‖quantizeRead w b L d i p P x.o -
        (FourierRead P (readingCoordinates e b d i p a)).re • x.o‖ < ε := by
  let cost := (a.count : ℝ) * (P.map fun q => ‖q.1‖).sum
  have hcost : 0 ≤ cost := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply List.sum_nonneg
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact norm_nonneg _
  let δ := ε / (1 + cost)
  have hδ : 0 < δ := div_pos hε (by linarith)
  classical
  have hm' : ∀ᶠ L in atTop, ∀ q ∈ P, ∀ j : Fin a.count,
      ∀ d ∈ D, MarkedFieldRms w e L δ d (rankTest c b (q.2 j)) := by
    have hfin : {q | q ∈ P}.Finite := List.finite_toSet P
    apply hfin.eventually_all.mpr
    intro q _
    apply Filter.eventually_all.mpr
    intro j
    exact hm _ (rankTest_probe c hb (q.2 j)) _ hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hm'] with L hL hmove
  intro d hd hi p hp
  refine (quantizeRead_error w e hb P hL (goodFamily_regular e hD hd) hi p hp
    (fun q hq j => hmove q hq j d hd)).trans_lt ?_
  have he : (a.count * δ) * (P.map fun q => ‖q.1‖).sum = δ * cost := by
    dsimp only [cost]
    ring
  rw [he]
  have hh : δ * (1 + cost) = ε := div_mul_cancel₀ _ (by linarith)
  linarith only [hh,hδ]

/-- A fixed finite menu of polynomials has one large-scale threshold for
every choice from the menu, including choices depending on the centre. -/
theorem quantizeRead_menu_tendsto_of_field_rms (w : Field x) (e : Canonical.Background x)
    {b : ℕ → Amp} (hb : XBasis b) {D : Set History} (hD : Canonical.GoodFamily e D)
    (hm : ∀ f, Probe c f → ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    {n : ℕ} {a : Sampling n} {M : Set (PolynomialRead a)} (hM : M.Finite)
    {i : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ P ∈ M, ∀ d ∈ D, i < d.length → ∀ p : Four,
      (∀ j, (p + a.offset j).1 ∈ interior d i) →
      ‖quantizeRead w b L d i p P x.o -
        (FourierRead P (readingCoordinates e b d i p a)).re • x.o‖ < ε :=
  hM.eventually_all.mpr fun P _ => quantizeRead_tendsto_of_field_rms w e hb hD hm P hε

end QG.Scalar.Fields
