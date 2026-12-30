import QG.Scalar.Fields.Reconstruction.ReadingTransfer
import QG.Scalar.Fields.Reconstruction.SampledJets
import QG.Scalar.Fields.Returns.Laws.CountLimit

/-! Reconstruction on a stored regular wait from its finite classical samples. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius
namespace QG.Scalar.Fields
open ScalarModel Boson

variable {c : Constants} {x : Realized c}

private theorem ein_of_fieldEq {g : Metric4} {φ : Function4} {p : Four}
    (hg : IsUnit (g p).det) (he : fieldEq c g φ p = 0) :
    ein g p = (8 * Real.pi * c.G) • stress g φ p := by
  have hz := congrArg Prod.fst he
  change raise (g p) ((-c.gamma⁻¹) • ein g p + (2 : ℝ)⁻¹ • stress g φ p) = 0 at hz
  let A := (-c.gamma⁻¹) • ein g p + (2 : ℝ)⁻¹ • stress g φ p
  have hA := congrArg (fun B : Tensor => g p * B * g p) hz
  change g p * ((g p)⁻¹ * A * (g p)⁻¹) * g p = g p * 0 * g p at hA
  rw [← Matrix.mul_assoc (g p) ((g p)⁻¹ * A) (g p)⁻¹, ← Matrix.mul_assoc (g p) (g p)⁻¹ A,
    Matrix.mul_nonsing_inv _ hg, Matrix.one_mul, Matrix.mul_assoc A (g p)⁻¹ (g p),
    Matrix.nonsing_inv_mul _ hg, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at hA
  have hc : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hs := congrArg (fun B : Tensor => c.gamma • B) hA
  change c.gamma • ((-c.gamma⁻¹) • ein g p + (2 : ℝ)⁻¹ • stress g φ p) = c.gamma • 0 at hs
  rw [smul_add, smul_smul, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_one_smul, smul_zero] at hs
  have hc' : c.gamma * (2 : ℝ)⁻¹ = 8 * Real.pi * c.G := by unfold Constants.gamma; ring
  rw [hc', neg_add_eq_sub, sub_eq_zero] at hs
  exact hs.symm

/-- The raised Euler--Lagrange equation of a regular stored wait yields the
covariant Einstein equation with the exact coefficient in the reading target. -/
theorem wait_einstein (e : Canonical.Background x) {d : History} (hd : Canonical.Regular e d)
    {i : ℕ} (hi : i < d.length) {p : Four} (hp : p.1 ∈ interior d i) :
    ein (Canonical.waitMetric e d i) p =
      (8 * Real.pi * c.G) • stress (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p := by
  obtain ⟨δ, hδ, hsz, _, ht, _, _⟩ := e.regularOpening hd hi
  have hY := (hd ⟨i,hi⟩).1
  have hsol := e.evolution _ δ hY hsz hδ
  have htp := ht hp
  have he := (hsol.2.2 p.1 (abs_le.mpr ⟨htp.1.le, htp.2.le⟩)).2.2.2 p.2
  have hm := (segment_branch e hd hi hp).stationary.margins p.2
  have hdet : (Canonical.waitMetric e d i p).det < 0 := by
    simpa only [Pi.zero_apply, add_zero, Canonical.waitMetric, metricPath] using hm.2.2.2
  exact ein_of_fieldEq (isUnit_iff_ne_zero.mpr hdet.ne) he

private theorem reading_residual_bound (e : Canonical.Background x) {d : History}
    (hd : Canonical.Regular e d) {i : ℕ} (hi : i < d.length) {p : Four}
    (hp : p.1 ∈ interior d i) (O : Reading → Op x.H) {δ : ℝ}
    (hO : ∀ r, ‖O r x.o - r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p • x.o‖ < δ)
    (a j : Index) :
    ‖(O (.einstein a j) - (8 * Real.pi * c.G) • O (.matter a j)) x.o‖ <
      δ * (1 + |8 * Real.pi * c.G|) := by
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let K := 8 * Real.pi * c.G
  have he : ein g p a j = K * stress g φ p a j := by
    exact congrArg (fun T : Tensor => T a j) (wait_einstein e hd hi hp)
  have heq : (O (.einstein a j) - K • O (.matter a j)) x.o =
      (O (.einstein a j) x.o - ein g p a j • x.o) -
        K • (O (.matter a j) x.o - stress g φ p a j • x.o) := by
    have hs : ein g p a j • x.o = K • (stress g φ p a j • x.o) := by rw [he, mul_smul]
    rw [sub_apply, smul_apply, hs, smul_sub]
    abel
  rw [heq]
  apply (norm_sub_le _ _).trans_lt
  rw [norm_smul, Real.norm_eq_abs, mul_add, mul_one, mul_comm δ]
  have h₁ := hO (.einstein a j)
  have h₂ := hO (.matter a j)
  exact add_lt_add_of_lt_of_le h₁ (mul_le_mul_of_nonneg_left h₂.le (abs_nonneg K))

/-- A finite polynomial menu and the two classical approximations imply both
limits required of the actual quantum readings at a fixed sampling scale. -/
theorem readingAt_of_classical (w : Field x) (e : Canonical.Background x)
    {b : ℕ → Amp} (hb : XBasis b) {D : Set History} (hD : Canonical.GoodFamily e D)
    (hm : ∀ f, Probe c f → ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    {i : ℕ} {K : Set Four} (hK : Inside D i K)
    (φ : Function4) {n : ℕ} {a : Sampling n} (P : Four → Reading → PolynomialRead a)
    {M : Set (PolynomialRead a)} (hM : M.Finite) (hPM : ∀ p ∈ K, ∀ r, P p r ∈ M)
    (hnode : ∀ d ∈ D, ∀ p ∈ K, ∀ j, (p + a.offset j).1 ∈ interior d i)
    {δ : ℝ} (hδ : 0 < δ) (hinterp : ∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p φ r (P p r))
    (hn : ((n : ℝ) + 1)⁻¹ ≤ δ)
    (hcl : ∀ d ∈ D, ∀ p ∈ K, ∀ r,
      |Canonical.finiteRead e b φ p a (readingCoordinates e b d i p a) r -
        r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p| ≤ δ) :
    ∀ᶠ L in atTop, ∀ d ∈ D, ∀ p ∈ K,
      let O := fun r => quantizeRead w b L d i p (P p r)
      (∀ r, ‖O r x.o - r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p • x.o‖ <
        3 * δ) ∧
      ∀ a j, ‖(O (.einstein a j) - (8 * Real.pi * c.G) • O (.matter a j)) x.o‖ <
        (3 * δ) * (1 + |8 * Real.pi * c.G|) := by
  filter_upwards [quantizeRead_menu_tendsto_of_field_rms w e hb hD hm hM (i := i) hδ] with L hL
  intro d hd p hp
  have hi := (hK.2 d hd).1
  let O := fun r => quantizeRead w b L d i p (P p r)
  let u := readingCoordinates e b d i p a
  have hread (r : Reading) :
      ‖O r x.o - r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p • x.o‖ < 3 * δ := by
    have hq := hL (P p r) (hPM p hp r) d hd hi p (hnode d hd p hp)
    obtain ⟨S, _, hS, _, _, hf⟩ := hinterp p hp r
    have hu : u ∈ S := interior_subset (hS d hd)
    let R := Canonical.finiteRead e b φ p a u r
    let E := r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p
    let A := (FourierRead (P p r) u).re
    have hF : |A - R| ≤ δ := by
      have h := Complex.abs_re_le_norm (FourierRead (P p r) u - R)
      rw [Complex.sub_re, Complex.ofReal_re] at h
      exact h.trans ((hf u hu).trans hn)
    have hbase : ‖(A - R) • x.o‖ ≤ δ := by
      simpa only [norm_smul, Real.norm_eq_abs, vacuum_norm, mul_one] using hF
    have hlast : ‖(R - E) • x.o‖ ≤ δ := by
      simpa only [norm_smul, Real.norm_eq_abs, vacuum_norm, mul_one] using hcl d hd p hp r
    have heq : O r x.o - E • x.o =
        (O r x.o - A • x.o) + (A - R) • x.o + (R - E) • x.o := by
      simp only [sub_smul]
      abel
    change ‖O r x.o - E • x.o‖ < 3 * δ
    rw [heq]
    have hstrict := (norm_add_le (O r x.o - A • x.o) ((A - R) • x.o)).trans_lt
      (add_lt_add_of_lt_of_le hq hbase)
    exact (norm_add_le _ _).trans_lt (by linarith only [hstrict,hlast])
  exact ⟨hread, reading_residual_bound e (goodFamily_regular e hD hd) hi
    ((hK.2 d hd).2 (Set.mem_image_of_mem Prod.fst hp)) O hread⟩

/-- At every interior date the stored scalar gradient is the canonical
sampled gradient, including the time component reconstructed from ADM data. -/
theorem wait_scalarGradient (e : Canonical.Background x) {d : History} (hd : Canonical.Regular e d)
    {i : ℕ} (hi : i < d.length) {p : Four} (hp : p.1 ∈ interior d i) :
    (fun a => d4 (Canonical.waitScalar e d i) a p) =
      Canonical.scalarGradient c (Canonical.segment e d i p.1) (e.lift (Canonical.segment e d i p.1)) p.2 := by
  obtain ⟨δ, _, _, _, ht, hr, _⟩ := e.regularOpening hd hi
  have htp := ht hp
  have htp' : p.1 ∈ Set.Icc (-(e.time / δ)) (e.time / δ) := ⟨htp.1.le, htp.2.le⟩
  obtain ⟨I, hI, hsub, hs⟩ := hr.smooth
  have hnh : I ×ˢ (Set.univ : Set Space3) ∈ 𝓝 p :=
    (hI.prod isOpen_univ).mem_nhds ⟨hsub htp', Set.mem_univ _⟩
  have hdiff := (hs.scalar.contDiffAt hnh).differentiableAt (by simp)
  let y := Canonical.segment e d i p.1
  let a := e.lift y
  have htime : HasDerivAt (fun s : ℝ => (s,p.2)) ((1,0) : Four) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have hspace : HasFDerivAt (fun r : Space3 => (p.1,r)) (ContinuousLinearMap.inr ℝ ℝ Space3) p.2 := by
    convert (ContinuousLinearMap.inr ℝ ℝ Space3).hasFDerivAt.const_add (p.1,0) using 1
    ext r <;> simp
  have h₀ := hdiff.hasFDerivAt.comp_hasDerivAt p.1 htime
  have h₁ := hdiff.hasFDerivAt.comp p.2 hspace
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have hADM := (hr.velocity _ htp' p.2).scalarADM
    change d4 (Canonical.waitScalar e d i) 0 p =
      (1 + a.2.1 p.2) * velocity y sc p.2 / Real.sqrt (spatialMetric c y a p.2).det +
        ∑ j, a.2.2 j p.2 * partialD (position y sc) j p.2
    have hh : d4 (Canonical.waitScalar e d i) 0 p =
        deriv (fun t => position (Canonical.segment e d i t) sc p.2) p.1 := h₀.deriv.symm
    rw [hh,hADM.deriv]
    dsimp only [Canonical.CommonDevelopment.cauchyData]
    rw [mul_div_assoc]
  · change d4 (Canonical.waitScalar e d i) j.succ p = partialD (position y sc) j p.2
    exact (congrArg (fun T : Space3 →L[ℝ] ℝ => T (axis j)) h₁.fderiv).symm

/-- Assembly for the certified reconstruction statement. A finite classical
menu supplies interpolation and convergence at the sampled slices. The
quantum premise is only the individual marked rms estimate. -/
theorem reconstruction_of_sampled (w : Field x) (e : Canonical.Background x) (b : ℕ → Amp)
    (hm : ∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f → ∀ δ > 0,
      ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    (hs : ∀ D, Canonical.GoodFamily e D → ∀ i K, Inside D i K → XBasis b →
      ∃ φ : ℝ → Function4, (∀ ρ > 0, Mollifier ρ (φ ρ)) ∧
      ∃ (A : ℝ → ∀ n, Sampling n)
        (P : ∀ ρ n, Four → Reading → PolynomialRead (A ρ n)),
        (∀ ρ > 0, Quadrature ρ (A ρ)) ∧
        ∀ η > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
          (∃ M : Set (PolynomialRead (A ρ n)), M.Finite ∧ ∀ p ∈ K, ∀ r, P ρ n p r ∈ M) ∧
          (∀ d ∈ D, ∀ p ∈ K, ∀ j, (p + (A ρ n).offset j).1 ∈ interior d i) ∧
          (∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p (φ ρ) r (P ρ n p r)) ∧
          ∀ d ∈ D, ∀ p ∈ K, ∀ r,
            |Canonical.finiteRead e b (φ ρ) p (A ρ n) (readingCoordinates e b d i p (A ρ n)) r -
              r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p| ≤ η) :
    Canonical.Reconstruction w e b := by
  intro D hD i K hK hb
  obtain ⟨φ,hφ,A,P,hA,hsam⟩ := hs D hD i K hK hb
  refine ⟨φ,hφ,A,P,hA,?_⟩
  intro ε hε
  let Z := 1 + |8 * Real.pi * c.G|
  have hZ : 1 ≤ Z := by dsimp only [Z]; linarith [abs_nonneg (8 * Real.pi * c.G)]
  let δ := ε / (3 * Z)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδZ : 3 * δ * Z = ε := by
    rw [mul_comm (3 : ℝ) δ, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  have hδε : 3 * δ ≤ ε := by
    calc
      _ = (3 * δ) * 1 := (mul_one _).symm
      _ ≤ (3 * δ) * Z := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = _ := hδZ
  have hn : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < δ := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ
  filter_upwards [hsam δ hδ] with ρ hρ
  filter_upwards [hρ,hn] with n hnρ hnn
  obtain ⟨⟨M,hM,hPM⟩,hnode,hinterp,happrox⟩ := hnρ
  refine ⟨hinterp,?_⟩
  filter_upwards [readingAt_of_classical w e hb hD (hm D hD) hK (φ ρ) (P ρ n)
      hM hPM hnode hδ hinterp hnn.le happrox] with L hL
  intro d hd p hp
  rcases hL d hd p hp with ⟨hr,he⟩
  exact ⟨fun r => (hr r).trans_le hδε, fun a j => (he a j).trans_le hδZ.le⟩

end QG.Scalar.Fields
