import QG.Scalar.BlackHoles.Evaporation.Observations.OldDensityStability
import QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph

/-! Exact old marginal of the ideal coherent terminal array. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.Recognition
open QG.Canonical.BH.IdleLaw
open QG.ScalarModel.BH.IdleLaw (Jp)

namespace QG.Scalar.Evaporation

private theorem degree_left_translate {n : ℕ} {f : Mat3 → ℂ}
    (hf : f ∈ Driven.degree n) (g : Mat3) : (fun h => f (g * h)) ∈ Driven.degree n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, a, b, rfl⟩ := hf
    have product_expansion (h : Mat3) :
        (∏ r, ((g * h) (a r) (b r) : ℂ)) =
          ∑ q : Fin k → Axis, (∏ r, (g (a r) (q r) : ℂ)) * ∏ r, (h (q r) (b r) : ℂ) := by
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.prod_mul_distrib]
    have hf : (fun h : Mat3 => ∏ r, ((g * h) (a r) (b r) : ℂ)) =
        ∑ q : Fin k → Axis, (∏ r, (g (a r) (q r) : ℂ)) •
          (fun h : Mat3 => ∏ r, (h (q r) (b r) : ℂ)) := by
      funext h
      rw [Finset.sum_apply]
      exact product_expansion h
    rw [hf]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, hk, q, b, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add f h _ _ hf hh => exact Submodule.add_mem _ hf hh
  | smul z f _ hf => exact Submodule.smul_mem _ z hf

private theorem spinFrame_transposed {g : Mat3} (hg : spinFrame g) : spinFrame g.transpose := by
  exact ⟨by simpa only [Matrix.transpose_transpose] using (mul_eq_one_comm.mp hg.1),
    by rw [Matrix.det_transpose, hg.2]⟩

open private rotor_degree_memLp rotor_inner_toLp from QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}

private def angularCoefficient (P : Opening B s) (g : Mat3) (j : Fin P.partnerFrame.n) : ℂ :=
  ∫ h, conj (P.partnerFrame.basis j h) * (P.frame.χ (g.transpose * h) : ℂ) ∂P.frame.μ

/-- The partner angular packet has squared mass one at each physical frame
and each sign. This uses the actual Haar frame law and degree basis. -/
theorem terminalPartnerAngular_norm (P : Opening B s) {g : Mat3} (hg : spinFrame g)
    (a : QG.Canonical.PartnerFrame.Signs) :
    ∑ j : P.partnerFrame.Index, ‖P.partnerFrame.partner P.frame.χ g a j‖ ^ 2 = 1 := by
  let u (h : Mat3) : ℂ := P.frame.χ (g.transpose * h)
  let μ := P.frame.μ
  let B₀ := P.partnerFrame
  let C₀ := angularCoefficient P g
  let := P.frame.uniform.1
  have hu : u ∈ Driven.degree (Jp s) := degree_left_translate P.frame.spectrum g.transpose
  have huLp := rotor_degree_memLp P.frame.uniform hu
  have hB (j : Fin B₀.n) := rotor_degree_memLp P.frame.uniform (B₀.angular j)
  let E (j : Fin B₀.n) : Lp ℂ 2 μ := (hB j).toLp (B₀.basis j)
  let v : Lp ℂ 2 μ := huLp.toLp u
  have hC (j : Fin B₀.n) : ⟪E j, v⟫_ℂ = C₀ j := rotor_inner_toLp (hB j) huLp
  have hv : v = ∑ j : Fin B₀.n, C₀ j • E j := by
    apply Lp.ext
    refine huLp.coeFn_toLp.trans ?_
    apply Filter.EventuallyEq.trans _ (Lp.coeFn_finsetSum Finset.univ _).symm
    have hPoint (j : Fin B₀.n) :
        (C₀ j • E j : Lp ℂ 2 μ) =ᵐ[μ] fun h => C₀ j * B₀.basis j h :=
      (Lp.coeFn_smul _ _).trans ((hB j).coeFn_toLp.fun_comp (fun z => C₀ j * z))
    filter_upwards [P.frame.uniform.2.1, ae_all_iff.mpr hPoint] with h hh hterms
    rw [Finset.sum_apply]
    simp_rw [hterms]
    exact B₀.complete u hu h hh
  have hinner : (⟪v,v⟫_ℂ).re = 1 := by
    have hIntegrable : Integrable (fun h => conj (u h) * u h) μ :=
      huLp.star.integrable_mul huLp
    rw [rotor_inner_toLp huLp huLp]
    change RCLike.re (∫ h, conj (u h) * u h ∂μ) = 1
    rw [← integral_re hIntegrable]
    let E : Mat3 ≃ᵐ Mat3 := {
      toFun h := g.transpose * h
      invFun h := g * h
      left_inv h := by
        change g * (g.transpose * h) = h
        rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hg.1, Matrix.one_mul]
      right_inv h := by
        change g.transpose * (g * h) = h
        rw [← Matrix.mul_assoc, hg.1, Matrix.one_mul]
      measurable_toFun := by
        change Measurable (fun h : Mat3 => g.transpose * h)
        fun_prop
      measurable_invFun := by
        change Measurable (fun h : Mat3 => g * h)
        fun_prop }
    have hL : MeasurePreserving E μ μ :=
      ⟨E.measurable, P.frame.uniform.2.2 _ (spinFrame_transposed hg)⟩
    change (∫ h, ((conj (u h) * u h).re) ∂μ) = 1
    have he (h : Mat3) : (conj (u h) * u h).re = (P.frame.χ (g.transpose * h)) ^ 2 := by
      simp [u, pow_two]
    simp_rw [he]
    exact (hL.integral_comp E.measurableEmbedding (fun h => P.frame.χ h ^ 2)).trans P.frame.norm
  have hparseval : ∑ j : Fin B₀.n, ‖C₀ j‖ ^ 2 = 1 := calc
    _ = (⟪v, ∑ j : Fin B₀.n, C₀ j • E j⟫_ℂ).re := by
      rw [inner_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_smul_right, ← inner_conj_symm v (E j), hC, Complex.mul_conj]
      simp [Complex.sq_norm]
    _ = (⟪v, v⟫_ℂ).re := congrArg (fun z => (⟪v,z⟫_ℂ).re) hv.symm
    _ = 1 := hinner
  have hterm (j : P.partnerFrame.Index) :
      ‖B₀.partner P.frame.χ g a j‖ ^ 2 = ‖C₀ j.1‖ ^ 2 / 4 := by
    have hsign : ‖QG.Canonical.PartnerFrame.character j.2 a‖ = 1 := by
      have hn (b : Bool) : ‖(if b then (-1 : ℂ) else 1)‖ = 1 := by
        cases b <;> norm_num
      simp only [QG.Canonical.PartnerFrame.character, norm_mul, hn, mul_one]
    simp only [QG.Canonical.PartnerFrame.Data.partner, C₀, angularCoefficient, norm_mul, norm_div,
      hsign, Complex.norm_ofNat]
    ring
  calc
    _ = ∑ j : B₀.Index, ‖C₀ j.1‖ ^ 2 / 4 :=
      Finset.sum_congr rfl fun j _ => hterm j
    _ = 1 := ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  calc
    (∑ j : Fin B₀.n, (↑(2 * 2 : ℕ) : ℝ) * (‖C₀ j‖ ^ 2 / 4)) = ∑ j, ‖C₀ j‖ ^ 2 := by
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    _ = 1 := hparseval

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}

/-- The outgoing seed retains the input Gram with exactly the factor for
one of the four counting signs. -/
theorem terminalSeed_inner (P : Opening B s) (G : Feed p P)
    {g : Mat3} (hg : spinFrame g) (a : QG.Canonical.PartnerFrame.Signs)
    (v w : (Dits P.orient).E) :
    ⟪P.transport.out (QG.Canonical.PartnerEntry.seed G.admission P.transport g a v),
      P.transport.out (QG.Canonical.PartnerEntry.seed G.admission P.transport g a w)⟫_ℂ =
      ⟪v, w⟫_ℂ / 4 := by
  let U := G.admission.rotate g a
  let C (j : P.partnerFrame.Index) := P.partnerFrame.partner P.frame.χ g a j
  let u := P.frame.enter (U.symm v)
  let z := P.frame.enter (U.symm w)
  let body (k : Fin (QG.ScalarModel.BH.IdleLaw.dimension P.d P.initial) × P.partnerFrame.Index) :=
    P.transport.body P.initial k.1 (some k.2) x.o
  have hBody : Orthonormal ℂ body := by
    rw [orthonormal_iff_ite]
    intro k l
    by_cases h : k = l
    · subst l
      have hNorm : ‖body k‖ = 1 :=
        (P.transport.isometry P.initial k.1 (some k.2) P.crossing.initialHigh x.o).trans
          (QG.Cutoffs.vacuumNorm x.D)
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hNorm]
      norm_num
    · rw [ite_eq_right h]
      apply P.transport.separate
      intro he
      apply h
      exact Prod.ext (Fin.ext (congrArg (fun a => a.2.1) he))
        (Option.some.inj (congrArg (fun a => a.2.2) he))
  have hC : (∑ j, (‖C j‖ ^ 2 : ℝ)) = 1 :=
    terminalPartnerAngular_norm P hg a
  have hC' : (∑ j, (↑(‖C j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hC, Complex.ofReal_one]
  have hU : ⟪u, z⟫_ℂ = ⟪v, w⟫_ℂ := by
    exact (P.frame.enter.inner_map_map _ _).trans (U.symm.inner_map_map _ _)
  have hSeed (v : (Dits P.orient).E) :
      (∑ k, (P.frame.enter (U.symm v) k.1 * C k.2 / 2) • body k) =
        QG.Canonical.PartnerEntry.seed G.admission P.transport g a v :=
    Fintype.sum_prod_type _
  rw [P.transport.out.inner_map_map, ← hSeed v, ← hSeed w, hBody.inner_sum,
    Fintype.sum_prod_type, ← hU]
  change (∑ i, ∑ j, conj (u i * C j / 2) * (z i * C j / 2)) = ⟪u, z⟫_ℂ / 4
  have he (i : Fin (QG.ScalarModel.BH.IdleLaw.dimension P.d P.initial)) (j : P.partnerFrame.Index) :
      conj (u i * C j / 2) * (z i * C j / 2) =
        (conj (u i) * z i / 4) * (↑(‖C j‖ ^ 2 : ℝ) : ℂ) := by
    have hn : conj (C j) * C j = (↑(‖C j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
    rw [← hn, map_div₀, map_mul, map_ofNat]
    ring
  simp_rw [he, ← Finset.mul_sum, hC', mul_one]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℂ => a / 4) (mul_comm _ _)

variable {T : Table B} {D : Placement Y T} {L : Chart D}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ}

/-- At each physical frame and sign, the old observable sees the original
finite family of old rows with the counting-sign weight. -/
theorem terminalIdeal_old_entry (N : Link D L) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) (q : Four) {g : Mat3} (hg : spinFrame g)
    (a : QG.Canonical.PartnerFrame.Signs) (U : Op x.H) :
    (ev (idealExit N A i h s t v q g a) ((T.atKey s).join.joint.left.pull U)).re =
      (∑ j, (ev (exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q)) U).re) / 4 := by
  let P := T.atKey s
  let S := P.join.joint
  let e (j : Fin P.orient) := exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q)
  let z (j : Fin P.orient) := P.transport.out (seed (N.source s) g a j)
  have hz (j k : Fin P.orient) :
      ⟪z j, z k⟫_ℂ = if j = k then 1 / 4 else 0 := by
    change ⟪P.transport.out (QG.Canonical.PartnerEntry.seed (N.source s).admission
      P.transport g a (ket j)), P.transport.out (QG.Canonical.PartnerEntry.seed
      (N.source s).admission P.transport g a (ket k))⟫_ℂ = _
    rw [terminalSeed_inner P (N.source s) hg a, QG.Scalar.Records.ket_inner]
    split <;> simp
  change (⟪∑ j, S.pair (e j) (z j), S.left.pull U (∑ j, S.pair (e j) (z j))⟫_ℂ).re = _
  simp only [map_sum, S.first, sum_inner, inner_sum, S.inner, hz, mul_ite, mul_zero]
  dsimp only [ev]
  rw [Complex.re_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  simp [div_eq_mul_inv, e]

/-- Integrating over the complete frame and sign variables removes the new
seed and retains every original old row. -/
theorem terminalIdeal_old_marginal (N : Link D L) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) (q : Four) (U : Op x.H) :
    (∫ g, ∫ a : QG.Canonical.PartnerFrame.Signs,
      (ev (idealExit N A i h s t v q g a) ((T.atKey s).join.joint.left.pull U)).re
      ∂Measure.count ∂(T.atKey s).frame.μ) =
      ∑ j, (ev (exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q)) U).re := by
  let P := T.atKey s
  let e (j : Fin P.orient) := exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q)
  let value := ∑ j, (ev (e j) U).re
  let := P.frame.uniform.1
  trans (∫ _ : Mat3, value ∂P.frame.μ)
  · apply integral_congr_ae
    filter_upwards [P.frame.uniform.2.1] with g hg
    have hLocal (a : QG.Canonical.PartnerFrame.Signs) :=
      terminalIdeal_old_entry (i := i) N h s t v q hg a U
    simp_rw [hLocal]
    rw [integral_count]
    norm_num [Finset.sum_const, Fintype.card_prod, Fintype.card_bool]
    change 4 * (value / 4) = value
    ring
  · simp
    rfl

open private HistoryFibre historyFibreMeasure historyAgeAssoc historyKernel
  history_ev_continuous history_ev_bound from QG.Scalar.BlackHoles.Evaporation.Observations.HistoryDensity
open private oldDensity_terminalRep oldDensity_terminalRep_ae oldDensity_terminalRep_measurable
  oldDensity_terminalRep_memLp from QG.Scalar.BlackHoles.Evaporation.Observations.OldDensityStability

/-- The ideal old density is evaluated on the original cosmic offset and on
the same old-side optical operator as the measured history. -/
def terminalIdeal_old_density (N : Link D L) (h : R ≥ A.first) (s : Live B)
    (t : ℝ) (v : Letters.E) (Q : ℝ → Op x.H) (a d : ℝ) : ℝ :=
  ∫ X : Space3, ∑ j,
    (ev (exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t (a, X))) (Q d)).re

/-- A representative of the coherent ideal exit yields the same old density
for almost every age, simultaneously for every distance test operator. -/
theorem terminalIdeal_old_density_eq (N : Link D L) (h : R ≥ A.first) (s : Live B)
    (t : ℝ) (v : Letters.E)
    (u : Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ))
    (hu : ∀ᵐ q ∂terminalMeasure (T.atKey s).frame.μ,
      u q = idealExit N A i h s t v q.1 q.2.1 q.2.2) :
    ∀ᵐ a ∂volume, ∀ (Q : ℝ → Op x.H) (d : ℝ),
      historyRawDensityForView s Q u a d = terminalIdeal_old_density (i := i) N h s t v Q a d := by
  let P := T.atKey s
  let := P.frame.uniform.1
  let μ := historyFibreMeasure P.frame.μ
  let L₀ := P.join.joint.left
  let ψ := oldDensity_terminalRep u
  let Φ (q : ℝ × HistoryFibre) := idealExit N A i h s t v (q.1, q.2.1) q.2.2.1 q.2.2.2
  have : SFinite μ := by unfold μ historyFibreMeasure; infer_instance
  have hψ := oldDensity_terminalRep_measurable u
  have hsq := (oldDensity_terminalRep_memLp u).integrable_norm_pow (p := 2) (by decide)
  have hrepr : ψ =ᵐ[(volume : Measure ℝ).prod μ] Φ :=
    (oldDensity_terminalRep_ae u).trans
      (((historyAgeAssoc P.frame.μ).symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae hu)
  filter_upwards [hsq.prod_right_ae, Measure.ae_ae_of_ae_prod hrepr] with a hsqₐ ha
  intro Q d
  let G (y : HistoryFibre) := (ev (Φ (a, y)) (L₀.pull (Q d))).re
  have hm : AEStronglyMeasurable (fun y => (ev (ψ (a, y)) (L₀.pull (Q d))).re) μ :=
    ((history_ev_continuous L₀ (continuous_const (y := Q d))).comp_stronglyMeasurable
      ((hψ.comp_measurable measurable_prodMk_left).prodMk
        (stronglyMeasurable_const (b := (0 : ℝ))))).aestronglyMeasurable
  have hE : (fun y => (ev (ψ (a, y)) (L₀.pull (Q d))).re) =ᵐ[μ] G :=
    ha.mono fun _ hy => congrArg (fun z => (ev z (L₀.pull (Q d))).re) hy
  have hG : Integrable G μ :=
    ((hsqₐ.const_mul ‖Q d‖).mono' hm (.of_forall fun y =>
      history_ev_bound (QG.Witness.pullNorm L₀.toOperation (Q d)) (ψ (a, y)))).congr hE
  change (∫ y, (ev (ψ (a, y)) (L₀.pull (Q d))).re ∂μ) = _
  rw [integral_congr_ae hE, show μ = (volume : Measure Space3).prod (P.frame.μ.prod Measure.count)
    from rfl, integral_prod _ hG]
  apply integral_congr_ae
  filter_upwards [hG.prod_right_ae] with X hX
  rw [integral_prod _ hX]
  exact terminalIdeal_old_marginal (i := i) N h s t v (a, X) (Q d)

/-- Compare the actual measured joint age and distance law directly with
the ideal optical law on the original old columns. -/
theorem terminalIdeal_old_density_stability (Z : Sorted N A i h) (s : Live B) (v : Letters.E)
    (Q : ℝ → Op x.H) (u : Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ))
    (hu : ∀ᵐ q ∂terminalMeasure (T.atKey s).frame.μ,
      u q = idealExit N A i h s Z.col v q.1 q.2.1 q.2.2)
    (hQcont : Continuous Q) (hQ : ∀ d, 0 ≤ Q d) {C : ℝ} (hC : 0 ≤ C)
    (hwhole : ∀ w, Integrable (fun d => (ev w (Q d)).re) ∧
      (∫ d, (ev w (Q d)).re) ≤ C * ‖w‖ ^ 2) :
    Integrable (fun z : ℝ × ℝ => historyRawDensity Z s v Q z.1 z.2 -
      terminalIdeal_old_density (i := i) N h s Z.col v Q z.1 z.2) ∧
    (∫ z : ℝ × ℝ, ‖historyRawDensity Z s v Q z.1 z.2 -
      terminalIdeal_old_density (i := i) N h s Z.col v Q z.1 z.2‖) ≤
      C * ((‖Z.view s (Z.state v)‖ + ‖u‖) * ‖Z.view s (Z.state v) - u‖) := by
  obtain ⟨hI, hbound⟩ := historyRawDensity_stability Z s v Q u hQcont hQ hC hwhole
  have hAE : ∀ᵐ z : ℝ × ℝ ∂volume,
      (historyRawDensity Z s v Q z.1 z.2 - historyRawDensityForView s Q u z.1 z.2) =
        (historyRawDensity Z s v Q z.1 z.2 -
          terminalIdeal_old_density (i := i) N h s Z.col v Q z.1 z.2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae
      (terminalIdeal_old_density_eq (i := i) N h s Z.col v u hu)] with z hz
    rw [hz Q z.2]
  refine ⟨hI.congr hAE, ?_⟩
  rw [integral_congr_ae (hAE.mono fun _ hz => congrArg norm hz.symm)]
  exact hbound

end QG.Scalar.Evaporation
