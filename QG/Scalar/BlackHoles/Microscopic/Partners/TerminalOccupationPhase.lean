import QG.Scalar.BlackHoles.Evaporation.Observations.PartnerCountRead

/-! A coherent phase test for the sum of the occupations of a family
of modes, with the whole Fock remainder retained. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson QG.Canonical QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.TerminalOccupation

open private visitCoordinates visitRemainder remainderCoherent_total remainderCoherent
  coordinate_column_inner occupationProduct occupationCoefficient
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private zero_modeInclusion cis_nat_pow coordinateProjection coordinateProjection_apply
  coordinateProjection_project coordinateProjection_disjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead
open private cis_separates_counts from QG.Scalar.BlackHoles.Evaporation.Observations.PartnerCountRead

variable {ι : Type} {K : Hilbert} (S : Sectors K) (e : ι → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- Count the particles in the indicated set of modes. -/
def count (p : ι → Prop) (n : ι →₀ ℕ) :=
  n.sum fun i m => if p i then m else 0

private theorem coefficient_phase (p : ι → Prop) (t : ℝ) (z : ι → ℂ) (n : ι →₀ ℕ) :
    visitOccupationCoefficient (fun i => (if p i then cis t else 1) * z i) n =
      cis (t * (count p n : ℝ)) * visitOccupationCoefficient z n := by
  have h (i : ι) :
      occupationCoefficient ((if p i then cis t else 1) * z i) (n i) =
        cis t ^ (if p i then n i else 0) * occupationCoefficient (z i) (n i) := by
    by_cases hi : p i <;> simp [occupationCoefficient, hi, mul_pow, mul_div_assoc]
  simp only [visitOccupationCoefficient, occupationProduct, Finsupp.prod, h,
    Finset.prod_mul_distrib, count, Finsupp.sum]
  rw [Finset.prod_pow_eq_pow_sum, cis_nat_pow]

abbrev coordinates := visitCoordinates e he ho S

/-- A phase that rescales the tested mode coefficients and preserves
all pairings with the transverse Fock remainder acts by the count
character on each full occupation coordinate. -/
theorem phase_coordinates (p : ι → Prop) (t : ℝ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (hp : ∀ i, pairAmp (e i) g = (if p i then cis t else 1) * pairAmp (e i) f)
    (hr : ∀ r : RemainderAmplitude e, pairAmp g r.val.val = pairAmp f r.val.val)
    (n : ι →₀ ℕ) :
    coordinates S e he ho (S.expVec g) n =
      cis (t * (count p n : ℝ)) • coordinates S e he ho (S.expVec f) n := by
  let A := ((visitOccupationColumns S e he ho).V 0).toContinuousLinearMap
  have hA : (innerSL ℂ (S.expVec g)).comp A = (innerSL ℂ (S.expVec f)).comp A := by
    apply onTotal (remainderCoherent_total e S)
    intro r
    change ⟪S.expVec g, (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S r)⟫_ℂ =
      ⟪S.expVec f, (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S r)⟫_ℂ
    rw [zero_modeInclusion, S.coherent_pair hg r.val.property,
      S.coherent_pair hf r.val.property, hr r]
  have hzero (u : (visitOccupationColumns S e he ho).rem.E) :
      ⟪(visitOccupationColumns S e he ho).V 0 u, S.expVec g⟫_ℂ =
      ⟪(visitOccupationColumns S e he ho).V 0 u, S.expVec f⟫_ℂ := by
    change ⟪A u, S.expVec g⟫_ℂ = ⟪A u, S.expVec f⟫_ℂ
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm] using
      congrArg conj (DFunLike.congr_fun hA u)
  have hc (h : Amp) (u : (visitOccupationColumns S e he ho).rem.E) :
      ⟪u, coordinates S e he ho (S.expVec h) n⟫_ℂ =
        ⟪(visitOccupationColumns S e he ho).V n u,S.expVec h⟫_ℂ :=
    (coordinate_column_inner S e he ho n (S.expVec h) u).symm
  have hphase (u : (visitOccupationColumns S e he ho).rem.E) :
      ⟪(visitOccupationColumns S e he ho).V n u, S.expVec g⟫_ℂ =
        cis (t * (count p n : ℝ)) * ⟪(visitOccupationColumns S e he ho).V n u, S.expVec f⟫_ℂ := by
    rw [visitOccupation_allocation S e he ho _ hg, visitOccupation_allocation S e he ho _ hf, hzero]
    simp_rw [hp]
    rw [coefficient_phase, mul_assoc]
  apply ext_inner_left ℂ
  intro u
  exact (hc g u).trans ((hphase u).trans ((congrArg (cis (t * (count p n : ℝ)) * ·)
    (hc f u).symm).trans (inner_smul_right _ _ _).symm))

variable {L : Hilbert} (U : K.E ≃ₗᵢ[ℂ] lp (fun _ : ι →₀ ℕ => L.E) 2)

/-- Project onto an event of the entire occupation coordinate. -/
abbrev project (keep : (ι →₀ ℕ) → Prop) : Op K := coordinateProjection U keep

theorem project_apply (keep : (ι →₀ ℕ) → Prop) (v : K.E) (n : ι →₀ ℕ) :
    U (project U keep v) n = if keep n then U v n else 0 :=
  coordinateProjection_apply U keep v n

theorem project_isProjection (keep : (ι →₀ ℕ) → Prop) : Body.project (project U keep) :=
  coordinateProjection_project U keep

theorem project_disjoint (p q : (ι →₀ ℕ) → Prop) (h : ∀ n, p n → ¬q n) :
    project U p * project U q = 0 :=
  coordinateProjection_disjoint U p q h

theorem project_eq_zero (keep : (ι →₀ ℕ) → Prop) (hempty : ∀ n, ¬ keep n) :
    project U keep = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply U.injective
  apply lp.ext
  funext n
  change U (project U keep v) n = U (0 : K.E) n
  rw [project_apply, ite_eq_right (hempty n), map_zero, lp.coeFn_zero]
  rfl

/-- An event projection fixes a vector exactly when its other
occupation coordinates vanish. -/
theorem project_fix_iff (keep : (ι →₀ ℕ) → Prop) (v : K.E) :
    project U keep v = v ↔ ∀ n, ¬ keep n → U v n = 0 := by
  constructor
  · intro h n hn
    have he := congrArg (fun z : K.E => U z n) h
    rw [project_apply, ite_eq_right hn] at he
    exact he.symm
  · intro h
    apply U.injective
    apply lp.ext
    funext n
    rw [project_apply]
    by_cases hn : keep n
    · exact ite_eq_left hn
    · rw [ite_eq_right hn, h n hn]

/-- Finite readouts of the full occupation chart resolve the identity. -/
theorem project_partition {α : Type} [Fintype α] (tag : (ι →₀ ℕ) → α) (v : K.E) :
    HasSum (fun a => project U (fun n => tag n = a) v) v := by
  convert hasSum_fintype (fun a => project U (fun n => tag n = a) v) using 1
  apply U.injective
  apply lp.ext
  funext n
  simp only [map_sum, lp.coeFn_sum, Finset.sum_apply, project_apply]
  simp

/-- The same partition in a larger set of readings, with zero outside
the finite set of attainable labels. -/
theorem project_partition_injective {α β : Type} [Fintype α] (tag : (ι →₀ ℕ) → α)
    {f : α → β} (hf : Function.Injective f) (v : K.E) :
    HasSum (fun b => project U (fun n => f (tag n) = b) v) v := by
  apply ((hasSum_extend_zero hf).mpr (project_partition U tag v)).congr_fun
  intro b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [hf.extend_apply]
    have he : (fun n => f (tag n) = f a) = fun n => tag n = a :=
      funext fun n => propext hf.eq_iff
    rw [he]
  · rw [Function.extend_apply' _ _ _ hb]
    change project U (fun n => f (tag n) = b) v = 0
    rw [project_eq_zero U _ (fun n h => hb ⟨tag n, h⟩), zero_apply]

/-- The coherent character identities are equivalent to a pure count
on all full occupation coordinates, including their spectators. -/
theorem phase_iff {p : ι → Prop} {g : ℝ → Amp → Amp} (m : ℕ) (v : K.E)
    (hphase : ∀ t f, Amplitude f → ∀ n,
      U (S.expVec (g t f)) n = cis (t * (count p n : ℝ)) • U (S.expVec f) n) :
    (∀ t f, Amplitude f → ⟪v, S.expVec (g t f)⟫_ℂ =
      cis (t * (m : ℝ)) * ⟪v,S.expVec f⟫_ℂ) ↔
    ∀ n, count p n ≠ m → U v n = 0 := by
  constructor
  · intro h n hn
    obtain ⟨t, ht⟩ := cis_separates_counts hn
    let a (k : ι →₀ ℕ) := conj (cis (t * (count p k : ℝ)))
    let W : lp (fun _ : ι →₀ ℕ => L.E) 2 :=
      ⟨fun k => a k • U v k, (lp.memℓp (U v)).mono' fun k => by
        change ‖conj (cis (t * (count p k : ℝ))) • U v k‖ ≤ ‖U v k‖
        rw [norm_smul, Complex.norm_conj, show ‖cis (t * (count p k : ℝ))‖ = 1 from
          Complex.norm_exp_I_mul_ofReal _, one_mul]⟩
    let w := U.symm W
    have hw : w = conj (cis (t * (m : ℝ))) • v := by
      apply ext_inner_right ℂ
      have heq : innerSL ℂ w = innerSL ℂ (conj (cis (t * (m : ℝ))) • v) := by
        apply onTotal S.total
        rintro ⟨f,hf⟩
        change ⟪w,S.expVec f⟫_ℂ = ⟪conj (cis (t * (m : ℝ))) • v,S.expVec f⟫_ℂ
        rw [inner_smul_left, starRingEnd_self_apply, ← h t f hf,
          ← U.inner_map_map w, ← U.inner_map_map v, lp.inner_eq_tsum, lp.inner_eq_tsum]
        apply tsum_congr
        intro k
        rw [show U w = W from U.apply_symm_apply W, hphase t f hf]
        change ⟪a k • U v k, U (S.expVec f) k⟫_ℂ = _
        rw [inner_smul_left, inner_smul_right]
        simp only [a, starRingEnd_self_apply]
      exact DFunLike.congr_fun heq
    have heq := congrArg (fun u => U u n) hw
    rw [show U w = W from U.apply_symm_apply W, map_smul, lp.coeFn_smul, Pi.smul_apply] at heq
    change a n • U v n = _ at heq
    have hz : (a n - conj (cis (t * (m : ℝ)))) • U v n = 0 := by
      rw [sub_smul, heq, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)
  · intro h t f hf
    rw [← U.inner_map_map v, ← U.inner_map_map v, lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [hphase t f hf, inner_smul_right]
    by_cases hk : count p k = m
    · rw [hk]
    · rw [h k hk, inner_zero_left, mul_zero, mul_zero]

end QG.Scalar.Microscopic.TerminalOccupation
