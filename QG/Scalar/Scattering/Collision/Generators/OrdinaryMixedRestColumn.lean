import QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTreeBound
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBandSum
import QG.Scalar.Scattering.Collision.Generators.Trials

/-! The ordinary zero-spectator column from the ordered mixed pair. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The exact unit-rest occupation shape and all outgoing spin coordinates. -/
abbrev OrdinaryRestIndex (n : ℕ) := RestShapes n × Spins (2+n)

def ordinaryRestPhase (n : ℕ) : Measure (OrdinaryRestIndex n) :=
  (restShapeVolume n).prod Measure.count

instance (n : ℕ) : IsFiniteMeasure (ordinaryRestPhase n) := by
  unfold ordinaryRestPhase
  infer_instance

/-- The ordinary part of the outgoing column. The factor m^n is the
square root of the coarea weight of occupation 2+n. -/
def ordinaryMixedRestEntry (A : CollisionData) (c : Constants) (n : ℕ)
    (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex n) : ℂ :=
  invariantMass P ^ n •
    higherOrdinaryBlock A c univ 2 (2+n) (boostedRestPair P u.1) (restShellAt (P, v.1))
      ![sc, Sum.inl u.2] v.2

theorem measurable_ordinaryMixedRestEntry (A : CollisionData) (c : Constants) (n : ℕ) :
    Measurable (fun z : Four × (AngularIndex × OrdinaryRestIndex n) =>
      ordinaryMixedRestEntry A c n z.1 z.2.1 z.2.2) := by
  by_cases hn : 5 ≤ 2+(2+n)
  · let e (z : Four × (AngularIndex × OrdinaryRestIndex n)) :
        (Shell 2 × Shell (2+n)) × (Hel × Spins (2+n)) :=
      ((boostedRestPair z.1 z.2.1.1, restShellAt (z.1, z.2.2.1)), (z.2.1.2, z.2.2.2))
    have he : Measurable e :=
      ((measurable_boostedRestPair.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
        ((measurable_restShellAt n).comp (measurable_fst.prodMk measurable_snd.snd.fst))).prodMk
        (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
    let f (z : (Shell 2 × Shell (2+n)) × (Hel × Spins (2+n))) :=
      ordinaryBlock A c z.1.1 z.1.2 ![sc, Sum.inl z.2.1] z.2.2
    have hf : Measurable f :=
      measurable_from_prod_countable_left fun k => measurable_ordinaryBlock A c ![sc, Sum.inl k.1] k.2
    have hm : Measurable (fun z : Four × (AngularIndex × OrdinaryRestIndex n) => invariantMass z.1) := by
      unfold invariantMass minkowski
      fun_prop
    have hsmul : Measurable (fun z : ℝ × ℂ => z.1 • z.2) := measurable_smul
    simpa only [ordinaryMixedRestEntry, higherOrdinaryBlock, hn, mem_univ, and_self, ite_true,
      f, e, Function.comp_def] using hsmul.comp ((hm.pow_const n).prodMk (hf.comp he))
  · simpa only [ordinaryMixedRestEntry, higherOrdinaryBlock, hn, false_and, ite_false,
      Pi.zero_apply, smul_zero] using
      (measurable_const : Measurable (fun _ : Four × (AngularIndex × OrdinaryRestIndex n) => (0 : ℂ)))

/-- The ordinary physical coefficient has degree n+2 in the dimensionless
total mass, up to the ordinary transfer logarithms, uniformly in the boost. -/
theorem exists_norm_ordinaryMixedRestEntry_bound (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (A : CollisionData) (c : Constants) (P : Four),
      P ∈ futureCone → ∀ u v,
      let z := c.vertex * invariantMass P
      ‖ordinaryMixedRestEntry A c n P u v‖ ≤
        K * z^(n+2) * (max 1 (1 + Real.log (1/z)))^((n+2)*(n+4)) := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_ordinaryBlock_bound 2 (2+n) (by decide) (by omega)
  refine ⟨K, hK, ?_⟩
  intro A c P hP u v z
  have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
  by_cases hn : 5 ≤ 2+(2+n)
  · have hu : total (boostedRestPair P u.1) = P := total_boostedRestPair _ hP _
    have hv : total (restShellAt (P, v.1)) = P := total_restShellAt hP
    have hh := hbound A c (boostedRestPair P u.1) (restShellAt (P, v.1))
      ![sc, Sum.inl u.2] v.2 (hu.trans hv.symm)
    dsimp only at hh
    rw [hu, show 2+(2+n)-2 = n+2 by omega, show 2+(2+n) = n+4 by omega] at hh
    rw [ordinaryMixedRestEntry, higherOrdinaryBlock, ite_eq_left ⟨hn, mem_univ _⟩, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hm.le _)]
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hm.le _)).trans_eq ?_
    dsimp only [z]
    rw [mul_pow, pow_add (invariantMass P)]
    ring
  · simp only [ordinaryMixedRestEntry, higherOrdinaryBlock, hn, false_and, ite_false,
      Pi.zero_apply, smul_zero, norm_zero]
    have hz : 0 ≤ z := mul_nonneg (vertex_pos c).le hm.le
    positivity

/-- An ordinary crossing from the mixed pair vanishes once its total mass
reaches the ordinary ceiling for its degree. -/
theorem ordinaryMixedRestEntry_eq_zero_above (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) (hz : A.R (2+(2+n)) ≤ c.vertex * invariantMass P)
    (u : AngularIndex) (v : OrdinaryRestIndex n) : ordinaryMixedRestEntry A c n P u v = 0 := by
  by_cases hn : 5 ≤ 2+(2+n)
  · have hp := total_boostedRestPair P hP u.1
    have hW : ordinaryWindow A c (boostedRestPair P u.1) (restShellAt (P, v.1)) = 0 := by
      by_contra hw
      have hl := ordinaryWindow_mass_scale_lt A c _ _ hw
      rw [hp] at hl
      exact hz.not_gt hl
    simp only [ordinaryMixedRestEntry, higherOrdinaryBlock, hn, mem_univ, and_self, ite_true,
      ordinaryBlock, hW, Complex.ofReal_zero, zero_mul, zero_div, smul_zero]
  · simp [ordinaryMixedRestEntry, higherOrdinaryBlock, hn]

private theorem measurable_ordinaryMixedRestEntry_fixed (A : CollisionData) (c : Constants)
    (n : ℕ) (P : Four) : Measurable (Function.uncurry (ordinaryMixedRestEntry A c n P)) := by
  have h : Measurable (Function.uncurry (fun Q : Four =>
      Function.uncurry (ordinaryMixedRestEntry A c n Q))) :=
    measurable_ordinaryMixedRestEntry A c n
  exact h.of_uncurry_left

private theorem ordinaryMixedRestEntry_bdd (A : CollisionData) (c : Constants)
    (n : ℕ) {P : Four} (hP : P ∈ futureCone) :
    ∃ B : ℝ, ∀ uv : AngularIndex × OrdinaryRestIndex n,
      ‖ordinaryMixedRestEntry A c n P uv.1 uv.2‖ ≤ B := by
  obtain ⟨K, _, hK⟩ := exists_norm_ordinaryMixedRestEntry_bound n
  exact ⟨_, fun uv => hK A c P hP uv.1 uv.2⟩

/-- The ordinary column in the same unit-rest normalization as the mark. -/
def ordinaryMixedRestColumn (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) (u : AngularIndex) : Lp ℂ 2 (ordinaryRestPhase n) :=
  boundedKernelColumn (measurable_ordinaryMixedRestEntry_fixed A c n P)
    (ordinaryMixedRestEntry_bdd A c n hP).choose_spec u

theorem ordinaryMixedRestColumn_ae_eq (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) (u : AngularIndex) :
    ⇑(ordinaryMixedRestColumn A c n hP u) =ᵐ[ordinaryRestPhase n]
      ordinaryMixedRestEntry A c n P u :=
  boundedKernelColumn_ae_eq _ _ _

theorem memLp_ordinaryMixedRestColumn (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) :
    MemLp (ordinaryMixedRestColumn A c n hP) 2 angularPhase :=
  memLp_boundedKernelColumn (measurable_ordinaryMixedRestEntry_fixed A c n P)
    (ordinaryMixedRestEntry_bdd A c n hP).choose_spec

/-- Pairing the ordinary physical column keeps all spin slots and the exact
outgoing unit-rest shape measure. -/
theorem ordinaryMixedRestColumn_inner (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) (u : Lp ℂ 2 angularPhase)
    (v : Lp ℂ 2 (ordinaryRestPhase n)) :
    ⟪v, ∫ a, u a • ordinaryMixedRestColumn A c n hP a ∂angularPhase⟫_ℂ =
      ∫ a, ∫ b, star (v b) * ordinaryMixedRestEntry A c n P a b * u a
        ∂ordinaryRestPhase n ∂angularPhase :=
  boundedKernelColumn_inner _ _ _ _

theorem ordinaryMixedRestEntry_adjusted (A : CollisionData) (c : Constants)
    (δ : Adjustment) (n : ℕ) (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex n) :
    ordinaryMixedRestEntry (adjusted A δ) c n P u v = ordinaryMixedRestEntry A c n P u v := by
  unfold ordinaryMixedRestEntry higherOrdinaryBlock
  split <;> rfl

private theorem ordinary_unit_future : ((1 : ℝ), (0 : Space3)) ∈ futureCone := by
  change ‖(0 : Space3)‖ < 1
  simp

private def ordinaryUnitPair (u : Angle) : RestShapes 0 :=
  ⟨boostedRestPair (1, 0) u, total_boostedRestPair _ ordinary_unit_future u⟩

private theorem ordinaryUnitPair_preserving :
    MeasurePreserving ordinaryUnitPair phaseTwo (restShapeVolume 0) := by
  have h : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
  have hb : Measurable (boostedRestPair (1, 0)) := h.of_uncurry_left
  have hm : Measurable ordinaryUnitPair := hb.subtype_mk
  refine ⟨hm, ?_⟩
  have he : MeasurableEmbedding (Subtype.val : RestShapes 0 → Shell 2) := by
    apply MeasurableEmbedding.subtype_coe
    exact measurableSet_singleton (1, 0) |>.preimage (by unfold total nullVec; fun_prop)
  apply he.map_injective
  rw [map_restShapeVolume, Measure.map_map he.measurable hm]
  change Measure.map (boostedRestPair (1, 0)) phaseTwo = occupationRestMeasure 0
  simp only [occupationRestMeasure, occupationFibreMeasure, ordinary_unit_future, ite_true]

private theorem restShellAt_ordinaryUnitPair (P : Four) (u : Angle) :
    restShellAt (P, ordinaryUnitPair u) = boostedRestPair P u := by
  let m := invariantMass P
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  funext j
  change (boostTo P (m • nullVec (boostedRestPair (1, 0) u j))).2 =
    (boostTo P (nullVec (opposite m u.val j))).2
  rw [boostedRestPair_at_rest (by norm_num : (0 : ℝ) < 1)]
  have hscale : opposite m u.val j = m • opposite 1 u.val j := by
    fin_cases j <;> simp [opposite, smul_smul] <;> ring_nf
  rw [hscale, show nullVec (m • opposite 1 u.val j) = m • nullVec (opposite 1 u.val j) from
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm]) rfl]

/-- The mixed incoming angle and the arbitrary outgoing rest shape at the
same total. -/
def ordinaryMixedRestMap (n : ℕ) (z : Four × (Angle × RestShapes n)) : Shell 2 × Shell (2+n) :=
  (boostedRestPair z.1 z.2.1, restShellAt (z.1, z.2.2))

theorem measurable_ordinaryMixedRestMap (n : ℕ) : Measurable (ordinaryMixedRestMap n) :=
  (measurable_boostedRestPair.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_restShellAt n).comp (measurable_fst.prodMk measurable_snd.snd))

/-- Zero-spectator conserving coarea between the mixed chart and every
outgoing occupation. The four-total measure carries the outgoing m^(2n). -/
theorem packets_measure_eq_ordinaryMixedRestMap {c : Constants} {x : Realized c}
    (p : Packets x) (n : ℕ) :
    p.measure 2 (2+n) = conservingNormalization •
      Measure.map (ordinaryMixedRestMap n) ((restTotalMeasure n).prod (phaseTwo.prod (restShapeVolume n))) := by
  have hMap := (MeasurePreserving.id (restTotalMeasure n)).prod
    (ordinaryUnitPair_preserving.prod (MeasurePreserving.id (restShapeVolume n)))
  rw [show p.measure 2 (2+n) = ordinaryDiagonalMeasure 0 n from
    packets_measure_eq_ordinaryDiagonal p 0 n]
  change conservingNormalization • Measure.map (ordinaryDiagonalMap (a := 0) (b := n))
    (((volume.restrict futureCone).withDensity (fun P => restFibreWeight 0 P * restFibreWeight n P)).prod
      ((restShapeVolume 0).prod (restShapeVolume n))) = _
  have hw : (fun P => restFibreWeight 0 P * restFibreWeight n P) = restFibreWeight n := by
    funext P
    simp [restFibreWeight]
  rw [hw]
  change conservingNormalization • Measure.map (ordinaryDiagonalMap (a := 0) (b := n))
    ((restTotalMeasure n).prod ((restShapeVolume 0).prod (restShapeVolume n))) = _
  rw [← hMap.map_eq, Measure.map_map measurable_ordinaryDiagonalMap hMap.measurable]
  congr 2
  funext z
  change (restShellAt (z.1, ordinaryUnitPair z.2.1), restShellAt (z.1, z.2.2)) = _
  simp only [ordinaryMixedRestMap, restShellAt_ordinaryUnitPair]

end QG.Scalar.Scattering
