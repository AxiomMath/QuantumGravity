import QG.Scalar.Geometry.Dirichlet.FirstVariationParts
import QG.Canonical.LapseTest
import QG.Canonical.StrongFields

/-! Compact multiplier tests for the actual Dirichlet stationary action. -/

noncomputable section
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical.Energy MeasureTheory Filter
open QG.Geometry.SpatialSimilarity
open QG.Canonical
open scoped Topology ContDiff

private theorem shift_add_scaled (c : Constants) (z : Fields) (p : Potentials)
    (i : Axis) {f g : Function3} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) :
    Energy.shift c z p i (f + t • g) = fun x => Energy.shift c z p i f x + t * Energy.shift c z p i g x := by
  have hd (k : Axis) (x : Space3) :
      partialD (f + t • g) k x = partialD f k x + t * partialD g k x := by
    have ht : Differentiable ℝ (t • g) := hg.const_smul t
    change fderiv ℝ (f + t • g) x (axis k) = _
    rw [fderiv_add (hf x) (ht x), add_apply]
    exact congrArg (partialD f k x + ·) (congrFun (partialD_scale t g k) x)
  funext x
  simp only [Energy.shift, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable {c : Constants} {y : Amp} {a : Aux}

private theorem shift_mem_aux (a : Aux) (i : Axis) : a.2.2 i ∈ auxFields a := by
  simp only [auxFields, List.mem_append, List.mem_ofFn', Set.mem_range]
  exact Or.inr ⟨i, rfl⟩

private theorem zero_shift_source (b : Aux) : source c y 0 b = 0 :=
  funext fun x => source_off c y 0 b x rfl

private theorem shift_compact_of_critical (hf : Energy.finite c y 0 a)
    (hDiff : ∀ i, Differentiable ℝ (a.2.2 i))
    (hCritical : ∀ v : Aux, variation v →
      HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) 0 0) (i : Axis)
    {d : Function3} (hd : ∀ n : ℕ, ContDiff ℝ n d) (hs : HasCompactSupport d)
    (hi : Integrable (Energy.shift c (data y) (potentials a) i d)) :
    (∫ x, Energy.shift c (data y) (potentials a) i d x) = 0 := by
  classical
  let D : Vector3 := fun k => if k = i then d else 0
  let b : Aux := ((0, 0), 0, D)
  have hZero : HasCompactSupport (0 : Function3) ∧ ∀ n : ℕ, ContDiff ℝ n (0 : Function3) :=
    ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
  have hD (k : Axis) : HasCompactSupport (D k) ∧ ∀ n : ℕ, ContDiff ℝ n (D k) := by
    by_cases hk : k = i
    · simpa only [D, ite_eq_left hk] using And.intro hs hd
    · simpa only [D, ite_eq_right hk] using hZero
  have hb : variation b := by
    intro f hf
    simp only [auxFields, b, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn', Set.mem_range, Pi.zero_apply] at hf
    rcases hf with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨k, rfl⟩
    · exact hZero
    · exact hZero
    · exact hZero
    · exact hD k
  have hP (t : ℝ) : potentials (a + t • b) = potentials a := by
    simp [Energy.potentials, b]
  have hU (t : ℝ) : (Energy.multipliers (a + t • b)).u = (Energy.multipliers a).u := by
    simp [Energy.multipliers, b]
  have hY (t : ℝ) (k : Axis) : (Energy.multipliers (a + t • b)).Y k = a.2.2 k + t • D k := by
    simp [Energy.multipliers, b]
  have hTerm (t : ℝ) (k : Axis) :
      (∫ x, Energy.shift c (data y) (potentials a) k ((Energy.multipliers (a + t • b)).Y k) x) =
       (∫ x, Energy.shift c (data y) (potentials a) k ((Energy.multipliers a).Y k) x) +
       t * (if k = i then ∫ x, Energy.shift c (data y) (potentials a) i d x else 0) := by
    by_cases hk : k = i
    · subst k
      have hOld : Integrable (Energy.shift c (data y) (potentials a) i (a.2.2 i)) :=
        hf.2.2.1 i
      rw [hY, ite_eq_left rfl]
      simp only [D, ite_eq_left rfl]
      rw [shift_add_scaled c _ _ _ (hDiff i) ((hd 1).differentiable one_ne_zero),
        integral_add hOld (hi.const_mul t), integral_const_mul]
      rfl
    · rw [hY]
      simp only [D, ite_eq_right hk, smul_zero, add_zero, mul_zero, Energy.multipliers]
  have hAct (t : ℝ) :
      Energy.action c y 0 (a + t • b) =
        Energy.action c y 0 a + t * (∫ x, Energy.shift c (data y) (potentials a) i d x) := by
    simp only [Energy.action, functional, hP, hU, hTerm, zero_shift_source, Pi.zero_apply, integral_zero, add_zero,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hDeriv : HasDerivAt
      (fun t : ℝ => Energy.action c y 0 a + t * (∫ x, Energy.shift c (data y) (potentials a) i d x))
      (∫ x, Energy.shift c (data y) (potentials a) i d x) 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by simp)
  exact (hDeriv.congr_of_eventuallyEq (.of_forall fun t => hAct t)).unique (hCritical b hb)

theorem stationary_shift_compact (h : Energy.Stationary c y 0 a) (i : Axis)
    {d : Function3} (hd : ∀ n : ℕ, ContDiff ℝ n d) (hs : HasCompactSupport d)
    (hi : Integrable (Energy.shift c (data y) (potentials a) i d)) :
    (∫ x, Energy.shift c (data y) (potentials a) i d x) = 0 :=
  shift_compact_of_critical h.defined
    (fun k => ((h.regular (a.2.2 k) (shift_mem_aux a k)).1 1).differentiable one_ne_zero)
    h.critical i hd hs hi

private def lapseVariation (g : Function3) : Aux := ((0,0),g,0)

private theorem lapseVariation_valid {g : Function3} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) : QG.ScalarModel.variation (lapseVariation g) := by
  intro f hf
  have hfg : f = 0 ∨ f = g := by
    simp only [auxFields, lapseVariation, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_ofFn, Pi.zero_apply] at hf
    aesop
  rcases hfg with rfl | rfl
  · exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
  · exact ⟨hs, contDiff_infty.mp hg⟩

private theorem compact_mul_integrable {g B : Function3} (hB : Integrable B)
    (hg : Continuous g) (hs : HasCompactSupport g) : Integrable (fun x => g x * B x) := by
  simpa only [smul_eq_mul] using hB.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg hs

private theorem lapse_add_scaled (c : Constants) (z : Fields) (p : Potentials)
    {f g : Function3} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ) (x : Space3) :
    lapse c z p (fun s => f s + t * g s) x = lapse c z p f x + t * lapse c z p g x := by
  have hD (k : Axis) : partialD (fun s => f s + t * g s) k x =
      partialD f k x + t * partialD g k x := by
    unfold partialD
    rw [fderiv_fun_add (hf.differentiable one_ne_zero x) ((hg.differentiable one_ne_zero x).const_mul t),
      _root_.add_apply, fderiv_const_mul (hg.differentiable one_ne_zero x), smul_apply, smul_eq_mul]
  simp only [lapse, hD, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem lapse_compact_of_critical
    (hf : Energy.finite c y 0 a) (hn : ContDiff ℝ 1 a.2.1)
    (hCritical : ∀ v : Aux, variation v →
      HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) 0 0)
    (hc : Current (flux (spatialMetric c y a)))
    {g : Function3} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∫ x, lapse c (data y) (potentials a) g x) = 0 := by
  let z := data y
  let p := potentials a
  let n := a.2.1
  let v := lapseVariation g
  have hg₁ : ContDiff ℝ 1 g := contDiff_infty.mp hg 1
  have hc' : Current (flux (z.metric c p)) := hc
  have hgL : Integrable (lapse c z p g) :=
    (compact_mul_integrable hf.1 hg.continuous hs).add ((divergence_ibp hc' hg₁ hs).1.div_const _)
  have hbase : Integrable (lapse c z p n) := hf.2.1
  have hsource (b : Aux) : source c y 0 b = 0 :=
    funext fun x => source_off c y 0 b x rfl
  have haffine : (fun t : ℝ => Energy.action c y 0 (a + t • v)) =
      fun t : ℝ => Energy.action c y 0 a + t * (∫ x, lapse c z p g x) := by
    funext t
    have hfirst : (a + t • v).1 = a.1 := by
      change a.1 + t • (0 : Function3 × Vector3) = a.1
      simp
    have hp : potentials (a + t • v) = p := by simp only [Energy.potentials, p, hfirst]
    have hY : (multipliers (a + t • v)).Y = (multipliers a).Y := by
      change a.2.2 + t • (0 : Vector3) = a.2.2
      simp
    have hN : (multipliers (a + t • v)).u = fun x => n x + t * g x := rfl
    simp only [Energy.action, functional, hp, hY, hN, hsource, Pi.zero_apply, integral_zero, add_zero]
    let shifts := ∑ i, ∫ x, shift c z p i (a.2.2 i) x
    change (∫ x, bulk c z p x) + (∫ x, lapse c z p (fun s => n s + t * g s) x) + shifts =
      (∫ x, bulk c z p x) + (∫ x, lapse c z p n x) + shifts + t * (∫ x, lapse c z p g x)
    simp_rw [lapse_add_scaled c z p (f := n) (g := g) hn hg₁ t]
    rw [integral_add hbase (hgL.const_mul t), integral_const_mul]
    ring
  have hcrit := hCritical v (lapseVariation_valid hg hs)
  rw [haffine] at hcrit
  have hlin : HasDerivAt (fun t : ℝ => Energy.action c y 0 a + t * (∫ x, lapse c z p g x))
      (∫ x, lapse c z p g x) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, lapse c z p g x)).const_add (Energy.action c y 0 a))
  exact hlin.unique hcrit

/-- The divergence of a smooth compactly supported spatial current has zero integral. -/
theorem compact_current_integral {V : Vector3}
    (hV : Current V) (hK : ∀ i, HasCompactSupport (V i)) :
    Integrable (divergence V) ∧ (∫ x, divergence V x) = 0 := by
  have hi : Integrable (divergence V) :=
    integrable_finsetSum _ fun i _ => (partialD_continuous (hV i) i).integrable_of_hasCompactSupport
      ((hK i).fderiv_apply ℝ (axis i))
  exact ⟨hi, divergence_zero_memLp hV
    (fun i => (hV i).continuous.memLp_of_hasCompactSupport (hK i)) hi⟩

/-- The fundamental lemma for continuous scalar coefficients tested against
smooth compactly supported functions on space, with Lebesgue measure. -/
theorem zero_of_compact_pairings {g : Function3} (hg : Continuous g)
    (h : ∀ q : Function3, ContDiff ℝ ∞ q → HasCompactSupport q → (∫ x, q x * g x) = 0) :
    g = 0 := by
  refine Measure.eq_of_ae_eq (show g =ᵐ[volume] 0 from ?_) hg continuous_zero
  exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable h

private theorem divergence_continuous {V : Vector3} (h : Current V) :
    Continuous (divergence V) :=
  continuous_finsetSum Finset.univ fun i _ => partialD_continuous (h i) i

private theorem partialD_one (i : Axis) (x : Space3) : partialD (1 : Function3) i x = 0 := by
  change fderiv ℝ (fun _ : Space3 => (1 : ℝ)) x (axis i) = 0
  simp

/-- Compact critical equations at order two give the four pointwise ADM constraints. -/
theorem adm_equations_of_contDiff_two_critical {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x)
    (hf : Energy.finite c y 0 a) (hCritical : ∀ v : Aux, variation v →
      HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) 0 0) :
    (Energy.data y).AdmEquations c (Energy.potentials a) := by
  let z := Energy.data y
  let p := Energy.potentials a
  have hr := regularPoint_of_contDiff_two_fields hs ha hm
  have hdet (x : Space3) := (hr.positive x).det_pos
  have hsym (x : Space3) : (z.metric c p x).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hr.positive x).1
  have hF : Current (Energy.flux (z.metric c p)) := flux_current hr.metric hdet
  have hB : Continuous (Energy.bulk c z p) :=
    (canonicalParts_continuous_of_contDiff_two hr hs ha).1
  have hC : Continuous (scalarResidual c z p) := by
    convert hB.sub ((divergence_continuous hF).div_const c.gamma) using 1
    funext x
    have he := lapse_eq c z p 1 hr.metric hsym hdet contDiff_const x
    simp only [Energy.lapse, partialD_one, Pi.one_apply, one_mul, zero_mul,
      Finset.sum_const_zero, zero_div, add_zero] at he
    change _ = Energy.bulk c z p x - divergence (Energy.flux (z.metric c p)) x / c.gamma
    linarith only [he]
  have hscalar : scalarResidual c z p = 0 := by
    apply zero_of_compact_pairings hC
    intro q hq hqK
    have hq₁ : ContDiff ℝ 1 q := hq.of_le (by simp)
    let J : Vector3 := fun i x => q x * Energy.flux (z.metric c p) i x
    have hJ := compact_current_integral (V := J)
      (fun i => hq₁.mul (hF i)) (fun _ => hqK.mul_right)
    have hqC : Integrable (fun x => q x * scalarResidual c z p x) := (hq.continuous.mul hC).integrable_of_hasCompactSupport hqK.mul_right
    have he := lapse_compact_of_critical hf hr.n hCritical hF hq hqK
    change (∫ x, Energy.lapse c z p q x) = 0 at he
    simp_rw [lapse_eq c z p q hr.metric hsym hdet hq₁] at he
    rwa [integral_add hqC (hJ.1.div_const _), integral_div, hJ.2, zero_div, add_zero] at he
  have hvector (i : Axis) : (fun x => momentumResidual c z p x i) = 0 := by
    let V := momentumVector (z.metric c p) (z.momentum c p) i
    have hV : Current V := momentumVector_current (hr.metric.of_le (by decide)) hr.momentum i
    let A : Function3 := fun x => z.pi x * partialD z.phi i x +
      ∑ k, ∑ l, z.momentum c p x k l * entryD (z.metric c p) i k l x
    have hA : Continuous A :=
      ((Energy.velocity_smooth hs sc).continuous.mul
        (partialD_continuous ((Energy.position_smooth hs sc).of_le (by decide)) i)).add
        (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
          (hr.momentum k l).continuous.mul
            (partialD_continuous ((hr.metric k l).of_le (by decide)) i))
    have hR : Continuous (fun x => momentumResidual c z p x i) := by
      convert hA.sub ((divergence_continuous hV).const_mul 2) using 1
      funext x
      have he := shift_eq c z p i 1 hr.metric hdet hr.momentum hr.symmetric contDiff_const x
      simp only [Energy.shift, Pi.one_apply, one_mul, partialD_one, zero_mul,
        Finset.sum_const_zero, mul_zero, add_zero] at he
      change A x = momentumResidual c z p x i + 2 * divergence V x at he
      change _ = A x - 2 * divergence V x
      linarith only [he]
    apply zero_of_compact_pairings hR
    intro q hq hqK
    have hq₁ : ContDiff ℝ 1 q := hq.of_le (by simp)
    let J : Vector3 := fun j x => q x * V j x
    have hJ := compact_current_integral (V := J)
      (fun j => hq₁.mul (hV j)) (fun _ => hqK.mul_right)
    have hqR : Integrable (fun x => q x * momentumResidual c z p x i) := (hq.continuous.mul hR).integrable_of_hasCompactSupport hqK.mul_right
    have hshift := funext (shift_eq c z p i q hr.metric hdet hr.momentum hr.symmetric hq₁)
    have hi : Integrable (Energy.shift c z p i q) := by
      rw [hshift]
      exact hqR.add (hJ.1.const_mul 2)
    have he := shift_compact_of_critical hf (fun i => (hr.v i).differentiable one_ne_zero)
      hCritical i (contDiff_infty.mp hq) hqK hi
    rwa [hshift, integral_add hqR (hJ.1.const_mul 2), integral_const_mul,
      hJ.2, mul_zero, add_zero] at he
  exact fun x => ⟨congrFun hscalar x, fun i => congrFun (hvector i) x⟩

/-- The actual stationary branch satisfies the four ADM constraints pointwise. -/
theorem stationary_adm_equations {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    (Energy.data y).AdmEquations c (Energy.potentials a) :=
  adm_equations_of_contDiff_two_critical hs (fun f hf => (ha.regular f hf).1 2)
    (fun x => ⟨(ha.margins x).1, (ha.margins x).2.1⟩) ha.defined ha.critical

end QG.Scalar.Geometry
