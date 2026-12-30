import QG.Canonical.FirstOrder
import QG.Canonical.EnergyBoundary

/-! Compact lapse tests and the actual lapse integral at a stationary point. -/

noncomputable section
open Filter MeasureTheory
open QG.ScalarModel QG.Geometry
open scoped ContDiff ENNReal Topology

namespace QG.Canonical.Energy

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

theorem lapse_test_integral_zero {c : Constants} {y : Amp} {a : Aux}
    (h : Stationary c y 0 a) (hc : Current (flux (spatialMetric c y a)))
    {g : Function3} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∫ x, lapse c (data y) (potentials a) g x) = 0 := by
  let z := data y
  let p := potentials a
  let n := a.2.1
  let v := lapseVariation g
  have hnmem : n ∈ auxFields a := by simp [n, auxFields]
  have hn : ContDiff ℝ 1 n := (h.regular n hnmem).1 1
  have hg₁ : ContDiff ℝ 1 g := contDiff_infty.mp hg 1
  have hc' : Current (flux (z.metric c p)) := hc
  have hgL : Integrable (lapse c z p g) :=
    (compact_mul_integrable h.defined.1 hg.continuous hs).add ((divergence_ibp hc' hg₁ hs).1.div_const _)
  have hbase : Integrable (lapse c z p n) := h.defined.2.1
  have hsource (b : Aux) : source c y 0 b = 0 :=
    funext fun x => source_off c y 0 b x rfl
  have haffine : (fun t : ℝ => action c y 0 (a + t • v)) =
      fun t : ℝ => action c y 0 a + t * (∫ x, lapse c z p g x) := by
    funext t
    have hfirst : (a + t • v).1 = a.1 := by
      change a.1 + t • (0 : Function3 × Vector3) = a.1
      simp
    have hp : potentials (a + t • v) = p := by simp only [potentials, p, hfirst]
    have hY : (multipliers (a + t • v)).Y = (multipliers a).Y := by
      change a.2.2 + t • (0 : Vector3) = a.2.2
      simp
    have hN : (multipliers (a + t • v)).u = fun x => n x + t * g x := rfl
    simp only [action, functional, hp, hY, hN, hsource, Pi.zero_apply, integral_zero, add_zero]
    let shifts := ∑ i, ∫ x, shift c z p i (a.2.2 i) x
    change (∫ x, bulk c z p x) + (∫ x, lapse c z p (fun s => n s + t * g s) x) + shifts =
      (∫ x, bulk c z p x) + (∫ x, lapse c z p n x) + shifts + t * (∫ x, lapse c z p g x)
    simp_rw [lapse_add_scaled c z p hn hg₁ t]
    rw [integral_add hbase (hgL.const_mul t), integral_const_mul]
    ring
  have hcrit := h.critical v (lapseVariation_valid hg hs)
  rw [haffine] at hcrit
  have hlin : HasDerivAt (fun t : ℝ => action c y 0 a + t * (∫ x, lapse c z p g x))
      (∫ x, lapse c z p g x) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, lapse c z p g x)).const_add (action c y 0 a))
  exact hlin.unique hcrit

theorem divergence_flux_ae_eq {c : Constants} {y : Amp} {a : Aux}
    (h : Stationary c y 0 a) (hc : Current (flux (spatialMetric c y a))) :
    divergence (flux (spatialMetric c y a)) =ᵐ[volume]
      fun x => c.gamma * bulk c (data y) (potentials a) x := by
  let V := flux (spatialMetric c y a)
  let B := bulk c (data y) (potentials a)
  have hB : Integrable B := h.defined.1
  have hD : Continuous (divergence V) :=
    continuous_finsetSum _ fun i _ => partialD_continuous (hc i) i
  have hloc : LocallyIntegrable (fun x => divergence V x - c.gamma * B x) volume :=
    hD.locallyIntegrable.sub (hB.const_mul c.gamma).locallyIntegrable
  have hzero := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hs => by
    have hg₁ : ContDiff ℝ 1 g := contDiff_infty.mp hg 1
    obtain ⟨hgrad, hibp⟩ := divergence_ibp hc hg₁ hs
    have hgB := compact_mul_integrable hB hg.continuous hs
    have hgD : Integrable (fun x => g x * divergence V x) :=
      (hg.continuous.mul hD).integrable_of_hasCompactSupport hs.mul_right
    have htest := lapse_test_integral_zero h hc hg hs
    change (∫ x, g x * B x + (∑ i, partialD g i x * V i x) / c.gamma) = 0 at htest
    rw [integral_add hgB (hgrad.div_const _), integral_div] at htest
    have he : (∫ x, g x * divergence V x) = c.gamma * ∫ x, g x * B x := by
      field_simp [(gamma_pos c).ne'] at htest
      linarith only [htest, hibp]
    simp only [smul_eq_mul, mul_sub]
    simp_rw [mul_left_comm (g _) c.gamma]
    rw [integral_sub hgD (hgB.const_mul _), integral_const_mul, he, sub_self])
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

theorem lapse_integral_zero {c : Constants} {y : Amp} {a : Aux}
    (h : Stationary c y 0 a) (hc : Current (flux (spatialMetric c y a)))
    (hV : ∀ i, MemLp (flux (spatialMetric c y a) i) 2 volume) :
    (∫ x, lapse c (data y) (potentials a) a.2.1 x) = 0 := by
  let n := a.2.1
  let V := flux (spatialMetric c y a)
  let L := lapse c (data y) (potentials a) n
  have hnmem : n ∈ auxFields a := by simp [n, auxFields]
  have hn : ContDiff ℝ 1 n := (h.regular n hnmem).1 1
  have hw : Current (fun i x => n x * V i x) := fun i => hn.mul (hc i)
  have he : divergence (fun i x => n x * V i x) =ᵐ[volume] fun x => c.gamma * L x := by
    filter_upwards [divergence_flux_ae_eq h hc] with x hx
    have hprod : divergence (fun i s => n s * V i s) x =
        n x * divergence V x + ∑ i, partialD n i x * V i x := by
      unfold divergence
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [partialD_mul (hn.differentiable one_ne_zero x) ((hc i).differentiable one_ne_zero x),
          mul_comm (V i x)]
    rw [hprod, hx]
    change _ = c.gamma * (n x * bulk c (data y) (potentials a) x +
      (∑ i, partialD n i x * V i x) / c.gamma)
    rw [mul_add, mul_div_cancel₀ _ (gamma_pos c).ne']
    ring
  have hL : Integrable L := h.defined.2.1
  have hd := (hL.const_mul c.gamma).congr he.symm
  have hzero := divergence_zero_mul_memLp (h.dirichlet n hnmem) hV hw hd
  rw [integral_congr_ae he, integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (gamma_pos c).ne'

end QG.Canonical.Energy
