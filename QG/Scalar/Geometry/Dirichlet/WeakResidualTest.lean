import QG.Scalar.Geometry.Dirichlet.VariationOrbit
import QG.Scalar.Geometry.Spacetime.ShiftCommutator
import QG.Scalar.Geometry.Dirichlet.HamiltonianJet
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! On compact tests of the lapse and shift, the represented weak
variation is precisely the pairing with the ADM residuals. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology ContDiff
namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity QG.Canonical

set_option maxHeartbeats 1100000

def multiplierVariation (m : Function3) (V : Vector3) : Aux := ((0,0),m,V)

private theorem multiplierVariation_diff {m : Function3} {V : Vector3}
    (hm : ContDiff ℝ 1 m) (hV : Current V) (x : Space3) :
    ∀ f ∈ auxFields (multiplierVariation m V), DifferentiableAt ℝ f x := by
  intro f hf
  simp only [multiplierVariation, auxFields, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.mem_ofFn', Set.mem_range, Pi.zero_apply, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact differentiableAt_const _
  · exact hm.differentiable one_ne_zero x
  · exact differentiableAt_const _
  · exact (hV i).differentiable one_ne_zero x

private theorem partialD_add_scale {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (t : ℝ) (i : Axis) :
    partialD (f + t • g) i x = partialD f i x + t * partialD g i x := by
  unfold partialD
  rw [fderiv_add hf (hg.const_smul t), _root_.add_apply, fderiv_const_smul hg,
    _root_.smul_apply, smul_eq_mul]

private theorem firstDensity_multiplier_line {c : Constants} {z : Fields} {p a : Potentials}
    {m : Function3} {V : Vector3} {x : Space3}
    (ha : DifferentiableAt ℝ a.u x) (hA : ∀ i, DifferentiableAt ℝ (a.Y i) x)
    (hm : DifferentiableAt ℝ m x) (hV : ∀ i, DifferentiableAt ℝ (V i) x) (t : ℝ) :
    firstDensity c z p ⟨a.u + t • m, a.Y + t • V⟩ x = firstDensity c z p a x + t *
      (Energy.lapse c z p m x + dot3 (metricLie (z.metric c p) V x) (z.momentum c p x) +
        advection V z x) := by
  have hY (i : Axis) : (a.Y + t • V) i = a.Y i + t • V i := rfl
  have hLie : metricLie (z.metric c p) (a.Y + t • V) x =
      metricLie (z.metric c p) a.Y x + t • metricLie (z.metric c p) V x := by
    ext i j
    simp only [metricLie, Matrix.of_apply, lieMetric, hY, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      partialD_add_scale (hA _) (hV _), Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hAdv : advection (a.Y + t • V) z x = advection a.Y z x + t * advection V z x := by
    simp only [advection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [firstDensity, Energy.lapse, Energy.bulk, Energy.flux, connectionFlux, hLie, hAdv,
    dot3_add_left, dot3_scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, partialD_add_scale ha hm,
    mul_add, Finset.sum_add_distrib]
  have hs : (∑ i, connFlux (densInv (z.metric c p) x) (gamma3 (z.metric c p) x) i *
      (t * partialD m i x)) = t * ∑ i, partialD m i x *
        connFlux (densInv (z.metric c p) x) (gamma3 (z.metric c p) x) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

/-- The pointwise represented derivative along a pure multiplier
variation is the first-order density for that multiplier. -/
theorem weak_multiplier_integrand {c : Constants} {y : Amp} {a : Aux}
    (H : RegularState c (Energy.data y) (Energy.potentials a))
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f) {m : Function3} {V : Vector3}
    (hm : ContDiff ℝ 1 m) (hV : Current V) (x : Space3) :
    fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0
      (auxiliaryJetAt (multiplierVariation m V) x) =
      Energy.lapse c (Energy.data y) (Energy.potentials a) m x +
      dot3 (metricLie ((Energy.data y).metric c (Energy.potentials a)) V x)
        ((Energy.data y).momentum c (Energy.potentials a) x) + advection V (Energy.data y) x := by
  let b := multiplierVariation m V
  let z := Energy.data y
  let p := Energy.potentials a
  let M := Energy.multipliers a
  let J := auxiliaryJetAt b x
  let K := densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)
  have hdet : 0 < ((baseDensityValues c y a x).shiftBy (valuesOfJet 0) 1).metric.det := by
    have hz : (valuesOfJet 0).metric = 0 := by ext i j; simp [valuesOfJet]
    simpa [DensityValues.shiftBy, hz, baseDensityValues, densityValues] using H.metric.pos x
  have hdK : DifferentiableAt ℝ K 0 := (densityAtJet_smooth c _ _ 0 hdet (n := 1)).differentiableAt_one
  have hline : HasDerivAt (fun t : ℝ => t • J) J 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const J
  have hD := hdK.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ J).symm
  have hpoint (t : ℝ) : K (t • J) = firstDensity c z p ⟨M.u + t • m, M.Y + t • V⟩ x := by
    have hA (f) (hf : f ∈ auxFields a) := (ha f hf).differentiable one_ne_zero x
    have hv : ∀ f ∈ auxFields (0 : Aux), DifferentiableAt ℝ f x := fun f hf =>
      ((compactVariation_zero f hf).2 1).differentiable one_ne_zero x
    have hZ (i j : Axis) := (H.metric.smooth i j).differentiable (by decide) x
    have he := firstAuxDensity_eq_densityAtJet c z a b 0 x t 0 hA
      (multiplierVariation_diff hm hV x) hv hZ
    have hP : Energy.potentials (a + t • b) = p := by
      simp [b, multiplierVariation, p, Energy.potentials]
    have hM : Energy.multipliers (a + t • b) = ⟨M.u + t • m, M.Y + t • V⟩ := rfl
    simpa only [zero_smul, add_zero, hP, hM, K, J, baseDensityValues, baseDensityRates, z, p, M]
      using he.symm
  have hM : DifferentiableAt ℝ M.u x :=
    (ha _ (auxiliarySlot_mem a (true,none))).differentiable one_ne_zero x
  have hY (i : Axis) : DifferentiableAt ℝ (M.Y i) x :=
    (ha _ (auxiliarySlot_mem a (true,some i))).differentiable one_ne_zero x
  let D := Energy.lapse c z p m x + dot3 (metricLie (z.metric c p) V x) (z.momentum c p x) +
    advection V z x
  have hD' : HasDerivAt (fun t : ℝ => firstDensity c z p M x + t * D) D 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const D).const_add (firstDensity c z p M x)
  have he : (fun t : ℝ => K (t • J)) = fun t => firstDensity c z p M x + t * D :=
    funext fun t => (hpoint t).trans (firstDensity_multiplier_line hM hY
      (hm.differentiable one_ne_zero x) (fun i => (hV i).differentiable one_ne_zero x) t)
  change HasDerivAt (fun t : ℝ => K (t • J)) (fderiv ℝ K 0 J) 0 at hD
  rw [he] at hD
  exact hD.unique hD'


/-- For compact multiplier tests, the represented weak auxiliary
variation equals the integrated pairing with the four ADM residuals. -/
theorem weakVariation_multiplier_data {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f)
    {m : Function3} {V : Vector3} (hm : ContDiff ℝ 2 m) (hM : HasCompactSupport m)
    (hV : ∀ i, ContDiff ℝ 2 (V i)) (hVK : ∀ i, HasCompactSupport (V i)) :
    Integrable (fun x => m x * scalarResidual c (Energy.data y) (Energy.potentials a) x +
      shiftDensity c (Energy.data y) (Energy.potentials a) V x) ∧
    Dirichlet.weakVariation c y a (multiplierVariation m V) = ∫ x,
      m x * scalarResidual c (Energy.data y) (Energy.potentials a) x +
        shiftDensity c (Energy.data y) (Energy.potentials a) V x := by
  let z := Energy.data y
  let p := Energy.potentials a
  let g := z.metric c p
  let P := z.momentum c p
  let L : Vector3 := fun i x => m x * Energy.flux g i x
  let S := shiftFlux g P V
  let B := c.gamma⁻¹ • L + (2 : ℝ) • S
  let K := tsupport m ∪ ⋃ i, tsupport (V i)
  let D : Function3 := fun x => Energy.lapse c z p m x + dot3 (metricLie g V x) (P x) + advection V z x
  have H : RegularState c z p := ⟨regularMetric_of_posDef hr.metric hr.positive, hr.symmetric,
    hr.momentum, Energy.position_smooth hy sc, Energy.velocity_smooth hy sc⟩
  have hm₁ : ContDiff ℝ 1 m := hm.of_le (by decide)
  have hV₁ : Current V := fun i => (hV i).of_le (by decide)
  have hF : Current (Energy.flux g) := Energy.flux_current H.metric.smooth H.metric.pos
  have hL : Current L := fun i => hm₁.mul (hF i)
  have hS : Current S := shiftFlux_smooth (H.metric.smooth.of_le (by decide)) H.momentum hV₁
  have hSK (i : Axis) : HasCompactSupport (S i) := by
    rw [show S i = ∑ j : Axis, fun x => V j x * momentumVector g P j i x by
      funext x; simp [S, shiftFlux]]
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun j _ => (hVK j).mul_right
  have hBC : Current B := (hL.scale c.gamma⁻¹).add (hS.scale 2)
  have hBK (i : Axis) : HasCompactSupport (B i) := by
    have hLK : HasCompactSupport (L i) := hM.mul_right
    change HasCompactSupport ((fun _ : Space3 => c.gamma⁻¹) • L i + (fun _ : Space3 => (2 : ℝ)) • S i)
    exact hLK.smul_left.add (hSK i).smul_left
  have hB' := compact_current_integral hBC hBK
  have hK : IsCompact K := hM.union (isCompact_iUnion hVK)
  have hDc : Continuous D := by
    have F : HamiltonianFamily c (fun _ => z) (fun _ => p) :=
      ⟨fun i j => (H.metric.smooth i j).comp contDiff_snd,
        fun i j => (H.momentum i j).comp contDiff_snd, H.scalar.comp contDiff_snd,
        H.pi.comp contDiff_snd⟩
    have hKin : ContDiff ℝ 1 (z.kinetic c p) := contDiff_iff_contDiffAt.mpr fun x =>
      (F.kinetic_smooth (u := (0,x)) (H.metric.pos x)).comp x
        (show ContDiffAt ℝ 1 (fun y : Space3 => ((0 : ℝ),y)) x from
          contDiffAt_const.prodMk contDiffAt_id)
    have hG (a i j : Axis) : Continuous (fun x => gamma3 g x a i j) :=
      (christ_smooth H.metric.smooth H.metric.pos i a j).continuous
    have hC : Continuous (fun x => connBulk (densInv g x) (gamma3 g x)) := by
      simp only [connBulk]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (densInv_smooth H.metric.smooth H.metric.pos i j).continuous.mul
          (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
            ((hG k j l).mul (hG l i k)).sub ((hG k k l).mul (hG l i j)))
    have hbulk : Continuous (Energy.bulk c z p) := hKin.continuous.sub (hC.div_const _)
    have hLapse : Continuous (Energy.lapse c z p m) :=
      (hm.continuous.mul hbulk).add ((continuous_finsetSum _ fun i _ =>
        (partialD_smooth (m := 1) hm i).continuous.mul (hF i).continuous).div_const _)
    have hAd : Continuous (advection V z) := continuous_finsetSum _ fun i _ =>
      (hV₁ i).continuous.mul (H.pi.continuous.mul (partialD_smooth (m := 1) H.scalar i).continuous)
    exact (hLapse.add ((dot_smooth H.momentum (metricLie_smooth H.metric.smooth hV)).continuous)).add hAd
  have hDK : HasCompactSupport D := HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
    by_contra hxK
    have hm₀ : m =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hxK (Or.inl h))
    have hV₀ (i : Axis) : V i =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hxK (Or.inr (mem_iUnion.mpr ⟨i,h⟩)))
    have hv (i : Axis) : V i x = 0 := (hV₀ i).eq_of_nhds
    have hd {f : Function3} (hf : f =ᶠ[𝓝 x] 0) (i : Axis) : partialD f i x = 0 := by
      simp [partialD, hf.fderiv_eq (𝕜 := ℝ)]
    have hz : m x = 0 := hm₀.eq_of_nhds
    exact hx (by simp [D, Energy.lapse, hz, hd hm₀, hv, fun i j => hd (hV₀ i) j,
      metricLie, lieMetric, dot3, advection])
  have hDI : Integrable D := hDc.integrable_of_hasCompactSupport hDK
  have he (x : Space3) : D x - divergence B x =
      m x * scalarResidual c z p x + shiftDensity c z p V x := by
    have hl := Energy.lapse_eq c z p m H.metric.smooth H.metric.symm H.metric.pos hm₁ x
    change Energy.lapse c z p m x = _ + divergence L x / c.gamma at hl
    have hs := shift_identity H hV₁ x
    change shiftDensity c z p V x = _ + _ - 2 * divergence S x at hs
    simp only [D, B, (hL.scale c.gamma⁻¹).div_add (hS.scale 2), div_scale]
    simp only [div_eq_mul_inv] at hl
    linear_combination hl - hs
  refine ⟨(hDI.sub hB'.1).congr (.of_forall he), ?_⟩
  calc
    _ = ∫ x, D x := integral_congr_ae (.of_forall (weak_multiplier_integrand H ha hm₁ hV₁))
    _ = (∫ x, D x) - (∫ x, divergence B x) := by rw [hB'.2, sub_zero]
    _ = ∫ x, D x - divergence B x := (integral_sub hDI hB'.1).symm
    _ = _ := integral_congr_ae (.of_forall he)

theorem weakVariation_multiplier {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f)
    {m : Function3} {V : Vector3} (hm : ContDiff ℝ 2 m) (hM : HasCompactSupport m)
    (hV : ∀ i, ContDiff ℝ 2 (V i)) (hVK : ∀ i, HasCompactSupport (V i)) :
    Dirichlet.weakVariation c y a (multiplierVariation m V) = ∫ x,
      m x * scalarResidual c (Energy.data y) (Energy.potentials a) x +
        shiftDensity c (Energy.data y) (Energy.potentials a) V x :=
  (weakVariation_multiplier_data hr hy ha hm hM hV hVK).2

end QG.Scalar.Geometry
