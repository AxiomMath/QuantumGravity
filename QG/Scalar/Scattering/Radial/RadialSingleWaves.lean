import QG.Scalar.Scattering.PhaseSpace.CollisionBoostWaves
import QG.Spectral.Translations

/-! Spatial equivariance fixes the one-particle normalization of the
asymptotic comparison. On the null cone the entire free phase is a
function of spatial momentum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral Canonical.RadialGroup

open private free_cancel times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants} {x : Realized c} {f : Factors x}
variable {p : Packets x} {A : CollisionData} {full : Bool}

private def spatialFour (q : Four) : Four := (0,q.2)

private theorem spatialFour_measurable : Measurable spatialFour :=
  measurable_const.prodMk measurable_snd

/-- Commutation with the physical spatial characters suffices for every
bounded Borel multiplier of the spatial momentum. -/
theorem spatial_bounded_commute {U : Unitary x.H x.H}
    (hU : ∀ y v, U (freeTranslation x (0,y) v) = freeTranslation x (0,y) (U v))
    {b : Space3 → ℂ} (hb : IsBoundedBorel b) (v : x.H.E) :
    U (x.F.charge.bounded (b ∘ Prod.snd) v) = x.F.charge.bounded (b ∘ Prod.snd) (U v) := by
  let S := (marginal x.F.charge spatialFour_measurable).spectral
  have h (w : x.H.E) : S.law (U w) = S.law w := by
    let := S.finite (U w)
    let := S.finite w
    apply charDetermines c.quantum
    intro a
    have he : character c.hbar a ∘ spatialFour = character c.hbar (0,a.2) := by
      funext q
      simp [character,spatialFour]
    rw [← boundedDiag S (charBB _ _), ← boundedDiag S (charBB _ _),
      marginalBounded x.F.charge spatialFour_measurable (charBB _ _), he]
    change ⟪U w,freeTranslation x (0,a.2) (U w)⟫_ℂ = _
    rw [← hU, U.inner_map_map]
    rfl
  have hb' : IsBoundedBorel (b ∘ (Prod.snd : Four → Space3)) := by
    obtain ⟨C,hC⟩ := hb.2
    exact ⟨hb.1.comp measurable_snd,C,fun q => hC q.2⟩
  have he := (transferBounded h hb' v).symm
  rw [marginalBounded x.F.charge spatialFour_measurable hb'] at he
  exact he

private theorem low_null {v : x.H.E} (hv : finiteCount x 1 v) :
    x.F.charge.P {q | q.1 = ‖q.2‖} v = v := by
  have hN : MeasurableSet {q : Four | q.1 = ‖q.2‖} :=
    measurableSet_eq_fun measurable_fst measurable_snd.norm
  apply wave_extensionality x.F
  intro n
  by_cases hn : 1 < n
  · filter_upwards [x.F.particles _ hN n v, (finiteCount_iff 1 v).mp hv n hn] with k hk hz
    simpa only [hz, Pi.zero_apply, ite_self] using hk
  · filter_upwards [x.F.particles _ hN n v] with k hk
    have he : (freeTotal c.hbar k).1 = ‖(freeTotal c.hbar k).2‖ := by
      have hn' : n ≤ 1 := le_of_not_gt hn
      interval_cases n <;> simp [freeTotal,norm_smul,Real.norm_of_nonneg c.quantum.le]
    exact hk.trans (ite_eq_left he)

private def nullPhase (c : Constants) (t : ℝ) (z : Space3) : ℂ := forward c.hbar t ‖z‖

private theorem nullPhase_bb (c : Constants) (t : ℝ) :
    IsBoundedBorel (nullPhase c t) :=
  ⟨(forwardBB _ _).1.comp measurable_norm,1,fun z => by rw [nullPhase,forwardWave,waveNorm]⟩

private theorem low_phase {v : x.H.E} (hv : finiteCount x 1 v) (t : ℝ) :
    x.F.free t v = x.F.charge.bounded (nullPhase c t ∘ Prod.snd) v := by
  let N : Set Four := {q | q.1 = ‖q.2‖}
  have hn : MeasurableSet N := measurableSet_eq_fun measurable_fst measurable_snd.norm
  have hb : IsBoundedBorel (nullPhase c t ∘ (Prod.snd : Four → Space3)) :=
    ⟨(nullPhase_bb c t).1.comp measurable_snd,1,fun q => by
      simp only [Function.comp_apply,nullPhase,forwardWave,waveNorm,le_refl]⟩
  have he : character c.hbar (-t,0) * ind N = (nullPhase c t ∘ Prod.snd) * ind N := by
    funext q
    by_cases h : q ∈ N
    · have hq : q.1 = ‖q.2‖ := h
      simp [character, nullPhase,forward,hq,neg_div]
    · simp [ind,h]
  have hN : x.F.charge.P N v = v := low_null hv
  rw [← translations_time, translations_spectral, ← hN, ← boundedInd _ hn,
    boundedMul _ (charBB _ _) (indBB hn), he, boundedMul _ hb (indBB hn)]

/-- The norm of the defect is constant on a free vacuum or single orbit,
so a vanishing asymptotic defect already vanishes at time zero. -/
theorem fixed_of_spatial_end {U : Unitary x.H x.H}
    (hU : ∀ y v, U (freeTranslation x (0,y) v) = freeTranslation x (0,y) (U v))
    {v : x.H.E} (hv : finiteCount x 1 v) {out : Bool}
    (h : Tendsto (fun t => freeTranslate x U t v) (times out) (𝓝 v)) :
    U v = v := by
  have he (t : ℝ) : ‖freeTranslate x U t v - v‖ = ‖U v - v‖ := by
    have hb : ∀ w, ‖x.F.charge.bounded (nullPhase c t ∘ Prod.snd) w‖ = ‖w‖ := by
      intro w
      rw [← marginalBounded x.F.charge measurable_snd (nullPhase_bb c t)]
      refine (unitaryPhase _ (nullPhase_bb c t) ?_).norm_map w
      funext z
      change (star (forward c.hbar t) * forward c.hbar t) ‖z‖ = 1
      rw [forwardWave, ← waveNeg, ← waveAdd, neg_add_cancel, waveZero]
      rfl
    rw [← free_norm (x := x) t, map_sub, freeTranslate_apply, free_cancel,
      low_phase hv, spatial_bounded_commute hU (nullPhase_bb c t), ← map_sub, hb]
  have ht := (h.sub_const v).norm
  simp only [sub_self, norm_zero, he] at ht
  let := times_neBot out
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_const_nhds_iff.mp ht))

theorem radial_low (g : GeneratorLaw p A full) (hR : RadialEnds f)
    {v : x.H.E} (hv : finiteCount x 1 v) : f.radial v = v := by
  have hu := f.symmetries f.radial (by simp)
  have h : Tendsto (fun t => freeTranslate x f.radial t v) (times true)
      (𝓝 (collision x (-1/2) v)) := (hR true).1.1 v
  rw [collision_low g _ hv] at h
  exact fixed_of_spatial_end hu.2.2.2.1 hv h

theorem radial_single_spectral (g : GeneratorLaw p A full)
    (he : x.energyMap = f.particle.symm.trans f.radial) (hR : RadialEnds f)
    (a : Amp) (ha : Amplitude a) : x.energyMap (f.particle (p.single a)) = p.single a := by
  rw [he,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  exact radial_low g hR (single_count p ha)

/-- The full wave operators need only the particle defect and the actual
radial ends once the signed lift is installed. -/
theorem FullCollisionCoreBounds.completeWaves_of_particle (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (he : x.energyMap = f.particle.symm.trans f.radial)
    (hR : RadialEnds f) (hP : Canonical.CellFrame.decaysOnFree x (unitaryOp f.particle - 1)) :
    CompleteWaves p f :=
  completeWaves_of_radial g he hR hP (radial_single_spectral g he hR) (h.generator_boost g)

end QG.Scalar.Scattering
