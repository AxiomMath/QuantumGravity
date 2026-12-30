import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyGradient
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencySelection
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceInterval

/-! `sp:II:dy:fit-theorem`. Uniform gradient consistency at every signed reference date,
including moving dyads on the mass boundary. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The strong free energy of the exact phase point. -/
theorem orbit_reference_free {y : Amp} (hy : X 2 y) :
    strongFree (newtonPoint y) = normAmp y ^ 2 := by
  rw [strongFree_weakNorm,newton_point_eq hy,weakNorm_physical hy]

/-- For any order-six weak-jet price fixed in advance, the same tail of
the trial works on the entire compact orbit and every bounded ratio. -/
theorem orbit_consistency_uniform (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ →
    ∀ {r T : ℝ} {u : Amp} {q : ℝ → Amp}, 0 < r → r ≤ newtonPhaseRadius c S.blocks.a →
      OrbitReference c S.blocks.a r T u q →
    ∀ {D : ℝ}, 0 ≤ D → ∀ (R : ℝ) {ε : ℝ}, 0 < ε →
    ∀ᶠ i : ℕ in atTop, ∀ (hi : S.blocks.trialPower ≤ i) {L : ℝ} (hL : 0 < L),
      L/scale i ∈ Icc 1 R → ∀ f : E → ℝ,
        OrbitRowReading S.design trial.stages hL hi f → OrbitRowRegular r D f →
      ∀ t ∈ Icc (-T) T,
        let z := newtonPoint (q t)
        weakNorm (newtonGradient f z -
          newtonDyadGradient c S.blocks.a (L/scale i) (strongFree z)
            ((einsteinStationary c).E u - strongFree z) z
            ((trialEinsteinPhysicalGradient c).gradient z)) ≤ ε := by
  obtain ⟨a₁,h₁,select⟩ := orbit_consistency_selection c
  obtain ⟨a₂,h₂,plateau⟩ := orbit_consistency_plateau c
  refine ⟨min a₁ a₂,lt_min h₁ h₂,?_⟩
  intro A S b ℓ C₀ trial ha r T u q hr hr' ref D hD R ε hε
  obtain ⟨C,hC,rows⟩ := plateau S trial (ha.trans (min_le_right _ _)) R
  obtain ⟨B,hB,hOrder⟩ := ref.orders 8
  let p := newtonPoint ∘ q
  let g (L : ℝ) (i : ℕ) (z : E) :=
    newtonDyadGradient c S.blocks.a (L/scale i) (strongFree z)
      ((einsteinStationary c).E u - strongFree z) z ((trialEinsteinPhysicalGradient c).gradient z)
  have hLate := rows (isCompact_Icc.image_of_continuousOn ref.continuous) ref.scale (half_pos hε)
  have hTop : Tendsto (fun i => S.design.windows.stage (scale i)) atTop atTop :=
    S.design.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hWidth := (trial.width.comp hTop).eventually_ge_atTop 1
  by_contra! bad
  have failures (n : ℕ) : ∃ i ≥ n, (1 ≤ ℓ (S.design.windows.stage (scale i))) ∧
      ∃ hi : S.blocks.trialPower ≤ i, ∃ L : ℝ, ∃ hL : 0 < L, L/scale i ∈ Icc 1 R ∧
        ∃ f : E → ℝ, OrbitRowReading S.design trial.stages hL hi f ∧ OrbitRowRegular r D f ∧
        ∃ t ∈ Icc (-T) T,
          ε/2 < weakNorm (newtonGradient f (p t) -
            newtonGradient (newtonPhysicalRow S.design trial.stages hL i) (p t)) ∧
          let V := newtonPhysicalRow S.design trial.stages hL i
          NewtonKernelPair V ∧ (∀ v z, V (newtonTranslate v z) = V z) ∧
            ∀ z : E, ‖z‖ ≤ newtonPhaseRadius c S.blocks.a → NewtonKernelJets 6 z V C C C := by
    obtain ⟨i,hin,⟨hi,L,hL,hR,f,hf,hReg,t,ht,hErr⟩,hw,hRows⟩ :=
      frequently_atTop.mp (bad.and_eventually (hWidth.and hLate)) n
    obtain ⟨hPair,hTr,hJets,hLimit⟩ := hRows hL hR
    have hAt := hLimit (p t) ⟨t,ht,rfl⟩
    refine ⟨i,hin,hw,hi,L,hL,hR,f,hf,hReg,t,ht,?_,hPair,hTr,hJets⟩
    let V := newtonPhysicalRow S.design trial.stages hL i
    change ¬ weakNorm (newtonGradient f (p t) - g L i (p t)) ≤ ε at hErr
    replace hErr := lt_of_not_ge hErr
    change weakNorm (newtonGradient V (p t) - g L i (p t)) ≤ ε/2 at hAt
    unfold weakNorm at hAt hErr ⊢
    rw [map_sub] at hAt hErr ⊢
    have hTri := norm_sub_le_norm_sub_add_norm_sub (weakHilbert (newtonGradient f (p t)))
      (weakHilbert (newtonGradient V (p t))) (weakHilbert (g L i (p t)))
    exact lt_of_not_ge fun h => hErr.not_ge (hTri.trans ((add_le_add h hAt).trans_eq (add_halves _)))
  choose i hn hw hi L hl hRatio f hf hReg t ht hErr hRows using failures
  let s n := L n / scale (i n)
  have hCollar (n : ℕ) : s n * strongFree (p (t n)) ∈
      Icc (5/8*(c.mass*S.blocks.a)) (7/4*(c.mass*S.blocks.a)) := by
    by_contra ho
    have h := OrbitRowReading.off (hi := hi n) (hL := hl n) (hf n) ho
    have hz := congrArg weakNorm (sub_eq_zero.mpr h)
    rw [show weakNorm 0 = 0 by simp [weakNorm]] at hz
    exact (half_pos hε).not_ge ((hErr n).le.trans_eq hz)
  obtain ⟨⟨s₀,t₀⟩,⟨hs₀,ht₀⟩,φ,hφ,hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (s n,t n))
      (fun n => ⟨hRatio n,ht n⟩)
  have hs : 0 < s₀ := zero_lt_one.trans_le hs₀.1
  have hst : Tendsto (s ∘ φ) atTop (𝓝 s₀) := hlim.fst_nhds
  have hTime : Tendsto (t ∘ φ) atTop (𝓝 t₀) := hlim.snd_nhds
  have hPoint : Tendsto (p ∘ t ∘ φ) atTop (𝓝 (p t₀)) :=
    (ref.continuous.continuousWithinAt ht₀).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hTime,.of_forall fun n => ht (φ n)⟩)
  have hMass := (strongFree_hasFDerivAt (p t₀)).continuousAt.tendsto.comp hPoint
  have hSupport := isClosed_Icc.mem_of_tendsto (hst.mul hMass) (.of_forall fun n => hCollar (φ n))
  have hBall := ((ref.scale (p t₀) ⟨t₀,ht₀,rfl⟩).2 s₀ hs hSupport).1
  have hy := ref.orbit.smooth t₀ (abs_le.mpr ht₀)
  change s₀ * strongFree (newtonPoint (q t₀)) ∈ _ at hSupport
  rw [orbit_reference_free (hy 2)] at hSupport
  have hp : 0 < normAmp (q t₀) := by
    have hq := (mul_pos (by norm_num) trial.bounds.scale_pos).trans_le hSupport.1
    exact (Real.sqrt_nonneg _).lt_of_ne fun he => by
      change 0 = normAmp (q t₀) at he
      rw [← he] at hq
      simp at hq
  have hit := tendsto_atTop_mono hn tendsto_id
  obtain ⟨ψ,hψ,h,hh,htop,hValue⟩ :=
    select S trial (ha.trans (min_le_left _ _)) (i := i ∘ φ)
      (fun n => hi (φ n)) (hit.comp hφ.tendsto_atTop) (fun n => hw (φ n))
      (L := L ∘ φ) (fun n => hl (φ n)) (fun n => hRatio (φ n)) hs hst
      (hy 2) hp (ref.strict t₀ (abs_le.mpr ht₀)) hPoint hSupport.2 hBall
      (f := f ∘ φ) (fun n => hf (φ n))
  let k := φ ∘ ψ
  have hEnds (n : ℕ) := abs_le.mpr (ht (k n))
  have hGradient := orbit_consistency_gradient hr hr' hD hC.le hB
    (f := f ∘ k) (g := fun n => newtonPhysicalRow S.design trial.stages (hl (k n)) (i (k n)))
    (u := q ∘ t ∘ k) (fun n => hReg (k n)) (fun n => hRows (k n))
    (fun n => ⟨ref.orbit.smooth _ (hEnds n),ref.six _ (hEnds n),hOrder _ (ht (k n))⟩)
    hh htop hValue
  obtain ⟨n,hn⟩ := (hGradient.eventually_le_const (half_pos hε)).exists
  exact (hErr (k n)).not_ge hn

end QG.Scalar.Dynamics.Einstein
