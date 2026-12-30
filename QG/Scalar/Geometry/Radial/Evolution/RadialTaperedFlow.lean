import QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseFlow

/-! Real radial frequency tapers supported in a finite upper ball. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

open private mulAmp mulAmp_X mulPhase_apply cutSymbol cutSymbol_bound cutSymbol_measurable
  from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private radial_energyCutoff_smooth from QG.Scalar.Geometry.Radial.Regularity.RadialHighFrequency
open private bounded_phase_ode_signed screenedHighCut screenedHighCut_idem
  from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseFlow
open private const_of_zero_deriv from QG.Scalar.Geometry.Flow.CutFlow

/-- The common physical amplitude multiplier and completed phase multiplier.
The natural cutoff cap only needs to contain the support. -/
structure RadialHighRegularizer where
  cap : ℕ
  amp : Amp → Amp
  phase : Phase →L[ℝ] Phase
  opNorm : ‖phase‖ ≤ 1
  supported : ∀ {x}, X 0 x → SmoothEnergy (amp x) ∧ energyCutoff cap (amp x) = amp x
  read : ∀ {m x}, X m x → phase (coordinates m x) = coordinates m (amp x)

/-- Any measurable real taper with values in [0,1] has the upper-cutoff
Fourier properties. The commutator estimate requires additional control
of the taper and is independent of this operator construction. -/
def radialHighRegularizerOfSymbol (cap : ℕ) (p : Space3 → ℝ) (hp : Measurable p)
    (hP : ∀ k, p k ∈ Icc 0 1)
    (hZero : ∀ k ∉ Metric.ball (0 : Space3) (cap : ℝ), p k = 0) :
    RadialHighRegularizer := by
  let σ (k : Space3) : ℂ := p k
  have hσM : Measurable σ := Complex.continuous_ofReal.measurable.comp hp
  have hσB (k : Space3) : ‖σ k‖ ≤ 1 := by
    rw [show σ k = (p k : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (hP k).1]
    exact (hP k).2
  refine ⟨cap,mulAmp σ,mulPhase hσM hσB,mulPhase_opNorm hσM hσB,?_,
    fun h => mulPhase_apply hσM hσB h⟩
  · intro x hx
    have hX := mulAmp_X hx hσM hσB
    have hcut : energyCutoff cap (mulAmp σ x) = mulAmp σ x := by
      funext k
      by_cases hk : k ∈ Metric.ball (0 : Space3) (cap : ℝ)
      · simp [energyCutoff,hk]
      · simp [energyCutoff,hk,mulAmp,σ,hZero k hk]
    exact ⟨hcut ▸ radial_energyCutoff_smooth hX cap,hcut⟩

/-- The amplitude map is the literal real Fourier multiplier. -/
theorem radialHighRegularizerOfSymbol_amp (cap : ℕ) (p : Space3 → ℝ) (hp : Measurable p)
    (hP : ∀ k, p k ∈ Icc 0 1)
    (hZero : ∀ k ∉ Metric.ball (0 : Space3) (cap : ℝ), p k = 0) (x : Amp) :
    (radialHighRegularizerOfSymbol cap p hp hP hZero).amp x = weightedAmp x p := by
  funext k i
  rfl

/-- The upper-only multiplier has a one-spare-derivative tail bound. -/
theorem radial_taper_high_tail (n cap : ℕ) (p : Space3 → ℝ) (hp : Measurable p)
    (hP : ∀ k, p k ∈ Icc 0 1)
    (hZero : ∀ k ∉ Metric.ball (0 : Space3) (cap : ℝ), p k = 0)
    (hOne : ∀ k ∈ Metric.ball (0 : Space3) (n : ℝ), p k = 1)
    {m : ℕ} {x : Amp} (hx : X (m+1) x) :
    ‖(radialHighRegularizerOfSymbol cap p hp hP hZero).phase (coordinates m x) - coordinates m x‖ ≤
      (2 * ((n : ℝ)+1)⁻¹) * ‖coordinates (m+1) x‖ := by
    let σ (k : Space3) : ℂ := p k
    have hσM : Measurable σ := Complex.continuous_ofReal.measurable.comp hp
    have hσB (k : Space3) : ‖σ k‖ ≤ 1 := by
      rw [show σ k = (p k : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (hP k).1]
      exact (hP k).2
    let z := coordinates m x
    let τ (k : Space3) : ℂ := σ k - 1
    have hτM : Measurable τ := hσM.sub measurable_const
    have hτB (k : Space3) : ‖τ k‖ ≤ 1 := by
      rw [show τ k = ((p k - 1 : ℝ) : ℂ) by simp [τ,σ],
        Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr (hP k).2)]
      linarith [(hP k).1]
    have hFactor : mulPhase hσM hσB z - z =
        mulPhase hτM hτB (z - cutP n z) := by
      funext i
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (mulPhase hσM hσB z i) (z i),mulPhase_ae hσM hσB z i,
        mulPhase_ae hτM hτB (z - cutP n z) i,Lp.coeFn_sub (z i) (cutP n z i),
        mulPhase_ae (cutSymbol_measurable n) (cutSymbol_bound n) z i]
        with k hsub₁ hpz hτz hsub₂ hcut
      change (mulPhase hσM hσB z i - z i) k = _
      change (z i - cutP n z i) k = _ at hsub₂
      change cutP n z i k = _ at hcut
      rw [hsub₁,Pi.sub_apply,hpz,hτz]
      change σ k * (z i) k - (z i) k = τ k * (z i - cutP n z i) k
      rw [hsub₂,Pi.sub_apply,hcut]
      by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
      · simp [σ,τ,cutSymbol,hk,hOne k hk]
      · simp only [τ,cutSymbol,indicator_of_notMem hk,zero_mul,sub_zero]
        ring
    change ‖mulPhase hσM hσB z - z‖ ≤ _
    rw [hFactor]
    calc
      _ ≤ ‖mulPhase hτM hτB‖ * ‖z-cutP n z‖ := (mulPhase hτM hτB).le_opNorm _
      _ ≤ ‖cutP n z-z‖ := by
        rw [norm_sub_rev (cutP n z) z]
        exact mul_le_of_le_one_left (norm_nonneg _) (mulPhase_opNorm hτM hτB)
      _ ≤ _ := radialHighCut_coordinates_tail n m hx

/-- Solve the bounded two-sided tapered equation in the screened
phase at order `q`. Finite upper support identifies its derivatives
at every order with those of the same physical amplitude. -/
theorem radial_tapered_flow_at_order (q : ℕ) {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-T-1) (T+1)))
    (hB : ∀ s ∈ Icc (-T-1) (T+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-T-1) (T+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates (q+1) y) = coordinates q (L s y))
    (S : RadialHighRegularizer) {x : Amp} (hx : X 0 x) :
    ∃ u : ℝ → Amp, u 0 =ᵐ[volume] S.amp x ∧
      (∀ s, SmoothEnergy (u s) ∧ energyCutoff S.cap (u s) = u s) ∧
      ∀ s ∈ Icc (-T) T, ∀ m, HasDerivAt (fun r => coordinates m (u r))
        (coordinates m (S.amp (L s (S.amp (u s))))) s := by
  let Q := screenedHighCut S.cap
  have hQ {y : Amp} (hy : X q y) : Q (coordinates q y) = coordinates q (energyCutoff S.cap y) := by
    change cutP S.cap (freeProjection (coordinates q y)) = _
    rw [freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order hy), cutP_apply S.cap hy]
  let D (s : ℝ) := (Q ∘L S.phase) ∘L B s ∘L (radialHighLift S.cap ∘L S.phase)
  let R := T+1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  let K := ‖Q ∘L S.phase‖ * C * ‖radialHighLift S.cap ∘L S.phase‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hI : Icc (-R) R = Icc (-T-1) (T+1) := by
    rw [show -R = -T-1 by dsimp [R]; ring]
  have hDc (p : Phase) : ContinuousOn (fun s => D s p) (Icc (-R) R) := by
    rw [hI]
    exact (Q ∘L S.phase).continuous.comp_continuousOn (hBc (radialHighLift S.cap (S.phase p)))
  have hDb (s : ℝ) (hs : s ∈ Icc (-R) R) : ‖D s‖ ≤ K := by
    have hs' := hB s (hI ▸ hs)
    calc
      _ ≤ ‖Q ∘L S.phase‖ * (‖B s‖ * ‖radialHighLift S.cap ∘L S.phase‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ K := by dsimp [K]; rw [mul_assoc]; gcongr
  obtain ⟨p,h0,hp⟩ := bounded_phase_ode_signed D hR hK hDc hDb (Q (coordinates q (S.amp x)))
  have hpres (s : ℝ) (hs : s ∈ Icc (-R) R) : Q (p s) = p s := by
    let E (r : ℝ) := Q (p r) - p r
    have hZero (r : ℝ) (hr : r ∈ Icc (-R) R) : HasDerivAt E 0 r := by
      have hD := (Q.hasFDerivAt.comp_hasDerivAt r (hp r hr)).sub (hp r hr)
      exact hD.congr_deriv (sub_eq_zero.mpr (screenedHighCut_idem S.cap _))
    have hEq := const_of_zero_deriv (convex_Icc (-R) R) hZero
      (show (0 : ℝ) ∈ Icc (-R) R from ⟨neg_nonpos.mpr hR,hR⟩) hs
    have hInit : E 0 = 0 := by
      dsimp [E]
      rw [h0,screenedHighCut_idem,sub_self]
    exact sub_eq_zero.mp (hEq.trans hInit)
  choose y hy he using fun s => freeSpace_realize_order q (freeProjection_mem (p s))
  let f (s : ℝ) := energyCutoff S.cap (y s)
  have hSmooth (s : ℝ) : SmoothEnergy (f s) := radial_energyCutoff_smooth (lower_X (Nat.zero_le _) (hy s)).1 S.cap
  have hCut (s : ℝ) : energyCutoff S.cap (f s) = f s := energyCutoff_idem S.cap (y s)
  have hRep (s : ℝ) (hs : s ∈ Icc (-R) R) : coordinates q (f s) = p s := by
    rw [← cutP_apply S.cap (hy s),he s]
    exact hpres s hs
  have hF₀ : f 0 =ᵐ[volume] S.amp x := by
    obtain ⟨hS,hCutX⟩ := S.supported hx
    have hEq : coordinates q (f 0) = coordinates q (S.amp x) := by
      rw [hRep 0 ⟨neg_nonpos.mpr hR,hR⟩,h0,hQ (hS q),hCutX]
    exact SmallBranch.ae_eq_of_coordinates_eq (hSmooth 0 q) (hS q) hEq
  refine ⟨f,hF₀,fun s => ⟨hSmooth s,hCut s⟩,fun s hs m => ?_⟩
  have hS : s ∈ Ioo (-R) R := ⟨by dsimp [R]; linarith [hs.1],by dsimp [R]; linarith [hs.2]⟩
  have hs' := Ioo_subset_Icc_self hS
  have hIn := S.supported (hSmooth s 0)
  have hLₛ := hL s (hI ▸ hs') _ hIn.1
  let v := S.amp (L s (S.amp (f s)))
  have hV := S.supported (hLₛ.1 0)
  have heₛ : D s (p s) = coordinates q v := by
    change Q (S.phase (B s (radialHighLift S.cap (S.phase (p s))))) = _
    rw [← hRep s hs',S.read (hSmooth s q),radialHighLift_coordinates S.cap q (hIn.1 q),
      hIn.2,hLₛ.2,S.read (hLₛ.1 q),hQ (hV.1 q),hV.2]
  let E (n : ℕ) := HasDerivAt (fun r => coordinates n (f r)) (coordinates n v) s
  have hBase : E q := by
    have h := hp s hs'
    rw [heₛ] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hS) fun r hr => hRep r (Ioo_subset_Icc_self hr))
  have hUp (n : ℕ) (h : E n) : E (n+1) := by
    have h' := (radialHighLift S.cap).hasFDerivAt.comp_hasDerivAt s h
    rw [radialHighLift_coordinates S.cap n (hV.1 n),hV.2] at h'
    apply h'.congr_of_eventuallyEq
    exact .of_forall fun r => by
      rw [Function.comp_apply,radialHighLift_coordinates S.cap n (hSmooth r n),hCut r]
  have hDown (n : ℕ) (h : E (n+1)) : E n := by
    have h' := scaleBase.hasFDerivAt.comp_hasDerivAt s h
    rw [← coordinates_lower (hV.1 (n+1))] at h'
    exact h'.congr_of_eventuallyEq (.of_forall fun r => coordinates_lower (hSmooth r (n+1)))
  have hAbove (j : ℕ) : E (q+j) := by
    induction j with
    | zero => exact hBase
    | succ j ih => exact hUp _ ih
  have hBelow (j : ℕ) : E (m+j) → E m := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun h => ih (hDown _ h)
  exact hBelow q (by rw [Nat.add_comm m q]; exact hAbove m)

/-- Order-zero version of the screened tapered equation. -/
theorem radial_tapered_flow {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-T-1) (T+1)))
    (hB : ∀ s ∈ Icc (-T-1) (T+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-T-1) (T+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 1 y) = coordinates 0 (L s y))
    (S : RadialHighRegularizer) {x : Amp} (hx : X 0 x) :
    ∃ u : ℝ → Amp, u 0 =ᵐ[volume] S.amp x ∧
      (∀ s, SmoothEnergy (u s) ∧ energyCutoff S.cap (u s) = u s) ∧
      ∀ s ∈ Icc (-T) T, ∀ m, HasDerivAt (fun r => coordinates m (u r))
        (coordinates m (S.amp (L s (S.amp (u s))))) s :=
  radial_tapered_flow_at_order 0 B hT hC hBc hB hL S hx

end QG.Scalar.Geometry.Dirichlet
