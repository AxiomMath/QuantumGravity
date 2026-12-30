import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceReading
import QG.Scalar.Geometry.ForwardRates.ForwardOriginalSlab
import QG.Scalar.Geometry.ForwardRates.ForwardScalarWeakDerivative
import QG.Scalar.Geometry.ForwardRates.ForwardTensorWeakDerivative
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedInversePairing

/-! Identify the installed flow's entrance reading with its selected ADM
generator, and apply it to the two prior quadratures. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private scalarConfigurationRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
open private scalarMomentumRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime
open private tensorRows from QG.Scalar.Geometry.Radial.Regularity.RadialEntranceProjectedRate

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def slabNativeRow (f : ℝ → Amp) (solve : Solver) (t : ℝ)
    (c : Component) (q : Option Axis) : Function3 :=
  match c with
  | .inr _ => forwardScalarNativeRate f solve q t
  | .inl (i,j) => match q with
    | none => units.kappa • forwardTensorMomentumRate f solve t i j
    | some k => forwardTensorNativeGradient f solve t i j k

private theorem slabNativeRow_eq_affine (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (z : ℝ) {f : ℝ → Amp} (h : f t =ᵐ[volume] A.y t + z • w)
    (hSolve : A.solve t (f t) = A.solve t (A.y t + z • w)) (c : Component) (q : Option Axis) :
    slabNativeRow f A.solve t c q = radialAffineRow A t w c q z := by
  have hData := data_congr h
  funext x
  cases c with
  | inr a =>
    cases q with
    | none => simp only [slabNativeRow,forwardScalarNativeRate,radialAffineRow,
        radialAffineScalarRate,radialAffineGenerator,scalarMomentumRate,hData,hSolve]
    | some k =>
      have hPhi : scalarConfigurationRate f A.solve t =
          fun x => (radialAffineGenerator A t w z x).phi := by
        funext y
        simp only [scalarConfigurationRate,radialAffineGenerator,hData,hSolve]
      change partialD (scalarConfigurationRate f A.solve t) k x =
        partialD (fun y => (radialAffineGenerator A t w z y).phi) k x
      rw [hPhi]
  | inl a =>
    obtain ⟨i,j⟩ := a
    cases q with
    | none =>
      simp only [slabNativeRow,radialAffineRow,forwardTensorMomentumRate,radialAffineGenerator,
        hData,hSolve,Pi.smul_apply,smul_eq_mul]
    | some k =>
      simp only [slabNativeRow,radialAffineRow,forwardTensorNativeGradient,radialAffineGenerator,hData,hSolve]

private theorem radial_slab_rows_tested_at_entrance
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {t C d : ℝ} (ht : K ∈ 𝓝 t) {y f : ℝ → Amp} {solve : Solver}
    (hSlab : slab I y d f solve) (hRates : ForwardSlabRateBounds K f solve C)
    (N : Component → Option Axis → RadialLinearL2)
    (hN : ∀ c q, (N c q : Function3) =ᵐ[volume] slabNativeRow f solve t c q)
    (i : RadialEnergySlot 0) (W : RadialLinearL2 →L[ℝ] ℝ) :
    HasDerivAt (fun r => W (radialRawProfileCLM i (coordinates 0 (f r))))
      (W (radialEntranceProjectedRow N i.1.2 i.2)) t := by
  nth_rw 1 [forward_zero_slot_cases i]
  rcases i with ⟨⟨n,c⟩,q⟩
  rcases c with ⟨i,j⟩ | u
  · let U (s : ℝ) := tensorRows fun kl => radialRawProfileCLM
      (forwardZeroSlot (tt kl.1 kl.2) q) (coordinates 0 (f s))
    let L : TensorL2 →L[ℝ] ℝ := W ∘L
      PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Axis × Axis => RadialLinearL2) (i,j)
    change HasDerivAt (fun s => L (U s))
      (L (spatialTT.starProjection (tensorRows fun kl => N (tt kl.1 kl.2) q))) t
    have hU (s : ℝ) (hs : s ∈ K) (k l : Axis) :
        (U s (k,l) : Function3) =ᵐ[volume]
          rawRadialProfile (f s) (forwardZeroSlot (tt k l) q) :=
      radial_raw_profile_clm_ae ((hSlab.2 s (hKI hs)).1.1) _
    let htK := mem_of_mem_nhds ht
    cases q with
    | none =>
      have hRep (s : ℝ) (hs : s ∈ K) (i j : Axis) :
          (U s (i,j) : Function3) =ᵐ[volume] velocity (f s) (tt i j) := by
        simpa only [rawRadialProfile,forwardZeroSlot,List.ofFn_zero,spatialDerivative,List.foldr_nil] using
          hU s hs i j
      let M := spatialTensorL2 (fun x => Matrix.of fun i j => forwardTensorMomentumRate f solve t i j x)
        (fun i j => (hRates.tensorMomentum t htK i j).1)
      have hM : tensorRows (fun kl => N (tt kl.1 kl.2) none) = units.kappa • M := by
        ext ⟨k,l⟩ : 1
        apply Lp.ext
        refine (hN (tt k l) none).trans ?_
        have hEq := ((spatialTensorL2_ae
          (fun i j => (hRates.tensorMomentum t htK i j).1) k l).const_smul units.kappa).symm.trans
          (Lp.coeFn_smul units.kappa (M (k,l))).symm
        exact hEq
      rw [hM,map_smul]
      exact radial_forward_slab_tensor_momentum_tested_derivative hI hK hc hKI ht
        hSlab hRates.nonnegative hRates.tensorMomentum U hRep L
    | some k =>
      have hRep (s : ℝ) (hs : s ∈ K) (i j : Axis) :
          (U s (i,j) : Function3) =ᵐ[volume] partialD (position (f s) (tt i j)) k := by
        simpa only [rawRadialProfile,forwardZeroSlot,List.ofFn_zero,List.nil_append,
          spatialDerivative,List.foldr_cons,List.foldr_nil] using hU s hs i j
      let M := spatialTensorL2 (fun x => Matrix.of fun i j => forwardTensorNativeGradient f solve t i j k x)
        (fun i j => (hRates.tensorNativeGradient t htK i j k).1)
      have hM : tensorRows (fun kl => N (tt kl.1 kl.2) (some k)) = M := by
        ext ⟨i,j⟩ : 1
        exact Lp.ext ((hN (tt i j) (some k)).trans
          (spatialTensorL2_ae (fun i j => (hRates.tensorNativeGradient t htK i j k).1) i j).symm)
      rw [hM]
      exact radial_forward_slab_tensor_native_gradient_tested_derivative hI hK hc hKI ht hSlab k
        hRates.nonnegative (fun s hs i j => hRates.tensorNativeGradient s hs i j k) U hRep L
  · cases u
    obtain ⟨U,hU,h⟩ := radial_forward_scalar_tested_deriv hI hK hc hKI ht hSlab hRates q
    have he : N sc q = U := Lp.ext ((hN sc q).trans hU.symm)
    change HasDerivAt (fun r => W (radialRawProfileCLM (forwardZeroSlot sc q) (coordinates 0 (f r))))
      (W (N sc q)) t
    rw [he]
    exact h W

/-- The differentiated entrance velocity against every Schwartz label is
the reading of the same uncut, screened ADM generator. -/
theorem radial_installed_entrance_reading
    (A : Canonical.BH.Continuation g J) (t : ℝ) {w : Amp} (hw : SmoothEnergy w) (v : Label) :
    HasDerivAt (fun z : ℝ => deriv (fun r : ℝ =>
      ell units (amplitude 1 v) (A.flow t r (A.y t + z • w))) t)
      (ell units (amplitude 1 v) (radialSignedGenerator A t w)) 0 := by
  apply radial_entrance_reading_of_tested_rows A t hw _ v
  let K := Icc (t-1) (t+1)
  have hK : IsCompact K := isCompact_Icc
  have ht : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have htK := mem_of_mem_nhds ht
  obtain ⟨I,hI,_,hKI,_,_,_,d,_,ε,hε,hεd,⟨S,hChart⟩,hSolve,hCongr,hMove⟩ := A.moves K hK
  obtain ⟨B,hB,hBound⟩ := continuation_compact_xNorm_bound A hK 6
  have hSmall : ∀ᶠ z : ℝ in 𝓝 0, |z| * xNorm 6 w < ε :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 w < ε by simpa using hε))
  obtain ⟨hNative,_⟩ := radial_entrance_canonical_rows_hasDerivAt A t w hw
  filter_upwards [hSmall,hNative] with z hz hNz
  let a := A.y t + z • w
  let f := fun r => A.flow t r a
  have hNear : admissible (A.y t) ε a := by
    refine ⟨fun m => x_add ((A.lift t).2.1 m) (x_smul z (hw m)),?_⟩
    dsimp only [a]
    rw [add_comm,add_sub_cancel_right,xNorm_smul z (hw 6)]
    exact hz
  obtain ⟨hStart,hSlab⟩ := (hMove t htK).2.2.2.1 a hNear
  have hStationary (s : ℝ) (hs : s ∈ K) :
      Canonical.BH.onBranch (A.y s) (A.solve s (A.y s)) 6 d S (A.solve s) := by
    rw [hSolve s (hKI hs)]
    exact hChart s (hKI hs)
  have hNF (s : ℝ) (hs : s ∈ K) : xNorm 6 (f s) ≤ B+d := by
    have hf := (hSlab.2 s (hKI hs)).1
    have hy := (A.lift s).2.1
    calc
      xNorm 6 (f s) = xNorm 6 ((f s - A.y s) + A.y s) := by rw [sub_add_cancel]
      _ ≤ xNorm 6 (f s - A.y s) + xNorm 6 (A.y s) :=
        xNorm_add_le (x_sub (hf.1 6) (hy 6)) (hy 6)
      _ ≤ B+d := (add_le_add hf.2.le (hBound s hs)).trans_eq (add_comm _ _)
  obtain ⟨C,hRates⟩ := radial_forward_original_slab_rate_bounds hK (convex_Icc _ _) hKI
    hSlab hStationary (B := B+d) (by linarith [hεd]) hNF
  have he : A.solve t (f t) = A.solve t a := hCongr t (hKI htK) _ _
    (hSlab.2 t (hKI htK)).1 ⟨hNear.1,hNear.2.trans_le hεd⟩ hStart
  refine radial_slab_rows_tested_at_entrance hI hK (convex_Icc _ _) hKI ht hSlab hRates
    (radialEntranceNativeL2Row A t w z) ?_
  intro c q
  rw [radialEntranceNativeL2Row,dite_eq_left (hNz c q),
    slabNativeRow_eq_affine A t w z hStart he c q]
  exact (hNz c q).coeFn_toLp

/-- The original transported prior has both inverse quadratures with
common compact-date prices, given the fixed-date forward identification
on the same signed paths. -/
theorem compact_inverse_prior_of_forward_phase_derivative
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ} (hK : IsCompact K)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (hCover : ∀ a ∈ K, |a-p.date| ≤ T)
    (hForward : ∀ a ∈ K, ∀ b, Annular b → ∃ m : ℕ,
      HasDerivAt (fun z => coordinates m (A.flow a p.date (ray (A.y a) b z)))
        (coordinates m (toEnergy units (radialSelectedAnnularPath A a hT hTH b (p.date-a)))) 0) :
    (∀ a ∈ K, ∀ j : Fin (p.count n),
      Amplitude ((A.tangent a p.date).inverse (p.e j)) ∧
      Amplitude ((A.tangent a p.date).inverse (Complex.I • p.e j)) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j)))) ∧
    ∀ m, ∃ E ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E) ∧
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤
          C * xNorm m (toEnergy units (p.e j)) ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤
          C * xNorm m (toEnergy units (Complex.I • p.e j))) :=
  compact_inverse_prior_of_selected_signed_paths A p n hK hT hTH hCover
    (fun a _ _ hw v => radial_installed_entrance_reading A a hw v) hForward

end QG.Scalar.Geometry.Dirichlet
