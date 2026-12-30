import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHardSymmetry

/-! Exterior spin events commute with both strong limits of the original colour. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering QG.Canonical.BodyPlacement
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private impulseOutside_event_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection

variable {X : Type} [MeasurableSpace X] {c : Constants} {x : Realized c}

private theorem colour_hardContact (A : SpinShellObservable X) {V : Set Space3}
    (hV : MeasurableSet V) (hA : A.ignoresActive V)
    (hJoin : ∀ (n : ℕ) (a : Removal.Modes 1) (x : Removal.Modes n), a.1 0 ∈ V →
      A.value (Removal.join a x).1 (Removal.join a x).2 = A.value x.1 x.2)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0)
    {D : Set X} (hD : MeasurableSet D) (b : Space3) (u v : x.H.E) :
    let S := housingSectors x
    let P := (A.spectral S).P D
    let L := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
    let R := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b)
    let W := countMiddleTranslate S c.hbar
      (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F) b
    ⟪L u, W (R (P v))⟫_ℂ = ⟪L (P u), W (R v)⟫_ℂ := by
  intro S P L R W
  let M := relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F
  have hL (z : x.H.E) : L (P z) = P (L z) := DFunLike.congr_fun
    (colour_countAnnihilation_spin_event S A hJoin n (relativeEntry_countProbe_memLp hf b)
      (relativeEntry_countProbe_band_support hfV b) hD) z
  have hR (z : x.H.E) : R (P z) = P (R z) := DFunLike.congr_fun
    (colour_countAnnihilation_spin_event S A hJoin m (relativeEntry_countProbe_memLp hg b)
      (relativeEntry_countProbe_band_support hgV b) hD) z
  have hM (z : x.H.E) : M (P z) = P (M z) := DFunLike.congr_fun
    (colour_countMiddle_spin_event (x := x) hV A hA hD e he ho hs cap j F) z
  have hS (a : Space3) (z : x.H.E) : P (countSpatial S c.hbar a z) = countSpatial S c.hbar a (P z) :=
    colour_spin_diagonal S A hD (unitaryOp (countSpatial S c.hbar a))
      (fun k z => countSpatial_wave S c.quantum.ne' a k z) z
  have hW (z : x.H.E) : W (P z) = P (W z) := by
    change countSpatial S c.hbar b (M (countSpatial S c.hbar (-b) (P z))) =
      P (countSpatial S c.hbar b (M (countSpatial S c.hbar (-b) z)))
    rw [← hS, hM, hS]
  have hSelf : P.adjoint = P := (A.spectral S).symm _ hD
  rw [hR, hW, hL, ← ContinuousLinearMap.adjoint_inner_left, hSelf]

private theorem colour_rawShell_hardEvent {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op x.H)
    (hU : ∀ u v, ⟪u,U v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I (housingSectors x) cap F D u v)
    {V : Set Space3} (hV : MeasurableSet V)
    (hSub : wickVertexDyadic_annulus s ℓ ⊆ V)
    (A : SpinShellObservable X) (hA : A.ignoresActive V)
    (hJoin : ∀ (n : ℕ) (a : Removal.Modes 1) (x : Removal.Modes n), a.1 0 ∈ V →
      A.value (Removal.join a x).1 (Removal.join a x).2 = A.value x.1 x.2)
    {B : Set X} (hB : MeasurableSet B) :
    let P := (A.spectral (housingSectors x)).P B
    U.comp P = P.comp U := by
  intro P
  let S := housingSectors x
  let Q := (S.fock c.hbar).energy.P (Iic D)
  let τ := WickVertexShellIndex I
  let d (t : τ) (j : Fin 3) := (t.1 j).val.1
  let i (t : τ) (j : Fin 3) := (t.1 j).val.2
  let l (t : τ) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
  have hQP (v : x.H.E) : Q (P v) = P (Q v) := by
    symm
    apply colour_spin_diagonal S A hB Q (f := fun _ k => if (freeTotal c.hbar k).1 ≤ D then 1 else 0)
    intro n z
    filter_upwards [(ShellObservable.charge c.hbar).spectral_event S
      (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n z] with k hk
    change S.wave n (Q z) k = if (freeTotal c.hbar k).1 ≤ D then S.wave n z k else 0 at hk
    rw [hk]
    split <;> simp
  have hContact (t : τ) (n : Fin 9 → ℕ) (m : ℕ) (u v : x.H.E) :
      wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u (P v) =
        wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (P u) v := by
    let e := wickVertexCubeModes C (l t n)
    have hCube (j : Fin 3) : wickVertexHalfOpenCube ((2 : ℝ)^(l t n j).ring * (1 / (N : ℝ)))
        (l t n j).cell.val ⊆ V := by
      obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
      exact (wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
        hs (d t j) (i t j) hk hk').trans hSub
    have hMode (j : Fin 3) : ∀ᵐ k ∂volume, k ∉ V → C.mode (l t n j) k = 0 :=
      ae_of_all _ fun _ h => wickVertexCubeMode_zero_off C (l t n j) (fun hk => h (hCube j hk))
    have he (i : Fin (wickVertexCubeDimension (l t n))) : ∀ᵐ k ∂volume, k ∉ V → e i k = 0 := by
      obtain ⟨j,rfl⟩ := wickVertexCubeSlot_surjective (l t n) i
      simpa only [e, wickVertexCubeModes_slot] using hMode j
    unfold wickVertexDyadic_shellContact
    apply congrArg ((Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t n * ·)
    unfold wickVertexCubeTranslatedForm
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun b => colour_hardContact (x := x) A hV hA hJoin e
      (fun _ => C.amplitude _) (wickVertexCubeModes_pair C (l t n)) he cap
      (wickVertexCubeSlot (l t n) 1) F (m+1) m (C.amplitude (l t n 0)) (C.amplitude (l t n 2))
      (hMode 0) (hMode 2) hB b u v
  have hSelf : P.adjoint = P := (A.spectral S).symm _ hB
  ext v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, U (P v)⟫_ℂ = ⟪u, P (U v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left P (U v) u, hSelf, hU, hU]
  unfold wickVertexDyadic_windowForm
  change (∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q u) (Q (P v))) =
    ∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q (P u)) (Q v)
  rw [hQP u, hQP v]
  exact Finset.sum_congr rfl fun t _ => tsum_congr fun n => tsum_congr fun m =>
    hContact t n m (Q u) (Q v)

local instance colourHardRat {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- An orthogonally invariant species event which ignores every interacting leg commutes
with the signed colour on the unmodified physical carrier. -/
theorem sharp_inner_colour_exterior_event_of_limits {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op x.H) (W : Fin 2 → ℕ → ℝ → Unitary x.H x.H)
    (V : Fin 2 → ℝ → Unitary x.H x.H)
    {B : Set Space3} (hB : MeasurableSet B)
    (hAnn : ∀ j, wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j))
      (wickVertexDyadicStageLength (w.J j)) ⊆ B)
    (A : SpinShellObservable X) (hA : A.ignoresActive B) (hOrth : colourOrthogonalSpecies A)
    (hJoin : ∀ (n : ℕ) (a : Removal.Modes 1) (x : Removal.Modes n), a.1 0 ∈ B →
      A.value (Removal.join a x).1 (Removal.join a x).2 = A.value x.1 x.2)
    {D : Set X} (hD : MeasurableSet D) :
    let S := housingSectors x
    let r (j : ℕ) := (2 : ℝ)^(w.d+j)
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
    let d (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n u v, ⟪u,U i j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (d j) u v) →
    (∀ i M (t : ℝ) (v : x.H.E),
      let T (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
      Tendsto (fun j => NormedSpace.exp (((t : ℂ)*Complex.I) • T j) v) atTop (𝓝 (W i M t v))) →
    (∀ i (v : x.H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) v) (fun t => V i t v) atTop) →
    let P := (A.spectral S).P D
    ∀ i t v, P (V i t v) = V i t (P v) := by
  intro S r ℓ d hU hW hV P i t v
  have hGen (j n : ℕ) : P.comp (wickVertexDyadic_projectedShell S c.hbar
      (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)) =
      (wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
        (U i j n + (U i j n).adjoint)).comp P := by
    have hr : 0 < r n := by change 0 < (2 : ℝ)^(w.d+n); positivity
    have hℓ : 1 ≤ ℓ n := by
      change 1 ≤ wickVertexDyadicStageLength (w.J n)
      unfold wickVertexDyadicStageLength
      have hLog : 0 ≤ Real.log (w.J n) := Real.log_nonneg (by linarith [(w.stage n).1])
      linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log (w.J n) by linarith)]
    have hRaw : (U i j n).comp P = P.comp (U i j n) :=
      colour_rawShell_hardEvent (x := x) C R ρ hr hℓ (w.I n) (w.meets n) _ _ _ (U i j n)
        (hU i j n) hB (hAnn n) A hA hJoin hD
    have hSelf : P.adjoint = P := (A.spectral S).symm _ hD
    have hAdj : (U i j n).adjoint.comp P = P.comp (U i j n).adjoint := by
      simpa only [ContinuousLinearMap.adjoint_comp, hSelf] using
        (congrArg ContinuousLinearMap.adjoint hRaw).symm
    exact (colour_projectedShell_spin_event S A hOrth _ _ _ hD _ (by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hRaw, hAdj])).symm
  have hFin (M : ℕ) (s : ℝ) (u : x.H.E) : P (W i M s u) = W i M s (P u) := by
    apply tendsto_nhds_unique ((P.continuous.tendsto _).comp (hW i M s u))
    refine (hW i M s (P u)).congr fun j => ?_
    let G := fun n => wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
      (U i j n + (U i j n).adjoint)
    have hc : Commute P (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, G n) :=
      Commute.sum_right _ _ _ (fun n _ => hGen j n)
    exact (DFunLike.congr_fun ((hc.smul_right ((s : ℂ)*Complex.I)).exp_right.eq) u).symm
  have hL := (hV i v).tendsto_at t
  have hR := (hV i (P v)).tendsto_at t
  exact tendsto_nhds_unique ((P.continuous.tendsto _).comp hL)
    (hR.congr fun M => (hFin M (-t/c.hbar) v).symm)

end QG.Scalar.Dynamics.Radiation
