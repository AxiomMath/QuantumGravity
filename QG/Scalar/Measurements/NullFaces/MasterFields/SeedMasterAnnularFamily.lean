import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPhysical
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedInterior
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphError
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphSum
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveHigh

/-! Finite harmonic initial data on one tilted graph inside the diamond. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped Matrix Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint}

/-- The single-channel potentials, used for the odd and the two low sectors. -/
def seedMasterSinglePotential (P : SeedDiamondRawInputs e z τ b) (positive : Bool)
    (j : ModeIndex) (p : QuotientPoint) : ℝ :=
  if j.type = .odd then -(angular j*P.fields.k p-3*(P.fields.k p-monopoleD P p))/p.2^2
  else if positive = false then -angular j/p.2^2
  else if j.degree = 0 then seedMonopolePotential P p
  else seedMasterPolarPotential P 2 p 1 1

private theorem annularPotential_smooth (A : SeedMasterAnnularChart P hχ hz positive s O)
    (j : ModeIndex) : ContDiffOn ℝ ∞ (seedMasterSinglePotential P positive j) O := by
  obtain ⟨_,ho,hv⟩ := seedMasterMixedOdd P hχ hz (angular j)
  unfold seedMasterSinglePotential
  by_cases hj : j.type = .odd
  · simpa only [hj,ite_true] using ho.mono A.patch
  simp only [hj,ite_false]
  cases positive
  · exact hv.mono A.patch
  · obtain ⟨L,hL⟩ := A.curved rfl
    obtain ⟨h₀,h₁⟩ := seedMasterMixedLow L hχ hz
    by_cases hd : j.degree = 0
    · simpa only [hd,ite_true,Bool.true_eq_false,ite_false] using h₀.mono hL
    · simpa only [hd,Bool.true_eq_false,ite_false] using h₁.mono hL

/-- The equations hold on neighborhoods of the graph. The global extensions
have finite angular and compact spacetime support. -/
structure SeedMasterAnnularModes (P : SeedDiamondRawInputs e z τ b) (positive : Bool)
    (s : ℝ) (O : Set QuotientPoint) (Y : ModeIndex → QuotientPoint → ℝ) : Prop where
  finite : (Function.support Y).Finite
  regular : ∀ j, ContDiff ℝ ∞ (Y j) ∧ HasCompactSupport (Y j) ∧ tsupport (Y j) ⊆ O
  single : ∀ j, j.type = .odd ∨ j.degree < 2 → ∀ r ∈ Ioo 0 P.rim,
    ∀ᶠ p in 𝓝 (s*(P.rim-r),r), 2*radialSliceDeriv (angularSliceDeriv (Y j)) p =
      radialSliceDeriv (fun q => monopoleD P q*radialSliceDeriv (Y j) q) p +
        seedMasterSinglePotential P positive j p * Y j p
  pair : ∀ {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
    let W (p : QuotientPoint) : Duo := fun i => Y (seedMasterHighPair hl m i) p
    let a := (l:ℝ)*(l+1)
    ∀ r ∈ Ioo 0 P.rim, ∀ᶠ p in 𝓝 (s*(P.rim-r),r),
      (2:ℝ) • (radialSliceDeriv (angularSliceDeriv W) p +
        seedMasterPolarConnection P a p *ᵥ radialSliceDeriv W p) =
        radialSliceDeriv (fun q => monopoleD P q • radialSliceDeriv W q) p +
          seedMasterPolarPotential P a p *ᵥ W p

private structure AnnularColumn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s R : ℝ) (O : Set QuotientPoint) (f : ℝ → E) (W : QuotientPoint → E) : Prop where
  smooth : ContDiff ℝ ∞ W
  compact : HasCompactSupport W
  support : tsupport W ⊆ O
  zero : f = 0 → W = 0
  jets : ∀ r, let p : QuotientPoint := (s*(R-r),r)
    W p = f r ∧ radialSliceDeriv W p = deriv f r ∧ angularSliceDeriv W p = 0 ∧
      (f =ᶠ[𝓝 r] 0 → W =ᶠ[𝓝 p] 0)

private theorem annularColumn_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} : AnnularColumn (E := E) s R O 0 0 := by
  refine ⟨contDiff_const,HasCompactSupport.zero,by simp,fun _ => rfl,?_⟩
  intro r p
  exact ⟨rfl,(deriv_const _ _).trans (deriv_const _ _).symm,deriv_const _ _,
    fun _ => EventuallyEq.rfl⟩

private theorem annularColumn_single (A : SeedMasterAnnularChart P hχ hz positive s O)
    (j : ModeIndex) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hS : tsupport f ⊆ Ioo 0 P.rim) :
    ∃ W : QuotientPoint → ℝ, AnnularColumn s P.rim O f W ∧
      ∀ r ∈ Ioo 0 P.rim, ∀ᶠ p in 𝓝 (s*(P.rim-r),r),
        2*radialSliceDeriv (angularSliceDeriv W) p =
          radialSliceDeriv (fun q => monopoleD P q*radialSliceDeriv W q) p +
            seedMasterSinglePotential P positive j p * W p := by
  by_cases h : f = 0
  · subst f
    refine ⟨0,annularColumn_zero,fun _ _ => Eventually.of_forall fun p => ?_⟩
    simp [radialSliceDeriv,angularSliceDeriv]
  have hd := (seedMasterMixedOdd P hχ hz (angular j)).1
  obtain ⟨W,hW,hC,hO,hEq,hJ⟩ :=
    seedMasterAnnularScalar A.isOpen (hd.mono A.patch) (annularPotential_smooth A j)
      A.slope A.graph f hf hS
  exact ⟨W,⟨hW,hC,hO,fun hh => (h hh).elim,hJ⟩,hEq⟩

private theorem annularColumn_pair (A : SeedMasterAnnularChart P hχ hz positive s O)
    {a : ℝ} (ha : 6 ≤ a) (f : ℝ → Duo) (hf : ContDiff ℝ ∞ f)
    (hS : tsupport f ⊆ Ioo 0 P.rim) :
    ∃ W : QuotientPoint → Duo, AnnularColumn s P.rim O f W ∧
      ∀ r ∈ Ioo 0 P.rim, ∀ᶠ p in 𝓝 (s*(P.rim-r),r),
        (2:ℝ) • (radialSliceDeriv (angularSliceDeriv W) p +
          seedMasterPolarConnection P a p *ᵥ radialSliceDeriv W p) =
          radialSliceDeriv (fun q => monopoleD P q • radialSliceDeriv W q) p +
            seedMasterPolarPotential P a p *ᵥ W p := by
  by_cases h : f = 0
  · subst f
    refine ⟨0,annularColumn_zero,fun _ _ => Eventually.of_forall fun p => ?_⟩
    simp [radialSliceDeriv,angularSliceDeriv]
  obtain ⟨W,hW,hC,hO,hEq,hJ⟩ :=
    seedMasterAnnularPolar P hχ hz ha A.isOpen A.patch A.slope A.graph f hf hS
  exact ⟨W,⟨hW,hC,hO,fun hh => (h hh).elim,hJ⟩,hEq⟩

open private seedMaster_orbitSliceR seedMaster_orbitSliceU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

private theorem annularColumn_projection {R : ℝ} {f : ℝ → Duo} {W : QuotientPoint → Duo}
    (hW : AnnularColumn s R O f W) (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    let Y (p : QuotientPoint) := W p i
    (ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧ tsupport Y ⊆ O) ∧
      ∀ r, let p : QuotientPoint := (s*(R-r),r)
        Y p = f r i ∧ radialSliceDeriv Y p = deriv (fun z => f z i) r ∧
          angularSliceDeriv Y p = 0 ∧ (f =ᶠ[𝓝 r] 0 → Y =ᶠ[𝓝 p] 0) := by
  intro Y
  have hi : tsupport Y ⊆ tsupport W :=
    tsupport_comp_subset (g := fun w : Duo => w i) rfl W
  have hC : IsCompact (tsupport W) := hW.compact
  refine ⟨⟨contDiff_pi.mp hW.smooth i,hC.of_isClosed_subset (isClosed_tsupport _) hi,
    hi.trans hW.support⟩,?_⟩
  intro r p
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hW.jets r
  have hD := hW.smooth.differentiable (by simp) p
  have hr := hasDerivAt_pi.mp (seedMaster_orbitSliceR hD) i
  have hu := hasDerivAt_pi.mp (seedMaster_orbitSliceU hD) i
  have hfi := hasDerivAt_pi.mp (hf.differentiable (by simp) r).hasDerivAt i
  exact ⟨congrFun h₀ i,hr.deriv.trans ((congrFun h₁ i).trans hfi.deriv.symm),
    hu.deriv.trans (congrFun h₂ i),fun h => (h₃ h).mono fun _ hq => congrFun hq i⟩

private theorem annularPair_support {R : ℝ} {f : ℝ → Duo}
    (h : ∀ i, tsupport (fun r => f r i) ⊆ Ioo 0 R) :
    tsupport f ⊆ Ioo 0 R := by
  have hSub : tsupport f ⊆ ⋃ i, tsupport (fun r => f r i) := by
    refine closure_minimal (fun r hr => ?_) (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
    by_contra hout
    apply hr
    ext i
    exact image_eq_zero_of_notMem_tsupport
      (f := fun z => f z i) (fun hi => hout (mem_iUnion.mpr ⟨i,hi⟩))
  exact hSub.trans (iUnion_subset h)

/-- At every admissible slope solve all the modes together. A high scalar and
its tensor partner use the same vector solution, including when just one
datum is nonzero. The fields vanish locally wherever all the data do. -/
theorem seedMaster_annularModes (A : SeedMasterAnnularChart P hχ hz positive s O)
    (f : ModeIndex → ℝ → ℝ) (hFin : (Function.support f).Finite)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hS : ∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) :
    ∃ Y : ModeIndex → QuotientPoint → ℝ, SeedMasterAnnularModes P positive s O Y ∧
      seedMasterGraphTrace s P.rim Y f ∧
      ∀ r, (∀ j, f j =ᶠ[𝓝 r] 0) → ∀ j, Y j =ᶠ[𝓝 (s*(P.rim-r),r)] 0 := by
  classical
  choose U hU hOne using fun j => annularColumn_single A j (f j) (hf j) (hS j)
  let g (l : ℕ) (hl : 2 ≤ l) (m : Fin (2*l+1)) (r : ℝ) : Duo :=
    fun i => f (seedMasterHighPair hl m i) r
  have hg (l : ℕ) (hl : 2 ≤ l) (m : Fin (2*l+1)) : ContDiff ℝ ∞ (g l hl m) :=
    contDiff_pi.mpr fun i => hf (seedMasterHighPair hl m i)
  have hTwo (l : ℕ) (hl : 2 ≤ l) (m : Fin (2*l+1)) :=
    annularColumn_pair A (seedMasterEven_angular_ge (j := seedMasterHighPair hl m 0) hl)
      (g l hl m) (hg l hl m) (annularPair_support fun i => hS (seedMasterHighPair hl m i))
  choose W hW hPair using hTwo
  let Y (j : ModeIndex) : QuotientPoint → ℝ :=
    if h : j.type = .odd ∨ j.degree < 2 then U j
    else fun p => W j.degree (le_of_not_gt (not_or.mp h).2) j.component p
      (if j.type = .polar then 0 else 1)
  have hY₁ (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) : Y j = U j :=
    dite_eq_left hj
  have hY₂ (l : ℕ) (hl : 2 ≤ l) (m : Fin (2*l+1)) (i : Fin 2) :
      Y (seedMasterHighPair hl m i) = fun p => W l hl m p i := by
    have hn : ¬ l ≤ 1 := by omega
    fin_cases i <;> simp [Y,seedMasterHighPair,hn]
  let Good (j : ModeIndex) : Prop :=
    (ContDiff ℝ ∞ (Y j) ∧ HasCompactSupport (Y j) ∧ tsupport (Y j) ⊆ O) ∧
    (f j = 0 → f (seedMasterMate j) = 0 → Y j = 0) ∧
    ∀ r, let p : QuotientPoint := (s*(P.rim-r),r)
      Y j p = f j r ∧ radialSliceDeriv (Y j) p = deriv (f j) r ∧
        angularSliceDeriv (Y j) p = 0 ∧ ((∀ k, f k =ᶠ[𝓝 r] 0) → Y j =ᶠ[𝓝 p] 0)
  have hSingle (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) : Good j := by
    dsimp only [Good]
    rw [hY₁ j hj]
    refine ⟨⟨(hU j).smooth,(hU j).compact,(hU j).support⟩,fun h _ => (hU j).zero h,?_⟩
    intro r
    obtain ⟨hv,hr,hu,hz⟩ := (hU j).jets r
    exact ⟨hv,hr,hu,fun h => hz (h j)⟩
  have hHigh (l : ℕ) (hl : 2 ≤ l) (m : Fin (2*l+1)) (i : Fin 2) :
      Good (seedMasterHighPair hl m i) := by
    let j := seedMasterHighPair hl m
    obtain ⟨hReg,hJet⟩ := annularColumn_projection (hW l hl m) (hg l hl m) i
    dsimp only [Good]
    rw [hY₂ l hl m i]
    refine ⟨hReg,?_,?_⟩
    · intro h₀ h₁
      have hBoth : f (j 0) = 0 ∧ f (j 1) = 0 := by
        have hm₀ : seedMasterMate (j 0) = j 1 := seedMasterMate_polar rfl
        have hm₁ : seedMasterMate (j 1) = j 0 := seedMasterMate_scalar_high rfl hl
        change f (j i) = 0 at h₀
        change f (seedMasterMate (j i)) = 0 at h₁
        fin_cases i
        · exact ⟨h₀,hm₀ ▸ h₁⟩
        · exact ⟨hm₁ ▸ h₁,h₀⟩
      have hG : g l hl m = 0 := by
        funext r k
        fin_cases k
        · exact congrFun hBoth.1 r
        · exact congrFun hBoth.2 r
      rw [(hW l hl m).zero hG]
      rfl
    · intro r
      obtain ⟨hv,hr,hu,hz⟩ := hJet r
      refine ⟨hv,hr,hu,fun h => hz ?_⟩
      filter_upwards [h (j 0),h (j 1)] with t h₀ h₁
      ext k
      fin_cases k
      · exact h₀
      · exact h₁
  have hGood : ∀ j, Good j := by
    rintro ⟨type,l,m,ht⟩
    cases type with
    | odd => exact hSingle _ (Or.inl rfl)
    | polar => exact hHigh l (ht (by decide)) m 0
    | scalar =>
      by_cases hl : 2 ≤ l
      · exact hHigh l hl m 1
      · exact hSingle _ (Or.inr (lt_of_not_ge hl))
  refine ⟨Y,⟨?_,fun j => (hGood j).1,?_,?_⟩,?_,?_⟩
  · apply (hFin.union (hFin.image seedMasterMate)).subset
    intro j hj
    by_contra h
    apply hj
    apply (hGood j).2.1
    · exact Function.notMem_support.mp fun h₀ => h (Or.inl h₀)
    · exact Function.notMem_support.mp fun h₁ =>
        h (Or.inr ⟨seedMasterMate j,h₁,seedMasterMate_apply_apply j⟩)
  · intro j hj
    rw [hY₁ j hj]
    exact hOne j
  · intro l hl m w a
    have he : w = W l hl m := by
      funext p i
      exact congrFun (hY₂ l hl m i) p
    rw [he]
    exact hPair l hl m
  · intro j r _ p
    obtain ⟨hv,hr,hu,_⟩ := (hGood j).2.2 r
    exact ⟨hv,hr,hu⟩
  · exact fun r h j => ((hGood j).2.2 r).2.2.2 h

/-- For each marked member, all sufficiently shallow tilted graphs admit
every finite smooth annular configuration with zero transverse velocity.
The common open set is inside the actual diamond in every direction. -/
theorem seedMaster_annularFamily (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) → StationConeControl D →
    ∃ t > 0, ∀ s ∈ Ioc 0 t, ∃ O ⊆ Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim,
      SeedMasterAnnularChart P hχ hz positive s O ∧
      (∀ p ∈ O, ∀ n : Space3, ‖n‖ = 1 → radialMap P.q p n ∈ D.domain) ∧
      ∀ f : ModeIndex → ℝ → ℝ, (Function.support f).Finite → (∀ j, ContDiff ℝ ∞ (f j)) →
        (∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) →
        ∃ Y : ModeIndex → QuotientPoint → ℝ, SeedMasterAnnularModes P positive s O Y ∧
          seedMasterGraphTrace s P.rim Y f ∧
          ∀ r, (∀ j, f j =ᶠ[𝓝 r] 0) → ∀ j, Y j =ᶠ[𝓝 (s*(P.rim-r),r)] 0 := by
  intro D hS hv hc
  obtain ⟨t,ht,hChart⟩ := P.seedMaster_annularChart hχ hz hS hv
  obtain ⟨t',ht',hIn⟩ := P.seedMaster_tiltedInterior hχ hz hc
  refine ⟨min t t',lt_min ht ht',?_⟩
  intro s hs
  obtain ⟨A,hA,_,hG,hD⟩ := hIn s ⟨hs.1,(le_min_iff.mp hs.2).2⟩
  let U := Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim
  have hOpen : IsOpen (U ∩ A) := (isOpen_Ioo.prod isOpen_Ioo).inter hA
  have hSub (r : ℝ) (hr : r ∈ Ioo 0 P.rim) : (s*(P.rim-r),r) ∈ U ∩ A :=
    ⟨⟨⟨mul_pos hs.1 (sub_pos.mpr hr.2),mul_lt_mul_of_pos_left (sub_lt_self _ hr.1) hs.1⟩,hr⟩,
      hG r hr⟩
  obtain ⟨O,hO,h⟩ := hChart s ⟨hs.1,(le_min_iff.mp hs.2).1⟩ (U ∩ A) hOpen hSub
  exact ⟨O,hO.trans inter_subset_left,h,fun _ hp => hD _ (hO hp).2,seedMaster_annularModes h⟩

/-- Local equality with the solved fields suffices for the affine error bound.
Both derivatives are taken in the original areal chart. -/
theorem seedMasterGraphTrace.of_germs {R : ℝ} {f : ModeIndex → ℝ → ℝ}
    {Y Z : ModeIndex → QuotientPoint → ℝ} (h : seedMasterGraphTrace s R Y f)
    (hZ : ∀ j, ∀ r ∈ Ioc 0 R, Z j =ᶠ[𝓝 (s*(R-r),r)] Y j) :
    seedMasterGraphTrace s R Z f := by
  intro j r hr p
  have h₀ : Z j =ᶠ[𝓝 p] Y j := hZ j r hr
  have hR : Tendsto (fun t : ℝ => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hU : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨hv,hr',hu⟩ := h j r hr
  exact ⟨h₀.eq_of_nhds.trans hv,(h₀.comp_tendsto hR).deriv_eq.trans hr',
    (h₀.comp_tendsto hU).deriv_eq.trans hu⟩

end QG.Scalar.Measurements.Stations
