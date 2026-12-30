import QG.Scalar.Measurements.Stations.Recovery.StationAccessTotal
import QG.Scalar.Measurements.Stations.QuantumFields.StationCentralError
import QG.Scalar.Measurements.Survey.Estimation.StationCentralPartition
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeVacuum
import QG.Scalar.Measurements.Stations.Recovery.StationSwapRows
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneApproximation

/-! Accessible approximations on a total real screen, including its centre. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationFockUnit from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeVacuum
open private screenWeyl_commute from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H R : Hilbert} {hbar : ℝ}

private theorem stationPlaneAccess_norm (U V : Unitary R R) (x y : R.E) :
    ‖U x - V y‖ = ‖(U.trans V.symm) x - y‖ := by
  rw [← V.symm.norm_map (U x - V y), map_sub, V.symm_apply_apply]
  rfl

private theorem stationCentreOrthogonal {K : ClosedSubmodule ℝ dialScreen}
    {u v : dialScreen} (hu : u ∈ K.toSubmodule ⊔ K.symplComp.toSubmodule)
    (hv : v ∈ K.toSubmodule ⊓ K.symplComp.toSubmodule) : (⟪u,v⟫_ℂ).im = 0 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
  have h₁ : (⟪x,v⟫_ℂ).im = 0 := ClosedSubmodule.mem_symplComp_iff.mp hv.2 _ hx
  have h₂ : (⟪v,y⟫_ℂ).im = 0 := ClosedSubmodule.mem_symplComp_iff.mp hy _ hv.1
  rw [inner_add_left, Complex.add_im, h₁, ← inner_conj_symm (𝕜 := ℂ) y v,
    Complex.conj_im, h₂, neg_zero, add_zero]

/-- Measure the central letters of a finite list first. Choose the plane
after its vacuum precision is known. Its two local exchanges induce one
normal channel for all pairs in the list and the entire test unit ball. -/
private theorem stationPlaneAccess (F : Fock H hbar) (J : Split H H R)
    (K : ClosedSubmodule ℝ dialScreen) (D : Submodule ℝ dialScreen)
    (hD : D ≤ K.toSubmodule ⊔ K.symplComp.toSubmodule)
    (hPlanes : StationPlaneApproximation K D) (M N : Algebra H)
    (hIn : ∀ u ∈ K, unitaryOp (screenWeyl F u) ∈ generated M)
    (hOut : ∀ T ∈ N, ∀ u ∈ K.symplComp, Commute T (unitaryOp (screenWeyl F u))) :
    let C := K.toSubmodule ⊓ K.symplComp.toSubmodule
    let v := fun p : D × C => screenWeyl F p.1 (screenWeyl F p.2 F.o)
    ∀ s : Finset (D × C), ∀ ε > (0 : ℝ), ∃ A : Channel H H,
      Accessible (generated M) A.pull ∧ ∀ i ∈ s, ∀ j ∈ s, ∀ T ∈ N, ‖T‖ ≤ 1 →
        ‖⟪v i, (A.pull T - T) (v j)⟫_ℂ‖ ≤ ε := by
  classical
  intro C v s ε hε
  have ho : ‖F.o‖ = 1 := stationFockUnit F
  have hv (p : D × C) : ‖v p‖ = 1 := by
    simp only [v, LinearIsometryEquiv.norm_map, ho]
  let S := s.image fun p => screenWeyl F p.2
  have hS (Y : Unitary H H) (hY : Y ∈ S) : ∃ u ∈ C, Y = screenWeyl F u := by
    obtain ⟨p,-,rfl⟩ := Finset.mem_image.mp hY
    exact ⟨_,p.2.property,rfl⟩
  have hComm (u : dialScreen) (hu : u ∈ K.toSubmodule ⊔ K.symplComp.toSubmodule)
      (Y : Unitary H H) (hY : Y ∈ S) : Commute (unitaryOp (screenWeyl F u)) (unitaryOp Y) := by
    obtain ⟨w,hw,rfl⟩ := hS Y hY
    exact screenWeyl_commute F (stationCentreOrthogonal (K := K) hu hw)
  have hCentral (X : Unitary H H) (hX : X ∈ S) : ∀ Y ∈ S, Commute (unitaryOp X) (unitaryOp Y) := by
    obtain ⟨w,hw,rfl⟩ := hS X hX
    exact hComm w (Submodule.mem_sup_left hw.1)
  have hε' : 0 < ε / 8 := by positivity
  obtain ⟨ι,hι,P,hMass,hP,hPhase⟩ := stationCentralPartition S hCentral hε'
  let _ : Fintype ι := hι
  obtain ⟨δ,hδ,a,ha,hErr⟩ := stationCentralError J F.o ho P hε'
  let t := s.image fun p => (p.1 : dialScreen)
  have ht : ∀ u ∈ t, u ∈ D := by
    intro u hu
    obtain ⟨p,-,rfl⟩ := Finset.mem_image.mp hu
    exact p.1.property
  obtain ⟨L,G,hLf,hGf,hL,hG,hList,d,hd,hd',hNear,hBudget⟩ := hPlanes t ht δ hδ
  have hLG : ∀ u ∈ L, ∀ w ∈ G, (⟪u,w⟫_ℂ).im = 0 :=
    fun _ hu _ hw => ClosedSubmodule.mem_symplComp_iff.mp (hG hw) _ (hL hu)
  obtain ⟨U,V,z,hz,hU,hV,hX,hFix,hVac⟩ :=
    @stationApproximateExchange H R hbar F J L G hLf hGf hLG d δ hd hd' hδ hNear hBudget
  have hFirst (T : Op H) (hT : T ∈ commutant (M ∪ (fun A : Op H => A.adjoint) '' M)) :
      Commute (unitaryOp U) (J.left.pull T) ∧ ∀ j, Commute T (P j) := by
    have h (u : dialScreen) (hu : u ∈ K) : Commute T (unitaryOp (screenWeyl F u)) :=
      (hIn u hu T hT).symm
    refine ⟨(hU T fun _ hu => h _ (hL hu)).1,hP T ?_⟩
    intro Y hY
    obtain ⟨u,hu,rfl⟩ := hS Y hY
    exact h u hu.1
  have hSecond (T : Op H) (hT : T ∈ N) :
      Commute (unitaryOp V) (J.right.pull T) ∧ ∀ j, Commute T (P j) := by
    refine ⟨(hV T fun _ hu => hOut T hT _ (hG hu)).2,hP T ?_⟩
    intro Y hY
    obtain ⟨u,hu,rfl⟩ := hS Y hY
    exact hOut T hT u hu.2
  let b (j : ι) := z • a j
  have hb (j : ι) : ‖b j‖ = 1 := by rw [show b j = z • a j from rfl, norm_smul, hz, ha, one_mul]
  obtain ⟨A,hA,hApprox⟩ := stationSwapRows J M N U V a b ha hb P hMass hFirst hSecond
  have hWP (j : ι) : StationFixes J (U.trans V.symm) (P j) :=
    hFix _ fun u hu => (hP _ (hComm u (sup_le_sup hL hG hu)) j).symm
  have hBound (p : D × C) (hp : p ∈ s) :
      Real.sqrt (∑ j, ‖U (J.pair (P j (v p)) (a j)) - V (J.pair (b j) (P j (v p)))‖ ^ 2)
        ≤ 4 * (ε / 8) := by
    have hc : screenWeyl F p.2 ∈ S := Finset.mem_image_of_mem _ hp
    obtain ⟨q,hq,hq'⟩ := hPhase _ hc
    have hPhaseErr := hq' F.o
    rw [ho, one_pow, mul_one] at hPhaseErr
    simp only [stationPlaneAccess_norm U V]
    exact hErr _ z hz hVac hWP (screenWeyl F p.1) (screenWeyl F p.2)
      (hX _ (hList _ (Finset.mem_image_of_mem _ hp))).1
      (hP _ (hComm _ (hD p.1.property))) (hP _ (hCentral _ hc)) q hq hPhaseErr
  refine ⟨A,hA,?_⟩
  intro i hi j hj T hT hNorm
  exact (hApprox _ _ (hv i) (hv j) T hT hNorm).trans
    ((add_le_add (hBound i hi) (hBound j hj)).trans (by linarith))

/-- Finite matrix approximation on a real screen with a dense family of
exchangeable labels modulo its centre. -/
theorem stationPlaneEntries (F : Fock H hbar)
    (K : ClosedSubmodule ℝ dialScreen) (D : Submodule ℝ dialScreen)
    (hD : D ≤ K.toSubmodule ⊔ K.symplComp.toSubmodule)
    (hDense : Dense (complexDomain (D ⊔ (K.toSubmodule ⊓ K.symplComp.toSubmodule))))
    (hPlanes : StationPlaneApproximation K D) (M N : Algebra H)
    (hIn : ∀ u ∈ K, unitaryOp (screenWeyl F u) ∈ generated M)
    (hOut : ∀ T ∈ N, ∀ u ∈ K.symplComp, Commute T (unitaryOp (screenWeyl F u)))
    {κ : Type} [Finite κ] (u : κ → H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Channel H H, Accessible (generated M) A.pull ∧
      ∀ i j, ∀ T ∈ N, ‖T‖ ≤ 1 →
        ‖⟪u i, (A.pull T - T) (u j)⟫_ℂ‖ ≤ ε := by
  let C := K.toSubmodule ⊓ K.symplComp.toSubmodule
  let v := fun p : D × C => screenWeyl F p.1 (screenWeyl F p.2 F.o)
  have hv : Total v := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (screenWeyl_vacuum_total F (D ⊔ C) hDense)).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨(⟨u,hu⟩,⟨w,hw⟩),?_⟩
    exact DFunLike.congr_fun (stationScreenOrthogonal F
      (stationCentreOrthogonal (K := K) (hD hu) hw)).symm F.o
  obtain ⟨R,⟨J⟩⟩ := hasSplit H H
  exact stationAccessTotal v hv (generated M) N
    (stationPlaneAccess F J K D hD hPlanes M N hIn hOut) u hε

end QG.Scalar.Measurements.Stations
