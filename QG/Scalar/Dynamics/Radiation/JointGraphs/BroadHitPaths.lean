import QG.Scalar.Dynamics.Radiation.ThinShells.BroadHitMenu
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadBandCut

/-! Finite lists for the local orbits and the incident global tests.
The same count square suffices for all exterior occupations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open private hit_conjugate_zero from QG.Scalar.Laboratory.Newton.Probes.NewtonHitRotation
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

variable {c : Constants} {N q j₀ : ℕ} {η : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q η j₀ W} {F : Bool → NewtonLocalGroup c}

def broadHitCount (j : ℕ) := ⌊(r j)^5⌋₊ - 1

def broadHitCut (c : Constants) (j : ℕ) : Op completedHilbert :=
  broadBandQ (nearBand_measurable c j) (broadHitCount j)

theorem broad_hit_cut (c : Constants) :
    ∀ᶠ j in atTop, 16 ≤ broadHitCount j ∧ broadHitCount j + 1 ≤ ⌊(r j)^5⌋₊ ∧
      broadHitCut c j * broadEnergyCut c (c.mass * (16*r j)) =
        broadEnergyCut c (c.mass * (16*r j)) := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [broad_band_energy_cut c (K := c.mass*16) (by positivity)] with j h
  refine ⟨h.1,h.2.1,ContinuousLinearMap.ext fun v => h.2.2 _ ?_⟩
  rw [mul_assoc]
  let E : Spectrum completedHilbert := (base c).F.energy
  let s := Iic (c.mass * (16*r j))
  change (E.P s * E.P s) v = E.P s v
  rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]

/-- At each dyad one can choose a reducing annulus for the present
colour. Both the unrotated detector and the local partial orbit admit
one finite menu of sixteen-leg tests inside it. -/
theorem broad_hit_paths (rot : NewtonLocalRotation Z F)
    {G : ℕ → Set (Op completedHilbert)} (hG : BroadHitMenu c G) (p : ℕ) :
    ∀ᶠ j in atTop, ∀ i : Bool, ∃ (V : Set Space3) (S : Set (Op completedHilbert)),
      V ⊆ nearBand c j ∧ BroadReducing Z.window i V ∧ S.Finite ∧
      (∀ R ∈ S, NewtonHitSelected V 16 R) ∧
      ∀ P ∈ G j, ∀ A, A = P ∨ (∃ t, |t| ≤ c.hbar⁻¹ ∧ A = newtonHitPath F i P t) →
        ∃ R ∈ S, ‖(1-R) * (broadHitCut c j * A * broadHitCut c j)‖ ≤ 2*((r j)^p)⁻¹ := by
  filter_upwards [newton_hit_annulus Z.window Z.start, broad_hit_cut c,
    radialDyad_tendsto.eventually (newton_hit_arc F p 16)] with j bands hn arc
  obtain ⟨V₀,V₁,_,_,rad,sub,inc,hnear,hBd,cut⟩ := bands
  have first := newton_hit_physical rot false (fun u v h => (rad u v h).1) (cut false)
  intro i
  let V := if i then V₁ else V₀
  have hRad (u v : Space3) (he : ‖u‖ = ‖v‖) : u ∈ V ↔ v ∈ V := by
    cases i
    · exact (rad u v he).1
    · exact (rad u v he).2
  have hD : NewtonHitContractions (F i) V := newton_hit_physical rot i hRad (cut i)
  have hReg : BroadReducing Z.window i V := by
    refine ⟨hRad,?_⟩
    obtain ⟨_,hc⟩ := cut i
    intro k hk
    have hki : Nat.sqrt (Z.window.d+k) % 2 = (if i then 1 else 0) := by
      cases i <;> exact hk
    exact (hc _ hki).imp And.right id
  have hV : V₀ ⊆ V ∧ V ⊆ nearBand c j := by
    cases i
    · exact ⟨Subset.rfl,inc.trans (hnear.trans hBd)⟩
    · exact ⟨inc,hnear.trans hBd⟩
  let n := broadHitCount j
  let Q := newtonHitQ n
  let s (a : Bool) : ℝ := if a then -1/c.hbar else 0
  have hs (a : Bool) : |s a| ≤ c.hbar⁻¹ := by
    unfold s
    split
    · rw [abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div]
    · rw [abs_zero]
      exact (inv_pos.mpr c.quantum).le
  let I := Icc (-c.hbar⁻¹) c.hbar⁻¹
  let A (P : Op completedHilbert) (a : Bool) :=
    newtonHitConjugate (F i) (newtonHitConjugate (F false) P (s a))
  let X (P : Op completedHilbert) (a : Bool) (t : ℝ) := Q * A P a t * Q
  let K := ⋃ P ∈ G j, ⋃ a, X P a '' I
  have pair (P : Op completedHilbert) (hP : P ∈ G j) (a : Bool) :=
    arc false i hV.1 first hD P ((hG j).2 P hP).1 ((hG j).2 P hP).2.1
      (fun m => newtonHitSpace_mono sub m (((hG j).2 P hP).2.2 m)) (hs a) n hn.1 hn.2.1
  have hK : IsCompact K := by
    apply (hG j).1.isCompact_biUnion
    intro P hP
    apply isCompact_iUnion
    intro a
    have h := (pair P hP a).1.image continuous_fst
    rw [image_image] at h
    exact h
  have hX (B : Op completedHilbert) (hB : B ∈ K) :
      B ∈ newtonHitSpace V n ∧ ‖newtonHitQ 16 * B‖ ≤ ((r j)^p)⁻¹ := by
    obtain ⟨P,hP,hB⟩ := mem_iUnion₂.mp hB
    obtain ⟨a,t,ht,rfl⟩ := mem_iUnion.mp hB
    have h := (pair P hP a).2 t (abs_le.mpr ht)
    exact ⟨h.1,h.2.2.1⟩
  obtain ⟨S,hS,sel,close⟩ := newton_hit_finite hn.1 hK (fun B hB => (hX B hB).1)
    (inv_pos.mpr (pow_pos (radialDyad_pos j) p))
  refine ⟨V,S,hV.2,hReg,hS,sel,?_⟩
  intro P hP B hB
  obtain ⟨a,t,ht,rfl⟩ : ∃ a t, t ∈ I ∧ B = A P a t := by
    rcases hB with rfl | ⟨t,ht,rfl⟩
    · exact ⟨false,0,abs_le.mp (by rw [abs_zero]; exact (inv_pos.mpr c.quantum).le),
        by simp only [A,s,Bool.false_eq_true,ite_false,hit_conjugate_zero]⟩
    · exact ⟨i,t,abs_le.mp ht,rfl⟩
  have hMem : X P a t ∈ K :=
    mem_iUnion₂.mpr ⟨P,hP,mem_iUnion.mpr ⟨a,mem_image_of_mem _ ht⟩⟩
  obtain ⟨R,hR,hClose⟩ := close _ hMem
  have hLift : ∃ T, A P a t = bandLift c (nearBand_measurable c j) T := by
    apply broad_lift_space
    intro m
    have hFirst := first.rotate
      (fun k => newtonHitSpace_mono sub k (((hG j).2 P hP).2.2 k))
    exact newtonHitSpace_mono hV.2 m (hD.rotate
      (fun k => newtonHitSpace_mono hV.1 k (hFirst k (s a)).1) m t).1
  exact ⟨R,hR,(broad_band_selected_norm _ hLift ((sel R hR).mono hV.2) n).trans
    (hClose.trans (by rw [two_mul]; exact add_le_add (hX _ hMem).2 le_rfl))⟩

end QG.Scalar.Dynamics.Radiation
