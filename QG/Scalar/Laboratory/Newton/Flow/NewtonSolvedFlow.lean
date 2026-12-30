import QG.Scalar.Fields.Newton.Activation.NewtonSignedGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientShell
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelPath
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEquation

/-! The signed middle motion of all seven Newton trials with the
installed physical row gradients and one L-independent entry price. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Geometry.Dirichlet (amplitude_norm_of_X freeSpace_realize x_sub)

open QG.Scalar.Geometry (xNorm_eq_of_ae)
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ C : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

private theorem strong_centre_zero {F : Chart c} {e : Canonical.Evolution F}
    {T : History → Tangent} {z : Label} {δ τ : ℝ} (he : Geometry.ShortSignedEntrance e T z δ τ) :
    newtonStrongCentre c (e.flow (energyData c z) 0) =ᵐ[volume]
      newtonStrongCentre c (energyData c z) := by
  have ht := (abs_zero.le.trans he.horizon.1).trans he.horizon.2.le
  have eq := Canonical.SmallBranch.coordinates_congr
    (he.solves.2 0 (abs_le.mp ht)).1.1 (Canonical.CarrierLabels.smoothLabels c z 2) he.solves.1
  unfold newtonStrongCentre
  rw [eq]
  exact he.solves.1.add EventuallyEq.rfl

/-- On the selected design use the row theorem on the actual high
bound, before asking for tracking accuracy. The radius also controls
the changing free mass at both ends of the signed flight. -/
theorem newton_solved_flow
    (ha : S.blocks.a ≤ 1) (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower)
    (paid : ∀ᶠ j : ℕ in atTop, newtonRowRate c S.blocks.a C₀ b ℓ C j ≤ |rate j|)
    (raw : NewtonRawRows c S.blocks.a b ℓ C)
    (shell : NewtonGradientShell S.design trial.stages)
    {F : Chart c} (e : Canonical.Evolution F) (T : History → Tangent) (δ : ℝ)
    (motion : NewtonTrialFits e T δ (fun z _ τ => NewtonEnergyMotion S.design trial.stages
      (fun s => newtonStrongCentre c (e.flow (energyData c z) s)) τ)) :
    NewtonTrialFits e T δ (fun z _ τ => NewtonMixedFlow S trial rate 323 322 e z τ) := by
  intro v q₀ f₀ V hCal
  filter_upwards [motion v q₀ f₀ V hCal,
    newton_signed_gradient S trial ha hb hslow windows paid raw e T δ v q₀ f₀ V hCal]
    with p evolve rows hα ht z h hz he R hR
  let q := fun s => newtonStrongCentre c (e.flow (energyData c (p.1 • z)) s)
  obtain ⟨orb,lo,hlo,run⟩ := evolve hα ht z h hz he
  obtain ⟨D,hD,solve⟩ := run 322 (by decide)
  obtain ⟨A',hA,track⟩ := solve _ (mul_nonneg (Real.sqrt_nonneg c.hbar) hR.le)
  obtain ⟨U,hU,test⟩ :=
    newton_path_shell S.design trial.stages shell hlo hD.le hR.le orb.time
  obtain ⟨B,hB,liftPath⟩ := newton_label_path c 322 hA.le hU hR orb.time
  obtain ⟨K,hK,ρ,hρ,read⟩ := rows hα ht z h hz he B
  refine ⟨B,hB,K,hK,?_⟩
  intro ε hε
  obtain ⟨η,hη,steps⟩ := track (min ε ρ) (lt_min hε hρ)
  refine ⟨η,hη,?_⟩
  filter_upwards [steps,test,read,eventually_gt_atTop (0:ℝ)]
    with L step estimate ready hL x hx hw size near
  have hy : SmoothEnergy (toEnergy c x) := fun k => (newton_energy_label c k hx (hw _)).1
  have high := (newton_energy_label c 322 hx (hw _)).2.trans
    (mul_le_mul_of_nonneg_left size (Real.sqrt_nonneg _))
  have hq := orb.smooth 0 (abs_zero.le.trans orb.time) 2
  have initial : normAmp (toEnergy c x - q 0) ≤ η :=
    (amplitude_norm_of_X (x_sub (hy 2) hq)).2.trans
      ((xNorm_eq_of_ae 2 (EventuallyEq.rfl.sub (strong_centre_zero he))).trans_le near)
  obtain ⟨I,hI,pair,jets,solveL⟩ := step hL
  obtain ⟨y,grad,path,bound⟩ := solveL hy high initial
  have lower {n : ℕ} (hn : n ≤ 323) :=
    (newton_lower_label hn hx (hw 323)).2.trans size
  obtain ⟨σ,hσ,sol,hGrad⟩ :=
    estimate hL I hI pair jets hx (hw 0) (lower (by decide)) (hy 2) path
  obtain ⟨f,h0,hf,hf₁,labels⟩ := liftPath hσ hx (hw 1) (lower (by decide)) (hy 2) sol hGrad
    (fun s hs => (bound s hs).1)
  refine ⟨f,h0,hf,hf₁,?_⟩
  intro t ht'
  obtain ⟨w,hN,hE,hd⟩ := labels t ht'
  obtain ⟨_,dist,range⟩ := bound t ht'
  have hX := (newton_energy_label c 2 (hf t) (w 3)).1
  have close : xNorm 2 (toEnergy c (f t) - q t) ≤ min ε ρ :=
    (xNorm_eq_of_ae 2 (hE.sub EventuallyEq.rfl)).trans_le dist
  have pointEq : newtonPoint (toEnergy c (f t)) = newtonPoint (y t) := by
    have hs := (sol.2 t (abs_le.mp (ht'.trans hσ.le))).1.1
    rw [newton_point_eq hX,newton_point_eq hs]
    exact Subtype.ext (Canonical.SmallBranch.coordinates_congr hX hs hE)
  obtain ⟨hg,rep⟩ := path.gradient t
  rw [← pointEq] at rep
  refine ⟨w,hN,(amplitude_norm_of_X (x_sub hX (orb.smooth t ht' 2))).2.trans
    (close.trans (min_le_left _ _)),?_⟩
  apply newton_physical_equation S trial hL hI pair (hf t) hX
    (by rw [normAmp_congr hE]; exact range) hg rep (hd L)
  have row := ready hL (q t) ⟨t,abs_le.mp ht',rfl⟩ (hf t) w hN hX (close.trans (min_le_right _ _))
  exact fun i left right _ hw' hrep => (row i left right hw' hrep).1

end QG.Scalar.Laboratory
