import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedLegActions

/-! Scalar parity of the physical marker, the original normalized filling,
and the selected mounted high body. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open QG.ScalarModel hiding axis
open QG.ScalarModel.BH.IdleLaw hiding travelling moving
open QG.Canonical.BH.IdleLaw (Feed Opening Live travelling)
open scoped Classical InnerProductSpace SchwartzMap

namespace QG.Scalar.Microscopic.PhysicalMountedFillingParity

open PhysicalFillingCentreCut (cut cut_wave)
open PhysicalFillingLevelReads (Input)
open PhysicalFillingGeometry (Bands)
open PhysicalFillingOpening (HighLevel)
open PhysicalStationaryLevelFilling (Level MeshFilling)
open PhysicalPreassignedBodies (EnergyRotation Installed)
open PhysicalMountedLegActions (oldLeg newLeg JoinAction)
open private Input.filling_outside from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelReads
open private axis from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes
open private restLorentz rotation_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private coherent_product_action sign_coherentInverse
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedBodyActions

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
local notation "S" => x.θ.boundary.symmetry.sign

/-- A fixed parity of all nonzero physical spin coefficients is enough
to compute the action on the same Hilbert vector. -/
theorem phase_of_support {v : x.H.E} (ε : ℂ)
    (h : BodyPlacement.Supported x v (fun _ _ σ => RowSign.weight σ = ε)) :
    S v = ε • v := by
  let R := RowTableSpectrum.sectors x
  apply R.ext
  intro n
  filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry n v, R.wave_smul n ε v, h n]
    with k hS hε hK
  funext σ
  change x.F.wave n (S v) k σ = x.F.wave n (ε • v) k σ
  have hε' : x.F.wave n (ε • v) k σ = ε * x.F.wave n v k σ := congrFun hε σ
  rw [hS σ, hε']
  change RowSign.weight σ * x.F.wave n v k σ = ε * x.F.wave n v k σ
  by_cases h₀ : x.F.wave n v k σ = 0
  · rw [h₀, mul_zero, mul_zero]
  · rw [hK σ h₀]

/-- The original flat marker is all scalar at degree three and hence odd. -/
theorem flat_marker_sign {q : ℕ} (hq : 0 < q) (τ : ℝ) {v : x.H.E}
    (h₃ : x.F.wave 3 v =ᵐ[volume] FlatMarkerPhysical.coefficient c hq τ)
    (hAway : ∀ n, n ≠ 3 → x.F.wave n v =ᵐ[volume] 0) :
    S v = (-1 : ℂ) • v := by
  apply phase_of_support
  intro n
  by_cases hn : n = 3
  · subst n
    filter_upwards [h₃] with k hk σ hσ
    have hs : σ = vacancyScalarSpin 3 := by
      by_contra hne
      exact hσ (by rw [hk]; simp [FlatMarkerPhysical.coefficient, FlatMarkerPhysical.physical,
        vacancyScalarSector, hne])
    subst σ
    norm_num [RowSign.weight, vacancyScalarSpin]
  · filter_upwards [hAway n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

/-- The total-momentum mask is unchanged by the scalar action. -/
theorem centre_cut_sign (width : ℝ) (v : x.H.E) :
    S (cut x width v) = cut x width (S v) := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry n v,
    RowSign.wave_sign x.θ.boundary.symmetry n (cut x width v),
    cut_wave x width n v, cut_wave x width n (S v)] with k hS hCS hc hSc
  funext σ
  change x.F.wave n (S (cut x width v)) k σ = x.F.wave n (cut x width (S v)) k σ
  rw [hCS σ, hc, hSc]
  simp only [Pi.smul_apply, smul_eq_mul, hS]
  ring

/-- The attached marker multiplies the attained shell eigenphase by
minus one. This uses the original marker partition and center cut. -/
theorem filling_column_sign {b : Radius} {p : Body.Calibration b}
    {m τ rate count ext : ℝ} {bound : ℕ → ℝ}
    (A : Input x p m τ rate count ext bound) (u : A.shell.coefficients) (ε : ℂ)
    (hShell : S (A.shell.install u) = ε • A.shell.install u) :
    S (A.column u) = (-ε) • A.column u := by
  let hV := PhysicalMaskedFillingInterior.markerRegion_measurable (c := c) m
  let F := A.shell.install u
  let T := A.marker
  let y := BandFockProduct.join hV (Input.filling_outside A u) A.marker_in
  have hT : S T = (-1 : ℂ) • T :=
    flat_marker_sign A.bands.pos τ A.marker_wave A.marker_off
  have hy : S y = (-ε) • y := by
    apply BandFockProduct.eq_of_coherent
    intro f hf
    have hp : ∀ g, Amplitude g →
        ⟪x.F.expVec g, y⟫_ℂ = ⟪x.F.expVec g, F⟫_ℂ * ⟪x.F.expVec g, T⟫_ℂ :=
      fun _ hg => BandFockProduct.join_coherent hV (Input.filling_outside A u) A.marker_in hg
    rw [coherent_product_action sign_coherentInverse hp f hf, hShell, hT,
      inner_smul_right, inner_smul_right, inner_smul_right, hp f hf]
    ring
  change S ((8 : ℂ) • cut x _ y) = (-ε) • ((8 : ℂ) • cut x _ y)
  rw [map_smul, centre_cut_sign, hy, map_smul, smul_comm (8 : ℂ)]

/-- The chosen attained coefficient basis is used verbatim. A phase on
its actual shell column yields the normalized selected digit phase. -/
theorem level_column_sign {b : Radius} {p : Body.Calibration b}
    {m τ rate count ext : ℝ} {bound : ℕ → ℝ} {d : ℕ}
    (L : Level (x := x) p m τ rate count ext bound d) (j : Fin d) (ε : ℂ)
    (hShell : S (L.input.shell.install (L.coefficients (ket j))) =
      ε • L.input.shell.install (L.coefficients (ket j))) :
    S (L.column j) = (-ε) • L.column j :=
  filling_column_sign L.input (L.coefficients (ket j)) ε hShell

/-- The scalar phase is a property of the actual spin support of a column.
The converse matters for the attained basis, whose degree alone does not
distinguish the scalar count within a fixed occupation. -/
theorem phase_iff_support (v : x.H.E) (ε : ℂ) :
    S v = ε • v ↔ BodyPlacement.Supported x v (fun _ _ σ => RowSign.weight σ = ε) := by
  refine ⟨fun h n => ?_, phase_of_support ε⟩
  filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry n v,
    (RowTableSpectrum.sectors x).wave_smul n ε v] with k hS hε σ hne
  have hε' : x.F.wave n (ε • v) k σ = ε * x.F.wave n v k σ := congrFun hε σ
  have hS' : x.F.wave n (ε • v) k σ = RowSign.weight σ * x.F.wave n v k σ :=
    h ▸ hS σ
  exact mul_right_cancel₀ hne (hS'.symm.trans hε')

/-- The literal Haar projection preserves a scalar eigenspace. -/
private theorem singlet_sign (v : x.H.E) (ε : ℂ) (h : S v = ε • v) :
    S (PressureFillingNeutralSpectral.singlet x v) =
      ε • PressureFillingNeutralSpectral.singlet x v := by
  open PressureFillingNeutralSpectral in
  change (unitaryOp S) (∫ g, rotation x g v ∂vacancySO3Haar) = _
  rw [← (unitaryOp S).integral_comp_comm (rotation_integrable x v), singlet, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with g
  have hRest : (restLorentz g).L (1, 0) = (1, 0) := by simp [restLorentz]
  change S (x.F.boost (restLorentz g) v) = ε • x.F.boost (restLorentz g) v
  have hc := DFunLike.congr_fun (RowSign.rotation_sign x (restLorentz g) hRest).eq v
  change x.F.boost (restLorentz g) (S v) = S (x.F.boost (restLorentz g) v) at hc
  rw [← hc, h, map_smul]

/-- The kinetic selection, dilation and cut preserve the input phase of
the particular raw vector chosen by the original coefficient inverse and
polar map. The premise may also be supplied uniformly on the raw range. -/
theorem attained_column_sign {ι : Type} [Fintype ι]
    {r A lo hi penalty target σ : ℝ} {η : 𝓢(ℝ, ℂ)}
    {raw : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E}
    {profile : ∀ n, Shell n → Spins n → Prop}
    {K : PressureFillingCalibratedRank.KineticSelection x r η A lo hi penalty raw profile}
    (V : PressureFillingLocalizedRange.AttainedSelection K target σ)
    (hr : 0 < r) (hσ : 0 < σ) (u : K.range) (ε : ℂ)
    (hRaw : let v := raw (K.pullback (V.polar u) : EuclideanSpace ℂ ι)
      S v = ε • v) : S (V.install u) = ε • V.install u := by
  let v := raw (K.pullback (V.polar u) : EuclideanSpace ℂ ι)
  have hS := (phase_iff_support _ ε).mp (singlet_sign v ε hRaw)
  have hF := PressureFillingNeutralFilter.filtered_supported_of_singlet x hr A hS
  have hE := PressureFillingEnergyFilter.energyFilter_supported x η A K.centre hF
  have hD := PressureFillingDilation.dilation_supported x V.scale_positive hE
  rw [V.install_eq]
  exact phase_of_support ε fun n =>
    (PressureFillingFinalWindow.windowOp_supported x hσ hD n).mono fun _ hk j hj => (hk j hj).1

section Mounted

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b} {τ C Cf rate count ext : ℝ} {bound : ℕ → ℝ}
  {hard : ℝ → x.H.E}

private theorem filling_cast {m : ℕ} {ys zs : Fin (dimension P.d m) → x.H.E}
    (h : ys = zs) (V : BodyPlacement.Large x p s P.d.partner (mass s m) τ C zs)
    (k : Fin (dimension P.d m)) :
    ((congrArg (BodyPlacement.Large x p s P.d.partner (mass s m) τ C) h).mpr V).filling k =
      V.filling k := by
  cases h
  rfl

/-- Compute the phase of the literal high filling carried by the feed from
its retained shell digit. No change of basis occurs at installation. -/
theorem mounted_filling_sign (G : Feed p P) (M : MeshFilling p P τ Cf rate count ext bound)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1 / 2048))
    (I : PhysicalInstalledFillingBodies.Installed M hf hr hard)
    (hBodies : G.bodies = I.stage.bodies) {m : ℕ} (hm : 0 < m)
    (hh : threshold s < mass s m) (k : Fin (dimension P.d m)) (ε : ℂ)
    (hShell : let L := M.level ⟨m, hh⟩
      S (L.input.shell.install (L.coefficients (ket k))) =
        ε • L.input.shell.install (L.coefficients (ket k))) :
    let v := (G.bodies.large m hm hh).filling k
    S v = (-ε) • v := by
  dsimp only
  rw [hBodies, I.bodies_eq]
  have hF : ((PhysicalLowBodyRotation.bodies P I.large hf hr).large m hm hh).filling k =
      (I.large.large m hh).filling k := by
    unfold PhysicalLowBodyRotation.bodies PhysicalBodyAxes.assemble
    dsimp only
    apply filling_cast
    funext j
    rw [axis, ite_eq_right hm.ne', dite_eq_left hh]
  rw [hF, I.filling_eq m hh k]
  exact level_column_sign (M.level ⟨m, hh⟩) k ε hShell

end Mounted

section Travelling

open PhysicalMountedPlacedActions (TravellingSign)
open PhysicalStationaryOpening (Family)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

/-- Every key of the canonical family uses the checked radial join. -/
theorem family_join_sign (age : ℝ) : JoinAction (P := O) S age :=
  PhysicalMountedLegActions.openingCombine_sign B.H age

/-- Supply the signed travelling comparison on the original frame-Haar
times recoil-volume law from comparisons on the actual flown old and
moved new legs. The high phase is read from the same filling as the pack. -/
theorem travellingSign_of_legs (v : x.H.E)
    (hOld : ∀ᵐ q ∂((O).frame.μ.prod (volume : Measure Four)), ∀ j,
      oldLeg G (S v) q.2 j = S (oldLeg G v q.2 j))
    (hLow : ∀ (z : Slot), mass key.val z.amount ≤ threshold key.val →
      ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂((O).frame.μ.prod (volume : Measure Four)), ∀ j,
        newLeg G z q.1 e q.2 none j = S (newLeg G z q.1 (e.1, !e.2) q.2 none j))
    (hHigh : ∀ (a : Fin 2) (m : ℕ) (hm : 0 < m)
      (hh : threshold key.val < mass key.val m) (k : Fin (dimension (O).d m)), ∃ ε : ℂ,
        S ((G.bodies.large m hm hh).filling k) = ε • (G.bodies.large m hm hh).filling k ∧
        ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂((O).frame.μ.prod (volume : Measure Four)), ∀ l j,
          let z := Slot.resident a m k.val
          newLeg G z q.1 e q.2 (some l) j =
            (ε * PartnerFrame.character l.2 (false, true)) •
              S (newLeg G z q.1 (e.1, !e.2) q.2 (some l) j)) :
    TravellingSign A key G v := by
  refine ⟨?_, ?_⟩
  · intro z hz e
    filter_upwards [hOld, hLow z hz e] with q ho hn
    simpa only [one_smul] using PhysicalMountedLegActions.travelling_of_single_leg G S
      (q := q.2) (q' := q.2) rfl (family_join_sign A key (q.2.1 - opens key.val)) z q.1 q.1 e
      (e.1, !e.2) (S v) v none none 1 ho (by simpa only [one_smul] using hn)
  · intro a m hm hh k
    obtain ⟨ε, hFill, hNew⟩ := hHigh a m hm hh k
    refine ⟨ε, hFill, fun e => ?_⟩
    filter_upwards [hOld, hNew e] with q ho hn l
    exact PhysicalMountedLegActions.travelling_of_single_leg G S
      (q := q.2) (q' := q.2) rfl (family_join_sign A key (q.2.1 - opens key.val))
      (Slot.resident a m k.val)
      q.1 q.1 e (e.1, !e.2) (S v) v (some l) (some l)
      (ε * PartnerFrame.character l.2 (false, true)) ho (hn l)

end Travelling

end QG.Scalar.Microscopic.PhysicalMountedFillingParity
