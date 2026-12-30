import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardPlaced
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! Residual-energy cuts of the original elementary signed polygon slots. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open Canonical.EmissionSpace (Copies Residual Placed signed)
open QG.Scalar.Microscopic.PhysicalAdmittedColours (elementary inner_eq_zero_of_ordered_rows)
open QG.Scalar.Microscopic.PhysicalPolygonRead (OrderedCoordinates orderedWave ordered_sampling chart_factor_pos chart_pull_ae)
open private placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open private rowBase_qmp from QG.Scalar.BlackHoles.Binding.MovingFibres.HardPlaced
open private freeTotal_eq_mass_mul projection_add_compl
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private theorem wave_energy_cut {U : Set ℝ} (hU : MeasurableSet U) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (x.F.energy.P U v) k σ =
        if c.mass * Body.energy c k ∈ U then x.F.wave n v k σ else 0 := by
  rw [x.F.totalEnergy U hU]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' U) (measurable_fst hU) n v] with k hk σ
  rw [hk]
  change (if (freeTotal c.hbar k).1 ∈ U then x.F.wave n v k else 0) σ = _
  rw [freeTotal_eq_mass_mul]
  split_ifs <;> rfl

private theorem projected_residual {b : Radius} {price : Body.Calibration b} {initial : ℕ}
    {e τ C : ℝ} {F : Mat3 × Space3 → x.H.E} (hF : Residual x price s μ initial e τ C F)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Residual x price s μ initial e τ C (fun q => x.F.energy.P U (F q)) := by
  refine ⟨(x.F.energy.P U).comp_memLp' hF.1, ?_⟩
  filter_upwards [hF.2] with q hq n
  filter_upwards [hq n, wave_energy_cut hU (F q) n] with k hk hw σ hn
  exact hk σ (fun hzero => hn (by rw [hw σ, hzero]; split_ifs <;> rfl))

private theorem placed_add_residual (chart : OrderedCoordinates (c := c) (x := x) A)
    {f : ℝ → Shape41 → ℂ} {F G : Mat3 × Space3 → x.H.E} {u v : x.H.E}
    (hu : Placed x A f F u) (hv : Placed x A f G v) :
    Placed x A f (fun q => F q + G q) (u + v) := by
  constructor
  · intro n
    filter_upwards [(sectors x).wave_add n u v, hu.1 n, hv.1 n] with k hk h₁ h₂ σ hn
    by_cases hzero : x.F.wave n u k σ = 0
    · apply h₂ σ
      intro hz
      have hsum := congrFun hk σ
      change x.F.wave n (u + v) k σ = x.F.wave n u k σ + x.F.wave n v k σ at hsum
      exact hn (by rw [hsum, hzero, hz, add_zero])
    · exact h₁ σ hzero
  · intro odd
    have hPlaced (n : ℕ) : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
        ∀ᵐ k : Shell n ∂volume, ∀ σ t,
          orderedWave odd n (u + v) (A.momenta a) k σ t =
            orderedWave odd n u (A.momenta a) k σ t +
              orderedWave odd n v (A.momenta a) k σ t := by
      have h := (ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
        ((sectors x).wave_add (16 + scalarCount odd + n) u v)
      exact chart_pull_ae A (chart.jacobianMeasurable odd)
        ((Measure.ae_ae_of_ae_prod h).mono fun q hq => hq.mono fun k hk σ t =>
          congrFun hk (insertSpins odd t σ))
    have hRest : ∀ᵐ a ∂rows μ odd, ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
        x.F.wave n (F (a.frame, a.momentum) + G (a.frame, a.momentum)) k σ =
          x.F.wave n (F (a.frame, a.momentum)) k σ +
            x.F.wave n (G (a.frame, a.momentum)) k σ :=
      (rowBase_qmp μ odd).ae (ae_of_all _ (fun q n =>
        ((sectors x).wave_add n (F q) (G q)).mono fun k hk σ => congrFun hk σ))
    filter_upwards [hu.2 odd, hv.2 odd, ae_all_iff.mpr hPlaced, hRest] with a ha hb hs hr hd n
    filter_upwards [ha hd n, hb hd n, hs n hd, hr n] with k h₁ h₂ hsum hfield σ t
    change A.factor c odd n a • orderedWave odd n (u + v) (A.momenta a) k σ t = _
    rw [hsum σ t, smul_add]
    unfold orderedWave
    rw [h₁ σ t, h₂ σ t, hfield σ, mul_add, smul_add]

variable {b : Radius} {p : Packed s} {price : Body.Calibration b} {initial : ℕ} {τ C : ℝ}
    {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H}
    (D : Copies price initial τ C d M IZ)

/-- A literal signed slot whose residual field lies in the stated Fock
energy cut almost everywhere in frame and carrier momentum. -/
def slice (k : ℕ) (U : Set ℝ) : Set x.H.E :=
  {v | ∃ F, Residual x price s μ initial d.partner τ C F ∧
    (∀ᵐ q ∂μ.prod volume, x.F.energy.P U (F q) = F q) ∧
    ∃ (z : ScalarModel.BH.IdleLaw.Slot) (i : PartnerFrame.Signs × Fin p.n) (rev : Bool),
      Placed x A (signed (D.shapes k) d z i.1 i.2 rev) F v}

theorem slice_subset_elementary (k : ℕ) (U : Set ℝ) : slice D k U ⊆ elementary D k := by
  rintro v ⟨F, hF, _, z, i, rev, hv⟩
  exact ⟨F, hF, z, i, rev, hv⟩

/-- The original signed slot splits using the actual projections of its
residual field, at the same chart, depth, slot, sign and reverse flag. -/
theorem slice_split (chart : OrderedCoordinates (c := c) (x := x) A)
    (k : ℕ) (t : ℝ) {u : x.H.E} (hu : u ∈ elementary D k) :
    ∃ v ∈ slice D k (Iic t), ∃ w ∈ slice D k (Ioi t), u = v + w := by
  obtain ⟨F, hF, z, i, rev, hu⟩ := hu
  let low (q : Mat3 × Space3) := x.F.energy.P (Iic t) (F q)
  let high (q : Mat3 × Space3) := x.F.energy.P (Ioi t) (F q)
  have hlow : Residual x price s μ initial d.partner τ C low :=
    projected_residual hF measurableSet_Iic
  have hhigh : Residual x price s μ initial d.partner τ C high :=
    projected_residual hF measurableSet_Ioi
  obtain ⟨v, hv⟩ := D.complete low hlow k z i.1 i.2 rev
  obtain ⟨w, hw⟩ := D.complete high hhigh k z i.1 i.2 rev
  have fixed {U : Set ℝ} (hU : MeasurableSet U) (q : Mat3 × Space3) :
      x.F.energy.P U (x.F.energy.P U (F q)) = x.F.energy.P U (F q) := by
    have h : x.F.energy.P U * x.F.energy.P U = x.F.energy.P U := by
      rw [← x.F.energy.inter U U hU hU, inter_self]
    exact DFunLike.congr_fun h (F q)
  refine ⟨v, ⟨low, hlow, ae_of_all _ (fixed measurableSet_Iic), z, i, rev, hv⟩,
    w, ⟨high, hhigh, ae_of_all _ (fixed measurableSet_Ioi), z, i, rev, hw⟩, ?_⟩
  have he : (fun q => low q + high q) = F := by
    funext q
    simpa only [low, high, Set.compl_Iic] using
      projection_add_compl x.F.energy (S := Iic t) measurableSet_Iic (F q)
  have hsum := placed_add_residual chart hv hw
  rw [he] at hsum
  exact placed_unique chart hu hsum

/-- One copy step preserves the same residual field and exhausts the
next slice. -/
theorem slice_image (chart : OrderedCoordinates (c := c) (x := x) A)
    (k : ℕ) (U : Set ℝ) : IZ '' slice D k U = slice D (k + 1) U := by
  ext v
  constructor
  · rintro ⟨u, ⟨F, hF, hCut, z, i, rev, hu⟩, rfl⟩
    exact ⟨F, hF, hCut, z, i, rev, D.step F hF k z i.1 i.2 rev u hu⟩
  · rintro ⟨F, hF, hCut, z, i, rev, hv⟩
    obtain ⟨u, hu⟩ := D.complete F hF k z i.1 i.2 rev
    exact ⟨u, ⟨F, hF, hCut, z, i, rev, hu⟩,
      placed_unique chart (D.step F hF k z i.1 i.2 rev u hu) hv⟩

/-- A nonzero original ordered coefficient retains the energy membership
of its residual coordinates. -/
theorem slice_energy_support {k : ℕ} {U : Set ℝ} (hU : MeasurableSet U)
    {v : x.H.E} (hv : v ∈ slice D k U) :
    ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        orderedWave odd n v (A.momenta a) k σ t ≠ 0 → c.mass * Body.energy c k ∈ U := by
  obtain ⟨F, _, hCut, z, i, rev, hv⟩ := hv
  intro odd
  filter_upwards [hv.2 odd, (rowBase_qmp μ odd).ae hCut] with a ha hfixed hd n
  filter_upwards [ha hd n, wave_energy_cut hU (F (a.frame, a.momentum)) n]
    with k hk henergy σ t hne
  have hnonzero : x.F.wave n (F (a.frame, a.momentum)) k σ ≠ 0 := by
    intro hzero
    have h := hk σ t
    change A.factor c odd n a • orderedWave odd n v (A.momenta a) k σ t = _ at h
    rw [hzero, mul_zero, smul_zero] at h
    exact (smul_ne_zero (chart_factor_pos (c := c) A hd n).ne' hne) h
  by_contra hout
  exact hnonzero (by simpa only [hfixed, ite_eq_right hout] using henergy σ)

theorem slice_orthogonal {k l : ℕ} {t : ℝ} {v w : x.H.E}
    (hv : v ∈ slice D k (Iic t)) (hw : w ∈ slice D l (Ioi t)) : ⟪v, w⟫_ℂ = 0 := by
  have hv' := slice_energy_support D measurableSet_Iic hv
  have hw' := slice_energy_support D measurableSet_Ioi hw
  obtain ⟨_, _, _, _, _, _, hPlaced⟩ := hv
  apply inner_eq_zero_of_ordered_rows hPlaced.1
  intro odd
  filter_upwards [hv' odd, hw' odd] with a h₁ h₂ hd n
  filter_upwards [h₁ hd n, h₂ hd n] with k hk hl σ z
  by_cases hv0 : orderedWave odd n v (A.momenta a) k σ z = 0
  · rw [hv0, zero_mul]
  · have hw0 : orderedWave odd n w (A.momenta a) k σ z = 0 := by
      by_contra hw0
      have hle : c.mass * Body.energy c k ≤ t := hk σ z hv0
      have hgt : t < c.mass * Body.energy c k := hl σ z hw0
      exact (not_lt_of_ge hle) hgt
    rw [hw0, mul_zero]

end QG.Scalar.Integration.RegisteredEmission
