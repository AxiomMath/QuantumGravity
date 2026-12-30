import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneInverseJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameRateHessian
import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLocalData
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHalo

/-! Joint smoothness of the two local symbols on the actual
parameter and signed-date domain, including the spatial origin. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped InnerProductSpace ContDiff

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "Point" => (Param × ℝ) × Space3
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

private theorem interior_conformal (B : SeedBox e hχ b τ center) (θ : Param)
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) (z : Space3) :
    let y := e.flow (energyData c (B.z θ)) t
    let H := baseDensityValues c y (e.lift y) z
    ∃ ψ > (0:ℝ), H.metric = ψ^4 • (1 : Mat3) := by
  intro y H
  obtain ⟨he,hp,_⟩ := flight_frame_halo B θ ht
  let h := 1 + (e.lift y).1.1 z
  have hpos : 0 < h := (hp z).1
  refine ⟨Real.sqrt (Real.sqrt h),by positivity,?_⟩
  rw [show (4:ℕ) = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hpos.le]
  exact he z

private theorem interior_nonzero {k : Space3} (hk : k ≠ 0) : (fun i => k i) ≠ (0 : Axis → ℝ) := by
  intro h
  exact hk (PiLp.ext fun i => congrFun h i)

theorem flight_frame_interior (B : SeedBox e hχ b τ center)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ
    let f := fun q : Param × ℝ => e.flow (energyData c (B.z q.1)) q.2
    let H := fun p : Point => flightFrameBase c (f p.1) (e.lift (f p.1)) p.2
    let A := fun p : Point => fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H p)
    let M := fun (p : Point) (k : Space3) =>
      flightFramePlaneMatrix c (DensityValues.ofCoords (H p).1) (fun i => k i)
    ContDiffOn ℝ ∞ H (U ×ˢ univ) ∧ ContDiffOn ℝ ∞ A (U ×ˢ univ) ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun p : Point × Space3 => (M p.1 p.2)⁻¹ i j)
      ((U ×ˢ univ) ×ˢ {0}ᶜ)) ∧
    ∀ p ∈ U ×ˢ (univ : Set Space3), ∀ k : Space3, k ≠ 0 →
      ((M p k)⁻¹).IsSymm ∧ (∀ r : ℝ, r ≠ 0 → (M p (r • k))⁻¹ = (r^2)⁻¹ • (M p k)⁻¹) ∧
      ∀ g : AuxiliarySlot → ℝ, ∃! a : AuxiliarySlot → ℝ, ∀ b : AuxiliarySlot → ℝ,
        A p (0,(flightFramePlaneAux (fun i => k i) a).entry)
          (0,(flightFramePlaneAux (fun i => k i) b).entry) = ∑ i, g i * b i := by
  intro U f H A M
  have hU : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_Ioo
  obtain ⟨hf,hcoords⟩ := flight_frame_regular B
  have hB (q) (hq : q ∈ U) : inBall E.radius (f q) ∧ SmoothEnergy (f q) :=
    ⟨⟨(hf q hq).1.1,(hf q hq).1.2.trans_le hRadius⟩,(hf q hq).2⟩
  have hH : ContDiffOn ℝ ∞ H (U ×ˢ univ) := by
    dsimp only [H]
    rw [hLift]
    exact flight_frame_local_data E hU hB hcoords
  let V := fun p : Point => baseDensityValues c (f p.1) (e.lift (f p.1)) p.2
  have he (p : Point) : DensityValues.ofCoords (H p).1 = V p := by
    change DensityValues.ofCoords (V p).coords = V p
    cases V p
    rfl
  have hdet (p) (hp : p ∈ U ×ˢ (univ : Set Space3)) : 0 < (V p).metric.det := by
    obtain ⟨ψ,hψ,h⟩ := interior_conformal B p.1.1 hp.1.2 p.2
    change (V p).metric = _ at h
    rw [h,Matrix.det_smul,Matrix.det_one,mul_one]
    positivity
  refine ⟨hH,?_,?_,?_⟩
  · intro p hp
    have h := flight_frame_lagrangian_smooth c (p := H p) (by rw [he]; exact hdet p hp)
    exact (((h.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).comp_contDiffWithinAt p (hH p hp))
  · intro i j p hp
    let n : Space3 → Axis → ℝ := fun k i => k i
    have hn : ContDiff ℝ ∞ n := contDiff_pi.mpr fun i =>
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff
    have hP : ContDiffWithinAt ℝ ∞ (fun q : Point × Space3 => ((H q.1).1,n q.2))
        ((U ×ˢ (univ : Set Space3)) ×ˢ {0}ᶜ) p :=
      (hH.fst.comp contDiffOn_fst (fun _ h => h.1) p hp).prodMk
        (hn.comp contDiff_snd).contDiffWithinAt
    obtain ⟨ψ,hψ,hV⟩ := interior_conformal B p.1.1.1 hp.1.1.2 p.1.2
    exact (flight_frame_plane_inverse_jet c (V p.1) hψ hV (n p.2)
      (interior_nonzero hp.2) i j).comp_contDiffWithinAt p hP
  · intro p hp k hk
    obtain ⟨ψ,hψ,hV⟩ := interior_conformal B p.1.1 hp.1.2 p.2
    obtain ⟨hs,hd,solve⟩ := flight_frame_plane_inverse c (V p) hψ hV _ (interior_nonzero hk)
    dsimp only [M]
    rw [he]
    refine ⟨hs,fun r hr => hd r hr,fun g => ?_⟩
    have hr (D E : DensityRates) : A p (0,D.entry) (0,E.entry) =
        densityRatePair c (V p) D E + densityRatePair c (V p) E D :=
      flight_frame_rate_hessian c (hdet p hp)
        (baseDensityRates c (f p.1) (e.lift (f p.1)) p.2) D E
    simp only [hr]
    exact solve g

end QG.Scalar.Fields
