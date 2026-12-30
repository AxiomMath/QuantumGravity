import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalAxes
import QG.Scalar.Integration.Shapes.RegisteredShapeRawParity
import QG.Scalar.Integration.Shapes.RegisteredShapeRawPartner
import QG.Scalar.Integration.Shapes.RegisteredShapeRawStored

/-! Select the physical body once on the raw mesh. Retain its actual
compressed levels, hard shell and normalized six- and seven-leg waves. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open PhysicalFillingOpening (HighLevel)
open PhysicalStationaryLevelFilling (Level)
open PhysicalInstalledParityFilling (MountedLevel)
open PhysicalInstalledStoredFrame (mass_pos)
open PhysicalLargeBodyOpening (Geometry)
open PhysicalLargeBodyProduct (Inputs column)
open private restore_origin from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLevelFilling

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
    {b : Radius} {p : Body.Calibration b} {τ C rate count ext : ℝ}
    {bound : ℕ → ℝ} {hard : ℝ → x.H.E}

/-- The factors retained by the parity installation, including the
original full stored wave on every high level. -/
structure OriginalMount (p : Body.Calibration b) (P : PartnerPorts.Data x H F d D)
    (τ C rate count ext : ℝ) (bound : ℕ → ℝ) (hard : ℝ → x.H.E) where
  axes : OriginalAxes x H p d D τ C
  half : axes.Cf = C / 2
  level : ∀ i : HighLevel s, MountedLevel (x := x) p (mass s i.1) τ rate count ext bound
    (dimension d i.1)
  count_le : max 2 (count + 3) ≤ C / 2
  ports : 7 * P.C < C
  design : d.C < C
  empty : ∀ k, axes.axis 0 k = x.o
  lowPartner : ∀ j, mass s j ≤ threshold s → ∀ k a, axes.partner.axis j k a = axes.axis j k
  filling : ∀ i : HighLevel s, (rawPartnerLevel axes.large i).filling = (level i).vector
  shell : ∀ i : HighLevel s, (rawPartnerLevel axes.large i).hard = hard (mass s i.1)
  slice : ∀ i : HighLevel s, ∀ k, (rawPartnerLevel axes.large i).partner k =
    axes.partner.partner i.1 (rawPartnerFixedIndex D)
  wave : ∀ i : HighLevel s, ∀ a : D.Index,
    x.F.wave (StoredPartnerColumns.count a.2.2) (axes.partner.partner i.1 a) =ᵐ[volume]
      QG.Scalar.Binding.vacancyScalarSector (StoredAngularProfiles.wave D
        (rawStoredEnvelope (τ := τ) P ports design (mass_pos i) a.2.2).envelope (a.1, a.2.1))

/-- The ordinary axis at high mass is the fixed character slice of
the same physical product used for the full partner frame. -/
theorem exists_originalMount (P : PartnerPorts.Data x H F d D) (uniform : uniformFrames μ)
    (hp : 7 * P.C < C) (hd : d.C < C) (hc : max 2 (count + 3) ≤ C / 2)
    (geo : Geometry (s := s) τ C (C / 2))
    (hHard : ∀ m > 0, BodyPlacement.Hard x b m τ C (hard m))
    (V : ∀ i : HighLevel s, MountedLevel (x := x) p (mass s i.1) τ rate count ext bound
      (dimension d i.1))
    (filled : ∀ i k, BodyPlacement.Filling x p (mass s i.1) τ (C / 2) ((V i).vector k))
    (gram : ∀ (i i' : HighLevel s) (k : Fin (dimension d i.1)) (k' : Fin (dimension d i'.1)),
      (i,k.val) ≠ (i',k'.val) → ∀ X Y : Space3,
        ⟪restore x 0 X ((V i).vector k), restore x 0 Y ((V i').vector k')⟫_ℂ = 0) :
    ∃ U : OriginalMount p P τ C rate count ext bound hard, U.level = V := by
  obtain ⟨col, carry, stored⟩ := exists_raw_stored (τ := τ) D P uniform hp hd
  have pos : 0 < C := (mul_pos (by norm_num) (zero_lt_one.trans P.large)).trans hp
  have narrow : C / 2 ≤ C := half_le_self pos.le
  let I (i : HighLevel s) :
      Inputs (x := x) p s d.partner (mass s i.1) τ C (C / 2) (dimension d i.1) :=
    ⟨(V i).vector, hard (mass s i.1), fun _ => col i (rawPartnerFixedIndex D), filled i,
      hHard _ (mass_pos i), fun _ => (stored i _).1, geo.separation i, geo.room i⟩
  let base (j : ℕ) (k : Fin (dimension d j)) : x.H.E :=
    if j = 0 then x.o else if h : threshold s < mass s j then column (I ⟨j,h⟩) k
    else PhysicalLowBodyWave.vector H s x (Nat.pair j k.val)
  have high (j : ℕ) (hj : 0 < j) (hh : threshold s < mass s j) (k : Fin (dimension d j)) :
      base j k = column (I ⟨j,hh⟩) k := by simp only [base, ite_eq_right hj.ne', dite_eq_left hh]
  let large (j : ℕ) (hj : 0 < j) (hh : threshold s < mass s j) :
      BodyPlacement.Large x p s d.partner (mass s j) τ C (base j) :=
    let A := PhysicalLargeBodyProduct.large (I ⟨j,hh⟩) (mass_pos ⟨j,hh⟩).le narrow
    { A with
      whole := fun k => by rw [high j hj hh]; exact A.whole k
      product := fun k => by rw [high j hj hh]; exact A.product k }
  let R : RawPartnerAssembly x p d D τ C (C / 2) base large :=
    { col := col
      carries := carry
      stored := fun i a => (stored i a).1
      sectors := fun i a => (stored i a).2.1
      geometry := geo
      narrow := narrow
      filled := filled
      same := fun i => (V i).gram
      distinct := fun i i' h k k' => by
        have zero := gram i i' k k' (fun he => h (congrArg Prod.fst he)) 0 0
        rw [restore_origin, restore_origin] at zero
        exact zero
      base_partner := fun _ _ => rfl }
  let W : OriginalAxes x H p d D τ C :=
    { Cf := C / 2
      positive := pos
      geometry := geo
      axis := base
      large := large
      partner := R.install
      digit := fun j hj hl k => by simp only [base, ite_eq_right hj.ne', dite_eq_right (not_lt.mpr hl)]
      filled := fun j _ hh => filled ⟨j,hh⟩
      fixed := fun j _ hh => (V ⟨j,hh⟩).fixed
      restored := fun {j j'} _ _ hh hh' k k' ne =>
        gram ⟨j,hh⟩ ⟨j',hh'⟩ k k' (fun h => ne
          (congrArg (fun a : HighLevel s × ℕ => (a.1.val,a.2)) h)) }
  refine ⟨⟨W, rfl, V, hc, hp, hd, fun k => by simp [W, base], ?_, fun _ => rfl,
    fun _ => rfl, ?_, ?_⟩, rfl⟩
  · intro j hl k a
    change R.axis j k a = base j k
    rw [RawPartnerAssembly.axis, dite_eq_right (not_lt.mpr hl)]
  · exact fun i _ => (R.partner_high i _).symm
  · intro i a
    change x.F.wave _ (R.install.partner i.1 a) =ᵐ[volume] _
    rw [R.partner_high i a]
    exact (stored i a).2.2

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
