import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardSidesOpen
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardImage
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardImageSplit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedSeparation

/-! Splitting the compact Euler image across a tilted graph and excluding its signed returns. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null (completeIn)
open QG.Scalar.Fields (ZeroPerturbationGerm)
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem zeroGreen_of_noReach_germ {g : Metric4} {φ : Function4} {I : Set ℝ}
    {J W : Source} {retarded : Bool} {p : Four}
    (hGreen : Green c g φ I J W retarded)
    (hSlab : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ I)
    (hNo : ∀ᶠ q : Four in 𝓝 p, ∀ y ∈ locus J,
      ¬ (if retarded then Reaches g I y q else Reaches g I q y)) :
    ZeroPerturbationGerm W p := by
  have hzero : ∀ᶠ q in 𝓝 p, (W.1 q,W.2 q) = 0 := by
    filter_upwards [hSlab,hNo] with q hq hn
    by_contra h
    obtain ⟨y,hy,hreach⟩ := (hGreen.2 q hq).2.2 h
    exact hn y hy hreach
  exact ⟨hzero.mono fun _ h => congrArg Prod.fst h,
    hzero.mono fun _ h => congrArg Prod.snd h⟩

/-- The compact Euler image splits with the original derivative sign. For
all signed Green solutions of the two pieces, the relevant causal returns
vanish as spacetime germs at every positive-radius pre-rim graph ray. -/
theorem seedMaster_wardSides (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let d := P.realize hχ hz
    StationConeControl d →
    ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ O : Set QuotientPoint,
      IsOpen O → O ⊆ d.patch → O ⊆ Ioo 0 (s * P.rim) ×ˢ Ioo 0 P.rim →
      seedMasterRayImage P O ⊆ d.domain → ∀ v : Source,
      MetricSource v.1 → HasCompactSupport v.2 → (∀ n : ℕ, ContDiff ℝ n v.2) →
      locus v ⊆ seedMasterRayImage P O →
      (∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
        ∀ᶠ q in 𝓝 (radialMap P.q (s * (P.rim - r),r) n),
          HasDerivAt (fun a : ℝ => fieldEq c (d.g + a • v.1) (d.field + a • v.2) q) 0 0) →
      ∃ J K : Source, completeIn d J ∧ completeIn d K ∧
        (∀ q : Four, q.1 ∈ d.slab →
          HasDerivAt (fun a : ℝ => fieldEq c (d.g + a • v.1) (d.field + a • v.2) q)
            ((J+K).1 q,(J+K).2 q) 0) ∧
        locus J ⊆ seedMasterRayImage P (seedMasterFutureSide P s O) ∧
        locus K ⊆ seedMasterRayImage P (seedMasterPastSide P s O) ∧
        ∀ R A : Source, Green c d.g d.field d.slab J R true →
          Green c d.g d.field d.slab K A false →
          ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
            ZeroPerturbationGerm R (radialMap P.q (s * (P.rim - r),r) n) ∧
              ZeroPerturbationGerm A (radialMap P.q (s * (P.rim - r),r) n) := by
  intro d hc
  obtain ⟨tSep,htSep,hSep⟩ := P.seedMaster_tiltedSeparation hχ hz hc
  obtain ⟨tDate,htDate,hDate⟩ := P.seedMaster_tiltedDate
  refine ⟨min tSep tDate,lt_min htSep htDate,?_⟩
  intro s hs O hO hPatch hStrip hDomain v hv hCompact hSmooth hLocus hGraph
  have hsSep : s ∈ Ioc 0 tSep := ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have hsDate : s ∈ Ioc 0 tDate := ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  let graph (r : ℝ) (n : Space3) := radialMap P.q (s * (P.rim - r),r) n
  let U := seedMasterRayImage P (seedMasterFutureSide P s O)
  let V := seedMasterRayImage P (seedMasterPastSide P s O)
  have hDateNear (r : ℝ) (hr : r ∈ Ioo 0 P.rim) (n : Space3) :
      ∀ᶠ q : Four in 𝓝 (graph r n), q.1 ∈ d.slab := by
    have hGraphDate : (graph r n).1 ∈ d.slab :=
      P.date _ (((hDate s hsDate).1 r (Ioo_subset_Icc_self hr)).1)
    exact (d.regular.1.preimage continuous_fst).mem_nhds hGraphDate
  have hU : IsOpen U := seedMasterRayImage_open P hχ hz
    (seedMasterFutureSide_open P s hO) (fun _ hp => hPatch hp.1)
  have hV : IsOpen V := seedMasterRayImage_open P hχ hz
    (seedMasterPastSide_open P s hO) (fun _ hp => hPatch hp.1)
  have hUV : Disjoint U V := seedMasterRayImage_strictSides_disjoint P hχ hz s hPatch
  obtain ⟨E,hE,hEV,hDer⟩ :=
    seedMaster_fieldEq_complete_image d v hv hCompact hSmooth (hLocus.trans hDomain)
  have hOffGraph (r : ℝ) (hr : r ∈ Ioo 0 P.rim) (n : Space3) (hn : ‖n‖ = 1) :
      graph r n ∉ locus E := by
    have hz : ∀ᶠ q : Four in 𝓝 (graph r n), (E.1 q,E.2 q) = 0 := by
      filter_upwards [hDateNear r hr n,hGraph r hr n hn] with q hq hZ
      exact (hDer q hq).unique hZ
    intro hy
    rcases hy with hy | hy
    · exact (notMem_tsupport_iff_eventuallyEq.mpr
        (hz.mono fun _ h => congrArg Prod.fst h)) hy
    · exact (notMem_tsupport_iff_eventuallyEq.mpr
        (hz.mono fun _ h => congrArg Prod.snd h)) hy
  have hCover : locus E ⊆ U ∪ V := by
    intro y hy
    obtain ⟨p,hp,n,hn,hyn⟩ := hLocus (hEV hy)
    rcases lt_trichotomy p.1 (s * (P.rim - p.2)) with h | h | h
    · exact Or.inl ⟨p,⟨hp,h⟩,n,hn,hyn⟩
    · have hEq : p = (s * (P.rim - p.2),p.2) := Prod.ext h rfl
      have hyGraph : y = graph p.2 n := hyn.trans (congrArg (fun p => radialMap P.q p n) hEq)
      exact (hOffGraph p.2 (hStrip hp).2 n hn (hyGraph ▸ hy)).elim
    · exact Or.inr ⟨p,⟨hp,h⟩,n,hn,hyn⟩
  obtain ⟨J,K,hSum,hJ,hK,hJSide,hKSide⟩ :=
    seedMaster_completeIn_disjoint_open_split hE hCover hUV hU hV
  refine ⟨J,K,hJ,hK,?_,hJSide,hKSide,?_⟩
  · intro q hq
    rw [← hSum]
    exact hDer q hq
  · intro R A hR hA r hr n hn
    have hJCompact : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
    have hKCompact : IsCompact (locus K) := hK.1.1.1.union hK.1.2.1
    have hJNo : ∀ᶠ w in 𝓝 (graph r n), ∀ y ∈ locus J, ¬ Reaches d.g d.slab y w :=
      (hSep s hsSep (locus J) hJCompact).1 (fun y hy => by
        obtain ⟨p,hp,m,hm,hym⟩ := hJSide hy
        exact ⟨p,hStrip hp.1,m,hm,hym,hp.2⟩) r hr n hn
    have hKNo : ∀ᶠ w in 𝓝 (graph r n), ∀ y ∈ locus K, ¬ Reaches d.g d.slab w y :=
      (hSep s hsSep (locus K) hKCompact).2 (fun y hy => by
        obtain ⟨p,hp,m,hm,hym⟩ := hKSide hy
        exact ⟨p,hStrip hp.1,m,hm,hym,hp.2⟩) r hr n hn
    exact ⟨zeroGreen_of_noReach_germ hR (hDateNear r hr n) hJNo,
      zeroGreen_of_noReach_germ hA (hDateNear r hr n) hKNo⟩

end QG.Scalar.Measurements.Stations
