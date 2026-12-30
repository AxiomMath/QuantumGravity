import QG.Scalar.Integration.Emission.RegisteredPolygonTransport
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedDepths

/-! Transport raw polygon copies to a live table with the same original data. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open Canonical.BH.IdleLaw (Feed Live Table)
open Canonical.EmissionSpace (Copies)

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {U : Iso x.H x.H}

private theorem transport_copy
    {s t : ScalarModel.BH.IdleLaw.Setting} {μ ν : Measure Mat3} {image image' : Shape41 → Order}
    {A : Chart s μ image} {A' : Chart t ν image'}
    {p : Packed s} {p' : Packed t} {m : Mesh s} {m' : Mesh t}
    {M : Shapes A p} {M' : Shapes A' p'}
    {n n' : ℕ} {τ τ' C C' : ℝ}
    (L : Copies QG.Scalar.Binding.radiusCalibration n τ C m M U)
    (hs : s = t) (hμ : μ = ν) (hImage : image = image')
    (hn : n = n') (hτ : τ = τ') (hC : C = C')
    (hA : HEq A A') (hm : HEq m m') (hp : HEq p p') (hM : HEq M M') :
    ∃ L' : Copies QG.Scalar.Binding.radiusCalibration n' τ' C' m' M' U,
      ∀ d, L'.generators d = L.generators d := by
  subst t ν image' n' τ' C'
  have hChart := eq_of_heq hA
  subst A'
  have hMesh := eq_of_heq hm
  subst m'
  have hPacked := eq_of_heq hp
  subst p'
  have hShapes := eq_of_heq hM
  subst M'
  exact ⟨L, fun _ => rfl⟩

variable {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
    {Y : Canonical.BH.System w f J H} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N) (T : Table Y) (G : ∀ t : Live Y, Feed QG.Scalar.Binding.radiusCalibration (T.atKey t))
    (e : D.Key ≃ Live Y)

/-- Agreement of the data indexing the original copy at each live key. -/
structure ReindexData : Prop where
  setting : ∀ q, D.s q = (e q).val
  measure : ∀ q, D.μ q = (T.atKey (e q)).frame.μ
  image : ∀ q, QG.Scalar.Microscopic.PhysicalPolygonMirror.shape = (T.atKey (e q)).image
  initial : ∀ q, D.initial q = (T.atKey (e q)).initial
  trim : ∀ q, D.τ q = (G (e q)).bodies.τ
  price : ∀ q, D.C q = (G (e q)).bodies.C
  chart : ∀ q, HEq (D.chart q) (T.atKey (e q)).polygonChart
  mesh : ∀ q, HEq (D.mesh q) (T.atKey (e q)).d
  packed : ∀ q, HEq (D.packed q) (T.atKey (e q)).packed
  shapes : ∀ q, HEq (D.shapes q) (T.atKey (e q)).polygonShapes

/-- Agreement of the original data and of the shift on the slots preserves all generators. -/
theorem reindexCopies (same : ReindexData D T G e) (U : Iso x.H x.H)
    (h : ∀ d j v, v ∈ D.slots d j → U v = IZ v) :
    ∃ copies : ∀ t : Live Y, Copies QG.Scalar.Binding.radiusCalibration (T.atKey t).initial
        (G t).bodies.τ (G t).bodies.C (T.atKey t).d (T.atKey t).polygonShapes U,
      (∀ q d, (copies (e q)).generators d = (D.copies q).generators d) ∧
      QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := T) (feed := G) copies = D.waves := by
  have atKey (t : Live Y) :
      ∃ L : Copies QG.Scalar.Binding.radiusCalibration (T.atKey t).initial
          (G t).bodies.τ (G t).bodies.C (T.atKey t).d (T.atKey t).polygonShapes U,
        ∀ d, L.generators d = (D.copies (e.symm t)).generators d := by
    obtain ⟨q, rfl⟩ := e.surjective t
    rw [e.symm_apply_apply]
    obtain ⟨L, hL⟩ := transport_copy (D.withShift U h q) (same.setting q) (same.measure q)
      (same.image q) (same.initial q) (same.trim q) (same.price q) (same.chart q)
      (same.mesh q) (same.packed q) (same.shapes q)
    exact ⟨L, fun d => (hL d).trans (D.withShift_generators U h q d)⟩
  let copies := fun t => Classical.choose (atKey t)
  have keywise (q : D.Key) (d : ℕ) :
      (copies (e q)).generators d = (D.copies q).generators d := by
    calc
      _ = (D.copies (e.symm (e q))).generators d := Classical.choose_spec (atKey (e q)) d
      _ = _ := congrArg (fun k : D.Key => (D.copies k).generators d) (e.symm_apply_apply q)
  refine ⟨copies, keywise, ?_⟩
  funext d j
  ext v
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨q, rfl⟩ := e.surjective t
    exact ⟨q, (same.setting q).symm ▸ ht, keywise q d ▸ hv⟩
  · rintro ⟨q, hq, hv⟩
    exact ⟨e q, same.setting q ▸ hq, (keywise q d).symm ▸ hv⟩

end QG.Scalar.Integration.RegisteredEmission.RawCopies
