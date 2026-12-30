import QG.Scalar.Integration.Calibration.RegisteredPhysicalPathReset
import QG.Scalar.Integration.Operations.CommandGraphRegistration
import QG.Scalar.Laboratory.Resets.PathResetOrdinaryChart
import QG.Scalar.Laboratory.Resets.SelectedResetJoined

/-! Identify a prefix-coordinate reset with the native reset on the same carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.Paths Oscillator Recognition Witness Approximation
open Canonical Canonical.Admission QG.Scalar.Laboratory

private theorem lift_unitaryOp_eq {H S Y : Hilbert} (F : Split H S Y) (U : Unitary H H) :
    F.left.pull (unitaryOp U) = unitaryOp (pathLiftRotation F U) := by
  apply onTotal (pairTotal F)
  rintro ⟨a,s⟩
  rw [F.first]
  exact (pathLiftRotation_pair F U a s).symm

private theorem pairWith_adjoint_lift {H S Y : Hilbert} (G : Split H S Y) (U : Unitary H H)
    (s : S.E) (y : Y.E) :
    (pairWith G s).adjoint (pathLiftRotation G U y) = U ((pairWith G s).adjoint y) := by
  let V := pathLiftRotation G U
  apply ext_inner_left ℂ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪G.pair a s, V y⟫_ℂ = ⟪a, U ((pairWith G s).adjoint y)⟫_ℂ
  have hpair : V (G.pair (U.symm a) s) = G.pair a s := by
    rw [pathLiftRotation_pair, U.apply_symm_apply]
  calc
    _ = ⟪G.pair (U.symm a) s, y⟫_ℂ := by rw [← hpair, V.inner_map_map]
    _ = ⟪U.symm a, (pairWith G s).adjoint y⟫_ℂ :=
      ((pairWith G s).adjoint_inner_right (U.symm a) y).symm
    _ = _ := by rw [← U.inner_map_map, U.apply_symm_apply]

private theorem sameWeyl_sandwich_scalar {n : ℕ} {S T Y : Hilbert}
    (F : Split (oscillatorSpace n) S Y) (G : Split (oscillatorSpace n) T Y)
    (hW : ∀ q p : Coord n,
      F.left.pull (unitaryOp (weylCoord 1 q p)) = G.left.pull (unitaryOp (weylCoord 1 q p)))
    (s : S.E) (t : T.E) :
    ∃ c : ℂ, ∀ a : Osc n, (pairWith G t).adjoint (F.pair a s) = c • a := by
  let Z : Op (oscillatorSpace n) := (pairWith G t).adjoint.comp (pairWith F s)
  apply weylCoord_commutant Z
  intro q p a
  let W : Unitary (oscillatorSpace n) (oscillatorSpace n) := weylCoord 1 q p
  have hL : pathLiftRotation F W = pathLiftRotation G W := by
    apply LinearIsometryEquiv.ext
    intro y
    exact DFunLike.congr_fun ((lift_unitaryOp_eq F W).symm.trans
      ((hW q p).trans (lift_unitaryOp_eq G W))) y
  let a' : (oscillatorSpace n).E := a
  change (pairWith G t).adjoint (F.pair (W a') s) =
    W ((pairWith G t).adjoint (F.pair a' s))
  rw [← pathLiftRotation_pair F W a' s, hL, pairWith_adjoint_lift]

/-- Equal embedded Weyl operators determine the same lifted rotation on
the complete carrier. The right factors may be different Hilbert spaces. -/
theorem pathLiftRotation_eq_of_same_weyls {n : ℕ} {S T Y : Hilbert}
    (F : Split (oscillatorSpace n) S Y) (G : Split (oscillatorSpace n) T Y)
    (hW : ∀ q p : Coord n,
      F.left.pull (unitaryOp (weylCoord 1 q p)) = G.left.pull (unitaryOp (weylCoord 1 q p)))
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) :
    pathLiftRotation F U = pathLiftRotation G U := by
  apply unitaryOnTotal (pairTotal F)
  rintro ⟨a,s⟩
  let y := F.pair (U a) s
  let z := pathLiftRotation G U (F.pair a s)
  rw [pathLiftRotation_pair]
  change y = z
  have h (b : (oscillatorSpace n).E) (t : T.E) : ⟪G.pair b t, y⟫_ℂ = ⟪G.pair b t, z⟫_ℂ := by
    obtain ⟨c,hc⟩ := sameWeyl_sandwich_scalar F G hW s t
    change ⟪pairWith G t b, y⟫_ℂ = ⟪pairWith G t b, z⟫_ℂ
    rw [← (pairWith G t).adjoint_inner_right b y, ← (pairWith G t).adjoint_inner_right b z,
      show (pairWith G t).adjoint y = c • U a from hc (U a)]
    have hz : (pairWith G t).adjoint z = c • U a := by
      change (pairWith G t).adjoint (pathLiftRotation G U (F.pair a s)) = _
      rw [pairWith_adjoint_lift]
      have hca : (pairWith G t).adjoint (F.pair a s) = c • a := hc a
      rw [hca, map_smul]
    rw [hz]
  have hOp : innerSL ℂ y = innerSL ℂ z := by
    apply onTotal (pairTotal G)
    rintro ⟨b,t⟩
    exact (inner_conj_symm _ _).symm.trans (by
      rw [h b t]
      exact inner_conj_symm _ _)
  exact ext_inner_right ℂ fun a => DFunLike.congr_fun hOp a


open private pathRot pathAngles from QG.Scalar.Laboratory.Paths.PathPhysicalRotation
open private selectResetCoordinates from QG.Scalar.Laboratory.Resets.SelectedResetRotation
open private joinCoord_onto from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

private theorem prefixedSplit_exists {A B C H Y K : Hilbert}
    (P : Split A B H) (F : Split H C Y) (Q : Split B C K) :
    ∃ G : Split A K Y, ∀ a b c, G.pair a (Q.pair b c) = F.pair (P.pair a b) c := by
  obtain ⟨Z,⟨D⟩⟩ := hasSplit A K
  let f := fun z : A.E × B.E × C.E => F.pair (P.pair z.1 z.2.1) z.2.2
  let g := fun z : A.E × B.E × C.E => D.pair z.1 (Q.pair z.2.1 z.2.2)
  have hg : Total g := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (pathTripleTotal Q (Records.swapLegs D))).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨b,c,a⟩,rfl⟩
    exact ⟨(a,b,c),rfl⟩
  obtain ⟨V,hV⟩ := totalEquiv (pathTripleTotal P F) hg (by
    ext x y
    simp only [g,Matrix.gram_apply,F.inner,P.inner,D.inner,Q.inner]
    ring)
  exact ⟨Records.transportSplit D V, fun a b c =>
    V.symm_apply_eq.mpr (hV (a,b,c)).symm⟩

private theorem prefixedSplit_pulls {A B C H Y K : Hilbert}
    (P : Split A B H) (F : Split H C Y) (Q : Split B C K) (G : Split A K Y)
    (hG : ∀ a b c, G.pair a (Q.pair b c) = F.pair (P.pair a b) c) (U : Op A) :
    G.left.pull U = F.left.pull (P.left.pull U) := by
  apply onTotal (pathTripleTotal P F)
  rintro ⟨a,b,c⟩
  rw [← hG a b c, G.first, hG (U a) b c, hG a b c, F.first, P.first]

private theorem prefixedSplit_rotation {A B C H Y K : Hilbert}
    (P : Split A B H) (F : Split H C Y) (Q : Split B C K) (G : Split A K Y)
    (hG : ∀ a b c, G.pair a (Q.pair b c) = F.pair (P.pair a b) c) (U : Unitary A A) :
    pathLiftRotation G U = pathLiftRotation F (pathLiftRotation P U) := by
  apply LinearIsometryEquiv.ext
  intro y
  have h := prefixedSplit_pulls P F Q G hG (unitaryOp U)
  rw [lift_unitaryOp_eq, lift_unitaryOp_eq, lift_unitaryOp_eq] at h
  exact DFunLike.congr_fun h y

abbrev selectedPrefixInsert {n : ℕ} (i : Fin 4 ↪ Fin n) (q : Coord (4+4)) :
    Coord (n+4) :=
  selectResetCoordinates i (joinCoord q (0 : Coord (n-4)))

variable {c : Constants} {x : Realized c} {S T Y : Hilbert}
  (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
  (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))

set_option backward.isDefEq.respectTransparency false in
/-- The selected prefix rotation on the original joint carrier agrees
with its native reset when the tested eight coordinate Weyls have the
same pullbacks. All unused prefix coordinates and both spectator spaces
are retained. -/
theorem pathPhysicalRotation_eq_selectedPrefix {n : ℕ} (i : Fin 4 ↪ Fin n)
    (P : Split (oscillatorSpace (n+4)) T Y)
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    (hW : ∀ q p : Coord (4+4),
      P.left.pull (unitaryOp (weylCoord 1 (selectedPrefixInsert i q) (selectedPrefixInsert i p))) =
        (pathRebracket F J D).left.pull (unitaryOp (weylCoord 1 q p)))
    (θ : Paths.Slot → ℝ) :
    pathPhysicalRotation F J D θ =
      pathLiftRotation P (coordinateUnitary (selectedResetRotation i (pathAngles θ))) := by
  obtain ⟨C,hCV,hCW⟩ := joinWeyl_split_dims n 4
  obtain ⟨A,_,hAW,hRot⟩ := selectedReset_joined i C hCV hCW D hV hD
  let R := pathRebracket A C D
  obtain ⟨K,⟨Q⟩⟩ := hasSplit (oscillatorSpace (n-4)) T
  obtain ⟨G,hG⟩ := prefixedSplit_exists R P Q
  have hEmbed (q p : Coord (4+4)) :
      R.left.pull (unitaryOp (weylCoord 1 q p)) =
        unitaryOp (weylCoord 1 (selectedPrefixInsert i q) (selectedPrefixInsert i p)) := by
    obtain ⟨q,u,rfl⟩ := joinCoord_onto q
    obtain ⟨p,v,rfl⟩ := joinCoord_onto p
    let W := fun (q p : Coord 4) => unitaryOp (H := oscillatorSpace 4) (weylCoord 1 q p)
    have h := pathRebracket_product A C D (W q p) (W u v) 1
    have hzero : unitaryOp (H := oscillatorSpace (n-4)) (weylCoord 1 0 0) = 1 := by
      ext z
      exact weylCoord_zero 1 z
    have hA := hAW q p 0 0
    dsimp only at hA
    rw [hzero, A.right.total, mul_one] at hA
    change R.left.pull (D.left.pull (W q p) * D.right.pull (W u v)) * R.right.pull 1 =
      C.left.pull (A.left.pull (W q p) * A.right.pull 1) * C.right.pull (W u v) at h
    simp only [W] at h
    rw [hD q p u v, R.right.total, mul_one, A.right.total, mul_one, hA, hCW] at h
    rw [h]
    unfold selectedPrefixInsert
    rw [selectResetCoordinates_join, selectResetCoordinates_join]
  have hNative : pathPhysicalRotation F J D θ = pathLiftRotation G (pathRot θ) := by
    apply pathLiftRotation_eq_of_same_weyls
    intro q p
    rw [prefixedSplit_pulls R P Q G hG, hEmbed, hW]
  rw [hNative, prefixedSplit_rotation R P Q G hG]
  rw [hRot]
  rfl


private theorem jointPrefixSplit_exists {M N S H K Y : Hilbert}
    (E : Split M S H) (J : Split H N Y) (C : Split M N K) :
    ∃ P : Split K S Y, ∀ a s b, P.pair (C.pair a b) s = J.pair (E.pair a s) b := by
  obtain ⟨Z,⟨Q⟩⟩ := hasSplit K S
  let f := fun z : M.E × S.E × N.E => J.pair (E.pair z.1 z.2.1) z.2.2
  let g := fun z : M.E × S.E × N.E => Q.pair (C.pair z.1 z.2.2) z.2.1
  have hg : Total g := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (pathTripleTotal C Q)).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨a,b,s⟩,rfl⟩
    exact ⟨(a,s,b),rfl⟩
  obtain ⟨V,hV⟩ := totalEquiv (pathTripleTotal E J) hg (by
    ext v w
    simp only [g, Matrix.gram_apply, E.inner, J.inner, C.inner, Q.inner]
    ring)
  exact ⟨Records.transportSplit Q V, fun a s b =>
    V.symm_apply_eq.mpr (hV (a,s,b)).symm⟩

private theorem jointPrefixSplit_pulls {M N S H K Y : Hilbert}
    (E : Split M S H) (J : Split H N Y) (C : Split M N K) (P : Split K S Y)
    (hP : ∀ a s b, P.pair (C.pair a b) s = J.pair (E.pair a s) b)
    (A : Op M) (B : Op N) :
    P.left.pull (C.left.pull A * C.right.pull B) =
      J.left.pull (E.left.pull A) * J.right.pull B := by
  apply onTotal (pathTripleTotal E J)
  rintro ⟨a,s,b⟩
  calc
    _ = P.pair (C.pair (A a) (B b)) s := by
      rw [← hP a s b, P.first, mul_apply_eq_comp, C.second, C.first]
    _ = _ := by rw [hP, mul_apply_eq_comp, J.second, J.first, E.first]

set_option backward.isDefEq.respectTransparency false in
/-- A physical prefix carrying the four reset Weyls determines the full
joint prefix presentation. The native memory split and the auxiliary
memory in the joint carrier are the original ones. -/
theorem pathPhysicalRotation_exists_prefix_of_fieldWeyls {n : ℕ} (i : Fin 4 ↪ Fin n)
    (E : Split (oscillatorSpace n) T x.H)
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    (hField : ∀ q p : Coord 4,
      E.left.pull (unitaryOp (weylCoord 1 (selectFieldCoordinates i (joinCoord q 0))
        (selectFieldCoordinates i (joinCoord p 0)))) =
        F.left.pull (unitaryOp (weylCoord 1 q p))) :
    ∃ P : Split (oscillatorSpace (n+4)) T Y,
      (∀ q p : Coord (4+4),
        P.left.pull (unitaryOp (weylCoord 1 (selectedPrefixInsert i q) (selectedPrefixInsert i p))) =
          (pathRebracket F J D).left.pull (unitaryOp (weylCoord 1 q p))) ∧
      ∀ θ : Paths.Slot → ℝ, pathPhysicalRotation F J D θ =
        pathLiftRotation P (coordinateUnitary (selectedResetRotation i (pathAngles θ))) := by
  obtain ⟨C,_,hCW⟩ := joinWeyl_split_dims n 4
  obtain ⟨P,hP⟩ := jointPrefixSplit_exists E J C
  have hMatch (q p : Coord (4+4)) :
      P.left.pull (unitaryOp (weylCoord 1 (selectedPrefixInsert i q) (selectedPrefixInsert i p))) =
        (pathRebracket F J D).left.pull (unitaryOp (weylCoord 1 q p)) := by
    obtain ⟨q,u,rfl⟩ := joinCoord_onto q
    obtain ⟨p,v,rfl⟩ := joinCoord_onto p
    let Q := selectFieldCoordinates i (joinCoord q 0)
    let W := selectFieldCoordinates i (joinCoord p 0)
    unfold selectedPrefixInsert
    rw [selectResetCoordinates_join, selectResetCoordinates_join]
    change P.left.pull (unitaryOp (weylCoord 1 (joinCoord Q u) (joinCoord W v))) = _
    let A' : Op (oscillatorSpace n) := unitaryOp (weylCoord 1 Q W)
    let B' : Op pathMemory := unitaryOp (weylCoord 1 u v)
    calc
      _ = P.left.pull (C.left.pull A' * C.right.pull B') :=
        congrArg P.left.pull (hCW Q W u v).symm
      _ = J.left.pull (E.left.pull A') * J.right.pull B' :=
        jointPrefixSplit_pulls E J C P hP A' B'
      _ = J.left.pull (F.left.pull (unitaryOp (weylCoord 1 q p))) * J.right.pull B' := by
        have h : E.left.pull A' = F.left.pull (unitaryOp (weylCoord 1 q p)) := hField q p
        rw [h]
      _ = _ := by
        have h := pathRebracket_product F J D (unitaryOp (weylCoord 1 q p)) B' 1
        have hD' : D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull B' =
            unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)) := hD q p u v
        rw [F.right.total, (pathRebracket F J D).right.total, mul_one, mul_one, hD'] at h
        exact h.symm
  exact ⟨P,hMatch,pathPhysicalRotation_eq_selectedPrefix F J D i P hD hV hMatch⟩

section Registered

open Boson Records
open scoped ENNReal

/-- Lift the ordinary selected rotation with the untouched full spectator. -/
def selectedPathRotation {n : ℕ} {T Y : Hilbert} (i : Fin 4 ↪ Fin n)
    (P : Split (oscillatorSpace (n+4)) T Y) (θ : Paths.Slot → ℝ) : Unitary Y Y :=
  pathLiftRotation P (coordinateUnitary (selectedResetRotation i (pathAngles θ)))

private theorem rotation_comoving_budget {c : Constants} {x : Realized c}
    {l : Paths.Layout} {r L B : ℝ} (R : Paths.Reset l r c)
    {Y : Hilbert} (J : Split x.H pathMemory Y) (U : Unitary Y Y) (ρ : State x.H)
    (hρ : Reduced (pullOp U ∘ J.left.pull) (pathResetStart R J) ρ)
    (energy : ∀ b > (0 : ℝ), ENNReal.ofReal
      (ev (U (J.pair x.o (pathPacketVector R)))
        (J.left.pull (pullOp (x.J.symm.trans (x.F.scaling L).symm) (x.F.energy.bounded (cost b))))).re
      ≤ ENNReal.ofReal B) :
    (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal B := by
  change (⨆ b : {b : ℝ // 0 < b}, ENNReal.ofReal
    ((inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).read (x.F.energy.bounded (cost b))).re) ≤ _
  apply iSup_le
  intro b
  have hRead (A : Op x.H) :
      ρ.read A = ev (U (J.pair x.o (pathPacketVector R))) (J.left.pull A) := by
    rw [hρ, Function.comp_apply, pathResetStart_read]
    let v := J.pair x.o (pathPacketVector R)
    change ⟪v, U.symm (J.left.pull A (U v))⟫_ℂ = ⟪U v, J.left.pull A (U v)⟫_ℂ
    rw [← U.inner_map_map v, U.apply_symm_apply]
  rw [pushed, hRead]
  exact energy b b.property

def selectedResetRequest {c : Constants} {x : Realized c}
    {l : Paths.Layout} {r L : ℝ} {w : Field x} {R : Paths.Reset l r c}
    (s : Canonical.Paths.Stored w R L) (start : State s.H)
    (U : (Paths.Slot → ℝ) → Unitary s.H s.H) (stock : State x.H)
    (channel : Channel x.H s.H) (clock : Spectrum s.H) : Request x.H :=
  fieldRequest (ground x) channel clock [] (PathAccess.resetPeak s start U).toReal
    (stateMean stock x.D.energy - stateMean (ground x) x.D.energy)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected graph row, channel and energy probes give the reached
native blank and the originally specified stock on that very request. -/
theorem registeredSelectedReset_reached {c : Constants} {base : Realized c} {ι : Type*}
    (owner : Command → ι) (program : ι → CommandProgram base)
    {l : Paths.Layout} {r L : ℝ} (R : Paths.Reset l r c)
    (w : Field (CommandProgram.registeredCut owner program))
    {S T Y : Hilbert}
    (F : Split pathMemory S (CommandProgram.registeredCut owner program).H)
    (J : Split (CommandProgram.registeredCut owner program).H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    {n : ℕ} (i : Fin 4 ↪ Fin n) (P : Split (oscillatorSpace (n+4)) T Y)
    (hW : ∀ q p : Coord (4+4),
      P.left.pull (unitaryOp (weylCoord 1 (selectedPrefixInsert i q) (selectedPrefixInsert i p))) =
        (pathRebracket F J D).left.pull (unitaryOp (weylCoord 1 q p)))
    (stock : State (CommandProgram.registeredCut owner program).H)
    (hStock : Reduced J.left.pull (pathStored_of_field_split w R F J he).blank stock)
    (channel : Channel (CommandProgram.registeredCut owner program).H Y) (clock : Spectrum Y)
    (channelLaw : ∀ A, channel.pull A = (partialExpectation J (pathPacketState R)).pull
      (pullOp (selectedPathRotation i P Gate.resetEndpoint) A))
    (grant : CommandProgram.graph owner program (PathAccess.resetCommand R L)
      (selectedResetRequest (x := CommandProgram.registeredCut owner program)
        (pathStored_of_field_split w R F J he) (pathResetStart R J)
        (selectedPathRotation i P) stock channel clock))
    (sectors : Sectors (CommandProgram.registeredCut owner program).H)
    (hF : (CommandProgram.registeredCut owner program).F = sectors.fock c.hbar)
    {B C : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (form :
      let x := CommandProgram.registeredCut owner program
      ∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (x.J v)) ≤
        ENNReal.ofReal C * (∫⁻ e, ENNReal.ofReal e ∂x.F.energy.law v))
    (energy :
      let x := CommandProgram.registeredCut owner program
      ∀ θ ∈ Gate.resetAngles, ∀ b > (0 : ℝ),
        ENNReal.ofReal (ev (selectedPathRotation i P θ (J.pair x.o (pathPacketVector R)))
          (J.left.pull (pullOp (x.J.symm.trans (x.F.scaling L).symm)
            (x.F.energy.bounded (cost b))))).re ≤ ENNReal.ofReal B)
    (installed : OperatedLimits.Installed (CommandProgram.registeredRule owner program)) :
    let x := CommandProgram.registeredCut owner program
    let rule := CommandProgram.registeredRule owner program
    let s := pathStored_of_field_split w R F J he
    let req := selectedResetRequest s (pathResetStart R J) (selectedPathRotation i P) stock channel clock
    ReachedAccess rule (PathAccess.resetCommand R L) req 0 (ground x) 0 ∧
      Reduced (req.proposed.event 0 Set.univ).pull (ground x) s.blank ∧
      Reduced ((req.proposed.event 0 Set.univ).pull ∘ J.left.pull) (ground x) stock ∧
      MeanBound stock x.D.energy (C * B / L) := by
  intro x rule s req
  let start := pathResetStart (x := x) R J
  let U := selectedPathRotation i P
  have hU : pathPhysicalRotation F J D = U :=
    funext (pathPhysicalRotation_eq_selectedPrefix F J D i P hD hV hW)
  have hEndpoint : Reduced (pullOp (U Gate.resetEndpoint)) start s.blank := by
    rw [← hU]
    exact pathPhysicalRotation_endpoint w R F J D he hD hV
  have hPull (A : Op Y) : (req.proposed.event 0 Set.univ).pull A =
      (partialExpectation J (pathPacketState R)).pull (pullOp (U Gate.resetEndpoint) A) :=
    (channelPull (fun _ : Record => channel) (fun _ _ => measurable_const) 0 A).trans (channelLaw A)
  have hBlank : Reduced (req.proposed.event 0 Set.univ).pull (ground x) s.blank := fun A =>
    (hEndpoint A).trans ((pathResetStart_reduced R J _).trans (congrArg (ground x).read (hPull A).symm))
  have hAngles : Gate.resetEndpoint ∈ Gate.resetAngles := by
    intro j
    change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
    exact ⟨by positivity, le_rfl⟩
  have hMarginal : Reduced (pullOp (U Gate.resetEndpoint) ∘ J.left.pull) start stock :=
    fun A => (hStock A).trans (hEndpoint _)
  have hBudget := rotation_comoving_budget R J (U Gate.resetEndpoint) stock hMarginal
    (energy Gate.resetEndpoint hAngles)
  exact ⟨ReachedAccess.ofAnswer ((CommandProgram.registeredRule_grant owner program).mpr grant) installed,
    hBlank, fun A => (hStock A).trans (hBlank _),
    physicalMeanBound_of_cut sectors hF hL hB hC form stock hBudget⟩

end Registered

end QG.Scalar.Integration
