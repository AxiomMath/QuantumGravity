import Mathlib.Tactic.Core

/-! Specialize the signed history to a trial with the paid aperture. The three radial
profile identities give the corresponding projections of the profile equality. -/

namespace QG.Scalar.Dynamics.Radiation.Aperture

open Lean Elab Term

private structure Replay where
  seen : NameSet := {}
  terms : NameMap Expr := {}
  variables : Array Expr := #[]
  bindings : Array (Name × Expr × Expr) := #[]

private def stageRecord := `QG.Scalar.Scattering.EinsteinStages

private def radialProjections (target : Name) (e : Expr) : Expr :=
  e.replace fun t => do
    guard (t.isAppOfArity ``congrArg 6)
    let h := t.appArg!
    guard (h.isAppOf (stageRecord ++ `profiles))
    let projection ← t.appFn!.appArg!.constName?
    guard (projection.getPrefix == `QG.Canonical.CellRegion.Profiles)
    guard ([`step, `turn, `lambda].contains projection.getString!.toName)
    return mkAppN (mkConst (target.str projection.getString!)) h.getAppArgs

private def Replay.substitute (s : Replay) (e : Expr) : Expr :=
  let e' := e.replace fun t => t.constName?.bind s.terms.find?
  e'.abstract s.variables

private def Replay.visit (env : Environment) (first : Nat) (options : NameMap Name)
    (depth : Nat) (src : Name) : StateT Replay TermElabM Unit := do
  unless (← get).seen.contains src do
    let some idx := env.getModuleIdxFor? src | return
    if idx.toNat < first then return
    modify fun s => { s with seen := s.seen.insert src }
    if let some dest := options.find? src then
      modify fun s => { s with terms := s.terms.insert src (mkConst dest) }
      return
    if let some base := options.find? src.getPrefix then
      let dest := src.replacePrefix src.getPrefix base
      if (env.isProjectionFn src || env.isConstructor src) && env.contains dest then
        modify fun s => { s with terms := s.terms.insert src (mkConst dest) }
        return
    let info ← getConstInfo src
    let some value := info.value? true | return
    let value := radialProjections ((options.find? stageRecord).getD stageRecord) value
    let names := info.type.getUsedConstants ++ value.getUsedConstants
    match depth with
    | 0 => throwError "trial dependency depth exceeded at {src}"
    | depth+1 =>
      for name in names do
        Replay.visit env first options depth name
    let s ← get
    if names.any s.terms.contains then
      unless info.levelParams.isEmpty do
        throwError "explicit specialization required for {src}"
      let witness := mkFVar (← mkFreshFVarId)
      let binding := (src, s.substitute info.type, s.substitute value)
      set { s with
        terms := s.terms.insert src witness
        variables := s.variables.push witness
        bindings := s.bindings.push binding }

scoped syntax "trial_proof% " ident " [" (ident " ↦ " ident),+ "]" : term

elab_rules : term
  | `(trial_proof% $source:ident [$[$old:ident ↦ $new:ident],*]) => do
    let env ← getEnv
    let some idx := env.getModuleIdxFor? stageRecord | throwError "missing stage record"
    let src ← realizeGlobalConstNoOverloadWithInfo source
    let mut replacements : NameMap Name := {}
    for a in old, b in new do
      replacements := replacements.insert (← realizeGlobalConstNoOverloadWithInfo a)
        (← realizeGlobalConstNoOverloadWithInfo b)
    let (_,s) ← (Replay.visit env idx.toNat replacements 512 src).run {}
    let some term := s.terms.find? src | throwError "proof does not use the trial"
    return s.bindings.foldr (fun (name, type, value) body => mkLet name type value body)
      (term.abstract s.variables)

end QG.Scalar.Dynamics.Radiation.Aperture
