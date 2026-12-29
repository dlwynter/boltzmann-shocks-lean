import Lean

/-! Compare compiled declarations directly, keeping the challenge separate. -/
open Lean

private def kind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"

-- Internally generated names for anonymous binders contain the module name.
-- Remove just the macro scopes of bound names. Keep all binder annotations,
-- constants, universe levels, projections and variable indices unchanged.
private def clean : Expr → Expr
  | .lam n d b i => .lam n.eraseMacroScopes (clean d) (clean b) i
  | .forallE n d b i => .forallE n.eraseMacroScopes (clean d) (clean b) i
  | .letE n t v b i => .letE n.eraseMacroScopes (clean t) (clean v) (clean b) i
  | .app f a => .app (clean f) (clean a)
  | .mdata m b => .mdata m (clean b)
  | .proj n i b => .proj n i (clean b)
  | e => e

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (spec, _) ← readModuleData (← findOLean `Challenge)
  let mut sol : NameMap ConstantInfo := {}
  for mod in #[`Shock.Plain, `Shock.Sanity, `Shock.Solution] do
    let (data, _) ← readModuleData (← findOLean mod)
    for ci in data.constants do
      sol := sol.insert ci.name ci
  let mut required := [`HardSphereShock.gevrey_decay, `HardSphereShock.analytic_profile]
  let mut checked := 0
  let mut definitions := 0
  let mut targets := 0
  for a in spec.constants do
    let n := a.name
    let some b := sol.find? n | throw (IO.userError s!"Missing solution {n}")
    unless kind a == kind b && a.levelParams == b.levelParams && (clean a.type).equal (clean b.type) do
      throw (IO.userError s!"Different declaration kind, universes or elaborated type at {n}")
    if let .defnInfo x := a then
      let .defnInfo y := b | throw (IO.userError s!"Expected a definition at {n}")
      unless (clean x.value).equal (clean y.value) do
        throw (IO.userError s!"Different definition at {n}")
      definitions := definitions + 1
    if let .thmInfo t := a then
      if t.value.hasSorry then
        IO.println s!"Identical theorem type {n}"
        required := required.erase n
        targets := targets + 1
    checked := checked + 1
  unless required.isEmpty && targets == 21 && checked == 68 && definitions == 31 do
    throw (IO.userError "Unexpected statement coverage")
  IO.println s!"Matched {checked} elaborated declarations, {definitions} definition bodies and all {targets} targets."
