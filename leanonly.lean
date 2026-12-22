import Lean
/-!
# leanonly: the only source of verdicts in the lean4-only skill

Run it with Lean itself (no Python, no other software):

  lean --run leanonly.lean new DIR NAME [--mathlib]     make a project
  lean --run leanonly.lean library                      show the shared Mathlib copies in ~/Lean
  lean --run leanonly.lean inventory PAPER.tex [OUT]    list the numbered results of a paper
  lean --run leanonly.lean verify [--no-second-kernel]  build, re-check, print verdicts, write the report
  lean --run leanonly.lean report                       rebuild the report without replaying unchanged proofs
  lean --run leanonly.lean bundle [--draft]             verify, then build the zip for readers and GitHub
  lean --run leanonly.lean sign ID ... | --all          record that the user approved these statements

`verify`, `bundle` and `sign` run from inside the project folder. `verify` reads `results.txt` (one line per
result: `id | Lemma 2.3 | section | one-line summary`) and, for a result `id` in project `NAME`,
looks for these Lean declarations:

  NAME.id.Claim                 def ... : Prop   the statement as printed in the paper
  NAME.id.proved                : Claim          gives PROVED
  NAME.id.disproved             : ¬ Claim        gives DISPROVED
  NAME.id.nonvacuous            the hypotheses of Claim can be satisfied (needed for PROVED)
  NAME.id.Cited                 def ... : Prop   results quoted from the literature
  NAME.id.conditional           : Cited → Claim  gives CONDITIONAL
  NAME.id.Corrected, .corrected_proved, .corrected_nonvacuous    a repaired statement and its proof

The report is `report/verification_report.pdf`, with `findings.txt` as the source of its explanations and suggested
corrections (see `references/report.md`); `report.html` shows every Lean statement in full.

Everything else is NOT VERIFIED. The exit code is 0 only if every result is PROVED.
-/
open Lean Meta

namespace LeanOnly

/-! ## Small helpers -/

def trim (s : String) : String := s.trimAscii.toString

def split (s sep : String) : List String := s.splitOn sep

def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- Run a command, return its exit code and all its output. -/
def sh (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  try
    let o ← IO.Process.output { cmd, args }
    return (o.exitCode, o.stdout ++ o.stderr)
  catch e => return (127, s!"could not run {cmd}: {e}")

def lastLines (n : Nat) (s : String) : String :=
  let ls := split (trim s) "\n"
  "\n".intercalate (ls.drop (ls.length - n))

def esc (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

partial def leanFiles (d : System.FilePath) : IO (Array System.FilePath) := do
  let mut r := #[]
  for e in (← d.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if ← e.path.isDir then r := r ++ (← leanFiles e.path)
    else if e.path.extension == some "lean" then r := r.push e.path
  return r

def slashes (p : System.FilePath) : String := p.toString.replace "\\" "/"

/-! ## results.txt and signoff.txt -/

structure Item where
  id : String
  label : String
  sect : String
  summary : String

structure Project where
  name : Name
  paper : String
  authors : String
  /-- `OWNER/NAME` on GitHub, once known. -/
  repo : String
  /-- `author` or `referee`: whose paper it is. -/
  role : String
  /-- Optional: file name of the paper, short title for the page header, address once published. -/
  file : String
  short : String
  published : String
  items : Array Item

def readProject : IO Project := do
  unless ← System.FilePath.pathExists "results.txt" do
    throw <| IO.userError "results.txt not found: run this from inside the project folder"
  let mut name := Name.anonymous
  let mut paper := ""
  let mut authors := ""
  let mut repo := ""
  let mut role := ""
  let mut file := ""
  let mut short := ""
  let mut published := ""
  let mut items : Array Item := #[]
  for l in split (← IO.FS.readFile "results.txt") "\n" do
    let l := trim l
    if l.isEmpty || l.startsWith "#" then continue
    if l.startsWith "project:" then name := (trim (l.drop 8).toString).toName
    else if l.startsWith "paper:" then paper := trim (l.drop 6).toString
    else if l.startsWith "authors:" then authors := trim (l.drop 8).toString
    else if l.startsWith "repo:" then repo := trim (l.drop 5).toString
    else if l.startsWith "role:" then role := trim (l.drop 5).toString
    else if l.startsWith "file:" then file := trim (l.drop 5).toString
    else if l.startsWith "short:" then short := trim (l.drop 6).toString
    else if l.startsWith "published:" then published := trim (l.drop 10).toString
    else
      match (split l "|").map trim with
      | id :: label :: sect :: rest =>
        if items.any (·.id == id) then throw <| IO.userError s!"results.txt: id '{id}' is listed twice"
        items := items.push { id, label, sect, summary := " | ".intercalate rest }
      | _ => throw <| IO.userError s!"results.txt: cannot read this line (need id | label | section | summary): {l}"
  if name.isAnonymous then throw <| IO.userError "results.txt has no `project: NAME` line"
  unless ["", "author", "referee"].contains role do
    throw <| IO.userError "results.txt: `role:` must be `author` or `referee`"
  if items.isEmpty then throw <| IO.userError "results.txt lists no results: nothing to verify"
  return { name, paper, authors, repo, role, file, short, published, items }

def readSigned : IO (List (String × String)) := do
  unless ← System.FilePath.pathExists "signoff.txt" do return []
  return (split (← IO.FS.readFile "signoff.txt") "\n").filterMap fun l =>
    match (split (trim l) " ").filter (· ≠ "") with
    | [a, b] => some (a, b)
    | _ => none

/-! ## Looking inside the compiled proofs -/

/-- The only axioms a proof may use. `sorry`, `native_decide`, `bv_decide` and any `axiom`
declared in the project fall outside this list. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isThm : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def inProject (env : Environment) (root n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => root.isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- All constants that the meaning of a declaration depends on (a theorem counts by its statement). -/
def mentions (env : Environment) (ci : ConstantInfo) : Array Name := Id.run do
  let mut r := ci.type.getUsedConstants
  unless isThm ci do
    if let some v := ci.value? (allowOpaque := true) then r := r ++ v.getUsedConstants
  if let .inductInfo i := ci then
    for c in i.ctors do
      if let some k := env.find? c then r := r ++ k.type.getUsedConstants
  return r

/-- Project declarations that the meaning of `start` depends on, `start` first. -/
partial def closure (env : Environment) (root start : Name) : Array Name := Id.run do
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut out := #[start]
  let mut i := 0
  while i < out.size do
    if let some ci := env.find? out[i]! then
      for n in mentions env ci do
        if !seen.contains n && inProject env root n then
          seen := seen.insert n
          out := out.push n
    i := i + 1
  return out

/-- Fingerprint of a statement together with every project definition it uses. -/
def fingerprint (env : Environment) (root start : Name) : String := Id.run do
  let mut h : UInt64 := 7
  for n in (closure env root start).qsort Name.lt do
    let some ci := env.find? n | continue
    h := mixHash (mixHash h (hash n)) (hash ci.type)
    unless isThm ci do
      if let some v := ci.value? (allowOpaque := true) then h := mixHash h (hash v)
    if let .inductInfo i := ci then
      for c in i.ctors do
        if let some k := env.find? c then h := mixHash h (hash k.type)
  return toString h

/-- Definitions worth showing to the reader: no compiler-generated helpers. -/
def shown (env : Environment) (root start : Name) : Array Name :=
  (closure env root start).filter fun n =>
    n != start && !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n
      && match env.find? n with
         | some (.ctorInfo _) | some (.recInfo _) | none => false
         | some ci => !(isThm ci) && !env.isProjectionFn n && !isMatcherCore env n

/-- Source text of a declaration. -/
def sourceOf (n : Name) : CoreM String := do
  let some i := (← getEnv).getModuleIdxFor? n | return toString n
  let some r ← findDeclarationRanges? n | return toString n
  let f := System.mkFilePath ((← getEnv).header.moduleNames[i.toNat]!.components.map toString)
  let f := f.addExtension "lean"
  unless ← f.pathExists do return toString n
  let ls := split ((← IO.FS.readFile f).replace "\r" "") "\n"
  let a := r.range.pos.line
  return trim ("\n".intercalate ((ls.drop (a - 1)).take (r.range.endPos.line + 1 - a)))

/-- What Lean understood a statement to be. -/
def stmtOf (n : Name) (useNotation : Bool := true) : MetaM String := do
  let some ci := (← getEnv).find? n | return ""
  let some v := ci.value? (allowOpaque := true) | return ""
  withOptions (fun o => o.setBool `pp.notation useNotation) do
    return (← ppExpr v).pretty 96

/-! ## Non-vacuity -/

/-- From `∀ x₁ … xₙ, C` build `∃ x₁ … xₙ, True`. -/
def satisfiable (claim : Expr) : MetaM Expr :=
  forallTelescope claim fun xs _ => xs.foldrM (init := mkConst ``True) fun x acc => do
    mkAppM ``Exists #[← mkLambdaFVars #[x] acc]

/-- The same statement as text, with every type visible, ready to paste. -/
def satisfiableText (claim : Expr) : MetaM String :=
  forallTelescope claim fun xs _ => do
    let bs ← xs.toList.mapM fun x => do
      let d ← x.fvarId!.getDecl
      let t := (← withOptions (·.setBool `pp.fullNames true) (ppExpr d.type)).pretty 1000
      let nm := if d.userName.hasMacroScopes || (← isProp d.type) then "_" else toString d.userName
      return s!"({nm} : {t})"
    return s!"∃ {" ".intercalate bs}, True"

def badAxioms (n : Name) : CoreM (List Name) := do
  return (← collectAxioms n).toList.filter (!allowedAxioms.contains ·)

/-- True if there is no hypothesis and every variable visibly ranges over a nonempty type. -/
def obviouslySatisfiable (claim : Expr) : MetaM Bool :=
  forallTelescope claim fun xs _ => xs.allM fun x => do
    let t ← inferType x
    if ← isProp t then return false
    if (← x.fvarId!.getBinderInfo).isInstImplicit then return false
    try
      let i ← instantiateMVars (← synthInstance (← mkAppM ``Nonempty #[t]))
      return (← i.getUsedConstants.allM fun c => return (← badAxioms c).isEmpty)
    catch _ => return false

/-! ## Verdicts -/

inductive Verdict | proved | disproved | conditional | notVerified
  deriving BEq

def Verdict.text : Verdict → String
  | .proved => "PROVED" | .disproved => "DISPROVED"
  | .conditional => "CONDITIONAL" | .notVerified => "NOT VERIFIED"

def Verdict.css : Verdict → String
  | .proved => "ok" | .disproved => "bad" | .conditional => "cond" | .notVerified => "none"

structure Outcome where
  item : Item
  verdict : Verdict
  why : String
  decl : Option Name := none
  axioms : List Name := []
  /-- `some (true, _)`: a corrected statement exists and is proved. -/
  correction : Option (Bool × String) := none
  signed : String := "no"
  claim : Option Name := none
  /-- Source file of `decl`, and the text of the cited results it assumes. -/
  file : String := ""
  cited : String := ""

/-- `def X : Prop` with no parameters and no unfinished parts; otherwise say what is wrong. -/
def statementProblem (n : Name) : MetaM (Option String) := do
  match (← getEnv).find? n with
  | some (.defnInfo d) =>
    if d.type.consumeMData != .sort .zero then
      return some s!"{n} must be a `def … : Prop` with no parameters"
    let bad ← badAxioms n
    return if bad.isEmpty then none else some s!"the statement {n} itself relies on {bad}"
  | some _ => return some s!"{n} must be a `def … : Prop`"
  | none => return some s!"{n} does not exist"

/-- Is `e` the constant `c` (at fully general universe levels when `general`)? -/
def isConstOf (c : Name) (general : Bool) (e : Expr) : Bool :=
  match e.consumeMData with
  | .const n us => n == c && (!general || (us.all (·.isParam) && us.eraseDups.length == us.length))
  | _ => false

def isNotOf (c : Name) (e : Expr) : Bool :=
  match e with
  | .app (.const ``Not _) a => isConstOf c false a
  | .forallE _ a (.const ``False _) _ => isConstOf c false a
  | _ => false

/-- Check a theorem: right kind, right statement, only allowed axioms.
`none` if it does not exist, otherwise the problem or the axioms it uses. -/
def checkThm (n : Name) (good : Expr → Bool) (want : String) :
    MetaM (Option (Except String (List Name))) := do
  let some ci := (← getEnv).find? n | return none
  let .thmInfo t := ci | return some (.error s!"{n} is not a theorem")
  unless good t.type.consumeMData do
    return some (.error s!"{n} is rejected: its statement is not `{want}`")
  let bad ← badAxioms n
  if bad.contains ``sorryAx then
    return some (.error s!"{n} is rejected: it contains `sorry` (unfinished proof)")
  unless bad.isEmpty do
    return some (.error s!"{n} is rejected: it relies on {bad}, which the kernel does not prove")
  return some (.ok (← collectAxioms n).toList)

/-- `none` if the claim is known to be non-vacuous, otherwise what is missing. -/
def vacuityProblem (claim wit : Name) : MetaM (Option String) := do
  let some ci := (← getEnv).find? claim | return some "no claim"
  let some v := ci.value? | return some "no claim"
  if ← obviouslySatisfiable v then return none
  let want := s!"theorem {wit} : {← satisfiableText (v.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero))}"
  let some (.thmInfo t) := (← getEnv).find? wit
    | return some s!"nothing shows that its hypotheses can be satisfied; add\n{want}"
  let lvls ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let goal ← satisfiable (v.instantiateLevelParams ci.levelParams lvls)
  unless ← isDefEq t.type goal do
    return some s!"{wit} has the wrong statement; it must be\n{want}"
  let bad ← badAxioms wit
  return if bad.isEmpty then none else some s!"{wit} relies on {bad}"

def judgeCorrection (base : Name) : MetaM (Option (Bool × String)) := do
  let c := base ++ `Corrected
  unless (← getEnv).contains c do return none
  if let some p ← statementProblem c then return some (false, p)
  match ← checkThm (base ++ `corrected_proved) (isConstOf c true) (toString c) with
  | none => return some (false, "the corrected statement is not proved")
  | some (.error e) => return some (false, e)
  | some (.ok _) =>
    match ← vacuityProblem c (base ++ `corrected_nonvacuous) with
    | none => return some (true, "Lean proves the corrected statement")
    | some p => return some (false, p)

def judge (root : Name) (signed : List (String × String)) (it : Item) : MetaM Outcome := do
  let env ← getEnv
  let base := root ++ it.id.toName
  let claim := base ++ `Claim
  unless env.contains claim do
    return { item := it, verdict := .notVerified, why := "there is no Lean statement for this result yet" }
  let st := match signed.lookup it.id with
    | none => "no"
    | some h => if h == fingerprint env root claim then "yes" else "changed"
  let no (why : String) : Outcome :=
    { item := it, verdict := .notVerified, why, claim := some claim, signed := st }
  if let some p ← statementProblem claim then return no p
  if st == "changed" then
    return no "the Lean statement was changed after you approved it; approve the new one or restore the old one"
  let mut notes : List String := []
  -- refutation
  match ← checkThm (base ++ `disproved) (isNotOf claim) s!"¬ {claim}" with
  | some (.ok ax) =>
    return { no "Lean proves that the printed statement is false" with
      verdict := .disproved, decl := some (base ++ `disproved), axioms := ax,
      correction := ← judgeCorrection base }
  | some (.error e) => notes := notes ++ [e]
  | none => pure ()
  -- full proof
  match ← checkThm (base ++ `proved) (isConstOf claim true) (toString claim) with
  | some (.ok ax) =>
    match ← vacuityProblem claim (base ++ `nonvacuous) with
    | none =>
      return { no "Lean proves the statement" with
        verdict := .proved, decl := some (base ++ `proved), axioms := ax }
    | some p => notes := notes ++ ["the proof is accepted, but the claim may be vacuous: " ++ p]
  | some (.error e) => notes := notes ++ [e]
  | none => pure ()
  -- proof from cited results
  let cited := base ++ `Cited
  if env.contains cited then
    if let some p ← statementProblem cited then notes := notes ++ [p]
    else
      let good (e : Expr) : Bool := match e with
        | .forallE _ a b _ => isConstOf cited true a && isConstOf claim true b
        | _ => false
      match ← checkThm (base ++ `conditional) good s!"{cited} → {claim}" with
      | some (.ok ax) =>
        match ← vacuityProblem claim (base ++ `nonvacuous) with
        | none =>
          return { no "proved only under cited results that Lean has not proved" with
            verdict := .conditional, decl := some (base ++ `conditional), axioms := ax }
        | some p => notes := notes ++ ["the conditional proof is accepted, but the claim may be vacuous: " ++ p]
      | some (.error e) => notes := notes ++ [e]
      | none => pure ()
  if notes.isEmpty then notes := ["no Lean proof and no Lean refutation yet"]
  return no ("\n".intercalate notes)

/-! ## Report -/

def css : String := "
:root{color-scheme:light}
body{font:16px/1.55 Georgia,'Times New Roman',serif;max-width:60rem;margin:2.5rem auto;padding:0 1.2rem;color:#1c1f24;background:#fff}
h1{font-size:1.7rem;margin:0 0 .2rem}h2{font-size:1.25rem;margin:2.4rem 0 .6rem;border-bottom:1px solid #cfd4da;padding-bottom:.3rem}
h3{font-size:1.05rem;margin:0}
pre{font:13px/1.45 'DejaVu Sans Mono',Consolas,monospace;background:#f5f6f8;padding:.7rem .9rem;white-space:pre-wrap;overflow-wrap:anywhere;margin:.4rem 0}
table{border-collapse:collapse;width:100%}td,th{text-align:left;padding:.35rem .6rem;border-bottom:1px solid #e2e5e9;vertical-align:top}
.r{border:1px solid #d9dde2;border-radius:6px;padding:.9rem 1.1rem;margin:1rem 0}
.v{font:600 .8rem system-ui,sans-serif;padding:.15rem .5rem;border-radius:4px;white-space:nowrap}
.ok{background:#d9f0df;color:#0f5426}.bad{background:#fbdcda;color:#8a1410}.cond{background:#fdebc8;color:#6d4700}.none{background:#e6e8eb;color:#3a4048}
.s{color:#555c66;font-size:.92rem}.lead{font-size:1.1rem;margin:1rem 0}
code{overflow-wrap:anywhere}
@media print{body{margin:0;max-width:none}}"

def badge (v : Verdict) : String := s!"<span class=\"v {v.css}\">{v.text}</span>"

def small (s : String) : String := s!"<p class=\"s\">{s}</p>"

def statementHtml (root : Name) (custom : Bool) (title : String) (n : Name) : MetaM String := do
  let env ← getEnv
  let mut b := ""
  if let some d ← findDocString? env n then b := b ++ small "Text from the paper" ++ s!"<pre>{esc (trim d)}</pre>"
  b := b ++ small title ++ s!"<pre>{esc (← stmtOf n)}</pre>"
  if custom then
    b := b ++ small "The same without notation (this project defines its own notation)" ++ s!"<pre>{esc (← stmtOf n false)}</pre>"
  let defs := shown env root n
  unless defs.isEmpty do
    b := b ++ small "Definitions made for this project that the statement uses"
    for d in defs do
      let op := match env.find? d with
        | some (.opaqueInfo _) => "\n(opaque: nothing can be proved about its value)"
        | _ => ""
      b := b ++ s!"<pre>{esc (← sourceOf d)}{op}</pre>"
  return b

def resultHtml (root : Name) (custom : Bool) (o : Outcome) : MetaM String := do
  let base := root ++ o.item.id.toName
  let mut h := s!"<div class=\"r\" id=\"{esc o.item.id}\"><h3>{badge o.verdict} {esc o.item.label}</h3><p>{esc o.item.summary}</p>"
  h := h ++ small ((esc o.why).replace "\n" "<br>")
  if let some c := o.claim then
    h := h ++ (← statementHtml root custom "What Lean was asked to prove" c)
    let a := match o.signed with
      | "yes" => "approved by the author"
      | "changed" => "changed after approval"
      | _ => "not yet approved by the author"
    h := h ++ small s!"Translation into Lean: <b>{a}</b>"
  if let some (ok, w) := o.correction then
    h := h ++ s!"<p>Corrected statement: {badge (if ok then .proved else .notVerified)}</p>" ++ small ((esc w).replace "\n" "<br>")
    h := h ++ (← statementHtml root custom "Corrected statement in Lean" (base ++ `Corrected))
  if o.verdict == .conditional then
    h := h ++ (← statementHtml root custom "Cited results assumed without proof" (base ++ `Cited))
  if let some d := o.decl then
    let ax := if o.axioms.isEmpty then "none" else ", ".intercalate (o.axioms.map toString)
    h := h ++ small s!"Theorem <code>{esc (toString d)}</code>; axioms used: {ax}"
  return h ++ "</div>"

def count (os : Array Outcome) (v : Verdict) : Nat := (os.filter (·.verdict == v)).size

def headline (os : Array Outcome) : String :=
  let p := count os .proved
  if p == os.size then s!"All {os.size} results are proved in Lean."
  else s!"{p} of {os.size} results proved, {count os .disproved} disproved, {count os .conditional} conditional, {count os .notVerified} not verified."

def legend : List (Verdict × String) :=
  [(.proved, "Lean's kernel checked a complete proof of exactly the statement shown."),
   (.disproved, "Lean's kernel checked a proof that the statement shown is false."),
   (.conditional, "Proved, but only if the cited results shown are true. Lean did not prove those."),
   (.notVerified, "Nothing is claimed. The result may be true or false.")]

def report (pr : Project) (os : Array Outcome) (checks : List String) (custom : Bool) : MetaM String := do
  let mut h := s!"<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width\"><title>Lean verification: {esc pr.paper}</title><style>{css}</style></head><body>"
  h := h ++ s!"<h1>Lean verification report</h1><div class=\"s\">{esc pr.paper}</div><p class=\"lead\"><b>{headline os}</b></p>"
  h := h ++ "<table><tr><th>Result</th><th>Verdict</th><th>Translation approved</th></tr>"
  for o in os do
    let extra := match o.correction with | some (true, _) => " (correction proved)" | _ => ""
    h := h ++ s!"<tr><td><a href=\"#{esc o.item.id}\">{esc o.item.label}</a></td><td>{badge o.verdict}{extra}</td><td>{o.signed}</td></tr>"
  h := h ++ "</table><h2>How to read this</h2><table>"
  for (v, t) in legend do
    h := h ++ s!"<tr><td>{badge v}</td><td>{t}</td></tr>"
  h := h ++ "</table><p>Every verdict was issued by Lean. Lean cannot check that a Lean statement says the same thing as the sentence in the paper, so compare the two texts shown under each result.</p>"
  let mut sec := ""
  for o in os do
    if o.item.sect != sec then
      sec := o.item.sect
      h := h ++ s!"<h2>{esc sec}</h2>"
    h := h ++ (← resultHtml pr.name custom o)
  h := h ++ "<h2>Checks that were run</h2><ul>" ++ String.join (checks.map fun c => s!"<li>{esc c}</li>") ++ "</ul>"
  return h ++ "</body></html>\n"

/-! ## The PDF report

`verify` writes `report/verification_report.tex` and compiles it. The verdicts in it come from Lean; the words that
explain a false result and suggest a correction come from `findings.txt`, which cannot change a verdict. -/

open Elab Term in
/-- The path of the file being compiled. -/
elab "this_path%" : term => do return mkStrLit (← getFileName)

/-- The report template of the skill. Copies of this file inside an evidence package have none, so readers
get `report.html` only. -/
def templatePath : Option System.FilePath := do
  let d ← (this_path% : System.FilePath).parent
  let d ← d.parent
  return d / "templates" / "report.tex"

structure Finding where
  /-- A result id, `remark`, or `not checked`. -/
  key : String
  fields : List (String × String) := []

def Finding.get (f : Finding) (k : String) : String := trim ((f.fields.lookup k).getD "")

def findingKeys : List String := ["title", "where", "problem", "evidence", "fix", "item"]

/-- Read `findings.txt`: blocks `[id]` with `key: text` lines; a text may run over several lines. -/
def readFindings (pr : Project) : IO (List Finding) := do
  unless ← System.FilePath.pathExists "findings.txt" do return []
  let mut fs : List Finding := []   -- newest first, and the fields of each too
  for l in split ((← IO.FS.readFile "findings.txt").replace "\r" "") "\n" do
    let t := trim l
    if t.startsWith "#" then continue
    if t.startsWith "[" && t.endsWith "]" then
      let k := trim ((t.drop 1).dropEnd 1).toString
      unless k == "remark" || k == "not checked" || pr.items.any (·.id == k) do
        throw <| IO.userError s!"findings.txt: [{k}] is not an id in results.txt, `remark` or `not checked`"
      fs := { key := k } :: fs
    else
      match fs with
      | [] => unless t.isEmpty do throw <| IO.userError s!"findings.txt: text before the first [id]: {t}"
      | f :: rest =>
        match findingKeys.find? fun k => t.startsWith (k ++ ":") with
        | some k => fs := { f with fields := (k, trim (t.drop (k.length + 1)).toString) :: f.fields } :: rest
        | none =>
          match f.fields with
          | [] => unless t.isEmpty do throw <| IO.userError s!"findings.txt: expected one of {findingKeys} in [{f.key}], found: {t}"
          | (k, v) :: more => fs := { f with fields := (k, v ++ "\n" ++ t) :: more } :: rest
  return (fs.map fun f => { f with fields := f.fields.reverse }).reverse

def mathChars : List (String × String) :=
  [("αβγδεζηθικλμνξπρστυφχψω", "alpha beta gamma delta varepsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau upsilon varphi chi psi omega"),
   ("ΓΔΘΛΞΠΣΦΨΩ", "Gamma Delta Theta Lambda Xi Pi Sigma Phi Psi Omega"),
   ("≤≥≠≅≃≈∼≡→←↔⇒⇔↦∈∉⊂⊆⊕⊗×·∘∧∨¬∀∃∅∞±−∑∏∫√∣∖∪∩⟨⟩ℓ∂⋯…⊥⊢",
    "le ge ne cong simeq approx sim equiv to leftarrow leftrightarrow Rightarrow Leftrightarrow mapsto in notin subset subseteq oplus otimes times cdot circ wedge vee neg forall exists emptyset infty pm - sum prod int surd mid setminus cup cap langle rangle ell partial cdots ldots bot vdash")]

def mathChar (c : Char) : Option String := Id.run do
  for (cs, ns) in mathChars do
    for (d, n) in cs.toList.zip (split ns " ") do
      if c == d then return some (if n == "-" then "-" else "\\" ++ n ++ " ")
  for (cs, b) in [("₀₁₂₃₄₅₆₇₈₉", "_"), ("⁰¹²³⁴⁵⁶⁷⁸⁹", "^")] do
    for (d, i) in cs.toList.zipIdx do
      if c == d then return some (b ++ toString i)
  for (d, s) in [('₊', "_{+}"), ('ₙ', "_n"), ('ᵣ', "_r"), ('ᵢ', "_i"), ('ⱼ', "_j"), ('ₖ', "_k"), ('ₘ', "_m"),
      ('ⁿ', "^n"), ('⁻', "^{-}"), ('⁺', "^{+}"), ('′', "'"), ('ℂ', "\\mathbb{C}"), ('ℝ', "\\mathbb{R}"),
      ('ℚ', "\\mathbb{Q}"), ('ℤ', "\\mathbb{Z}"), ('ℕ', "\\mathbb{N}"), ('𝔽', "\\mathbb{F}")] do
    if c == d then return some s
  let n := c.toNat
  if 0x1D504 ≤ n && n ≤ 0x1D537 then   -- Fraktur letters
    let i := n - 0x1D504
    return some ("\\mathfrak{" ++ toString (Char.ofNat (if i < 26 then 65 + i else 71 + i)) ++ "}")
  return none

/-- Mathematical Unicode characters become LaTeX; everything else stays. -/
def texUnicode (s : String) : String :=
  String.join (s.toList.map fun c => if c.toNat < 128 then c.toString else
    if c == 'ʻ' then "`" else if c == 'ʼ' then "'" else  -- Uzbek letters
    match mathChar c with | some m => "\\ensuremath{" ++ m ++ "}" | none => c.toString)

def texPlain (s : String) : String :=
  String.join (s.toList.map fun c => match c with
    | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '$' => "\\$" | '&' => "\\&" | '#' => "\\#"
    | '%' => "\\%" | '_' => "\\_" | '^' => "\\textasciicircum{}" | '~' => "\\textasciitilde{}"
    | c => texUnicode c.toString)

/-- Plain text in which `$...$` is LaTeX mathematics. -/
def tex (s : String) : String :=
  let ps := split s "$"
  let plain (p : String) := texPlain (((p.replace "->" "→").replace ">=" "≥").replace "<=" "≤")
  if ps.length % 2 == 0 then plain s
  else String.join (ps.zipIdx.map fun (p, i) => if i % 2 == 0 then plain p else "$" ++ texUnicode p ++ "$")

/-- A Lean name or file name, with places where the line may break. -/
def texCode (s : String) : String :=
  "\\texttt{" ++ ((((texPlain s).replace "." ".\\allowbreak{}").replace "/" (if s.length > 36 then "/\\allowbreak{}" else "/")).replace "\\_" "\\_\\allowbreak{}").replace ".\\allowbreak{}lean" ".lean" ++ "}"

/-- `sing`/`plur` after a number. -/
def many (n : Nat) (sing plur : String) : String := s!"{n} {if n == 1 then sing else plur}"

def corrected (o : Outcome) : Bool := o.verdict == .disproved && (o.correction.map (·.1)).getD false
def incorrect (o : Outcome) : Bool := o.verdict == .disproved && !corrected o

def verdictBadge (o : Outcome) : String :=
  match o.verdict with
  | .proved => "\\okb{CORRECT}"
  | .disproved => if corrected o then "\\warnb{CORRECTED}" else "\\badb{INCORRECT}"
  | .conditional => "\\infob{CONDITIONAL}"
  | .notVerified => "\\greyb{NOT VERIFIED}"

/-- What keeps the evidence package from being final. -/
def packageProblems (pr : Project) (os : Array Outcome) : IO (List String) := do
  let mut problems : List String := []
  for o in os do
    unless o.verdict == .proved || o.verdict == .conditional do
      problems := problems ++ [s!"{o.item.label} is {o.verdict.text}"]
    unless o.signed == "yes" do
      problems := problems ++ [s!"{o.item.label}: the author has not approved its Lean statement (`sign {o.item.id}`)"]
  if pr.authors.isEmpty then problems := problems ++ ["results.txt has no `authors:` line"]
  if pr.paper.isEmpty then problems := problems ++ ["results.txt has no title on its `paper:` line"]
  unless ← System.FilePath.pathExists "LICENSE" do
    problems := problems ++ ["there is no LICENSE file in the project folder"]
  return problems

def reportBody (pr : Project) (os : Array Outcome) (checks : List String) (fs : List Finding) (draft : Bool)
    (files thms : Nat) : String := Id.run do
  let name := toString pr.name
  let author := pr.role == "author"
  let mut num : List (String × String) := []      -- result id ↦ F1, F2, ...
  for o in os do
    if o.verdict == .disproved then num := num ++ [(o.item.id, s!"F{num.length + 1}")]
  let some' (p : Outcome → Bool) := os.filter p
  let labels (xs : Array Outcome) := "; ".intercalate (xs.toList.map fun o => tex o.item.label)
  let ok := some' (·.verdict == .proved)
  let co := some' corrected
  let bad := some' incorrect
  let cond := some' (·.verdict == .conditional)
  let nv := some' (·.verdict == .notVerified)
  let unsigned := some' (·.signed != "yes")
  let file := if pr.file.isEmpty then "---" else texCode pr.file
  let short := if pr.short.isEmpty then tex name else tex pr.short
  let mut r := "\n\\newcommand{\\approver}{" ++ (if author then "the author" else "a reader of the paper") ++ "}\n"
  r := r ++ "\\newcommand{\\approverbadge}{" ++ (if author then "AUTHOR" else "READER") ++ "}\n\\begin{document}\n"
  r := r ++ "\\maketitlereport{" ++ tex pr.paper ++ "}{" ++ tex pr.authors ++ "}{" ++ file
    ++ "}{\\today}{every verdict machine-checked in Lean~4; no computer algebra}{" ++ short ++ "}\n\n"
  -- verdict box
  let kind := if !bad.isEmpty then "bad" else if ok.size == os.size then "ok" else "warn"
  let mut head := if ok.size == os.size then s!"All {os.size} results are correct." else s!"{ok.size} of {many os.size "result is" "results are"} correct"
  if ok.size != os.size then
    if co.size + bad.size > 0 then head := head ++ s!"; {many (co.size + bad.size) "is" "are"} false as printed"
    if cond.size > 0 then head := head ++ s!"; {many cond.size "is" "are"} conditional"
    if nv.size > 0 then head := head ++ s!"; {many nv.size "is" "are"} not verified"
    head := head ++ "."
  let mut t := s!"Lean proved {ok.size} of the {os.size} results exactly as stated."
  if co.size > 0 then t := t ++ s!" False as printed, with a corrected statement that Lean proved: {labels co}."
  if bad.size > 0 then t := t ++ s!" False as printed, with no proved correction yet: {labels bad}."
  if cond.size > 0 then t := t ++ s!" Proved only from results of other papers, which Lean has not proved: {labels cond}."
  if nv.size > 0 then t := t ++ s!" Not verified, so nothing is claimed about them: {labels nv}."
  t := t ++ (if unsigned.isEmpty then s!" Every Lean statement has been approved as a faithful translation."
    else s!" Lean cannot check that its statements say the same as the paper: {many unsigned.size "statement still needs" "statements still need"} approval as a faithful translation.")
  r := r ++ "\\verdict{" ++ kind ++ "}{" ++ head ++ "}{" ++ t ++ "}\n\n"
  let rest := bad.size + cond.size + nv.size
  r := r ++ "\\scorecard{" ++ toString os.size ++ "}{results checked}{" ++ toString ok.size ++ "}{correct, proved in Lean}{"
    ++ toString co.size ++ "}{corrected, correction proved}{" ++ toString rest ++ "}{"
    ++ (if cond.size + nv.size == 0 then "incorrect" else "incorrect, conditional or not verified") ++ "}\n\n"
  r := r ++ "\\section{How to read this report}\n\\readinglegend\n\n\\section{Verification by section}\nEvery result, in the order of the paper.\n"
  -- tables
  let mut secs : Array (String × Array Outcome) := #[]
  for o in os do
    match secs.back? with
    | some (s, xs) => if s == o.item.sect then secs := secs.pop.push (s, xs.push o) else secs := secs.push (o.item.sect, #[o])
    | none => secs := #[(o.item.sect, #[o])]
  for (s, xs) in secs do
    let n (p : Outcome → Bool) := (xs.filter p).size
    let parts := [(n (·.verdict == .proved), "correct"), (n corrected, "corrected"), (n incorrect, "incorrect"),
      (n (·.verdict == .conditional), "conditional"), (n (·.verdict == .notVerified), "not verified")].filter (·.1 > 0)
    r := r ++ "\n\\needlines\\subsection*{" ++ tex s ++ "}\n{\\small\\color{greyfg}" ++ many xs.size "result" "results" ++ ": "
      ++ ", ".intercalate (parts.map fun (k, w) => s!"{k} {w}") ++ ".}\\par\n\\begin{results}\n"
    for o in xs do
      let mut e := match o.decl with
        | some d => "Lean: " ++ texCode (toString d) ++ " in " ++ texCode o.file
        | none => tex (((split o.why "\n").head?.getD ""))
      if corrected o then
        e := e ++ "\\newline correction: " ++ texCode s!"{name}.{o.item.id}.corrected_proved"
      if let some k := num.lookup o.item.id then e := e ++ "\\newline see \\textbf{" ++ k ++ "}"
      if o.verdict == .conditional then e := e ++ "\\newline see Section~4"
      let by' := if o.verdict == .notVerified then "---" else if o.signed == "yes" then "\\Td" else "\\Tc"
      r := r ++ "\\res{" ++ tex o.item.label ++ "}{" ++ tex o.item.summary ++ "} & " ++ verdictBadge o ++ " & " ++ by'
        ++ " & {\\footnotesize " ++ e ++ "}\\\\\n"
    r := r ++ "\\end{results}\n"
  -- findings
  r := r ++ "\n\\section{Findings and suggested corrections}\n"
  let label (c l : String) := "\\cardlabel{" ++ c ++ "}{" ++ l ++ "}"
  let mut any := false
  for o in os do
    if let some k := num.lookup o.item.id then
      any := true
      let f := (fs.find? (·.key == o.item.id)).getD { key := o.item.id }
      let get (a b : String) := if (f.get a).isEmpty then b else texUnicode (f.get a)
      r := r ++ "\\begin{finding}{E}{" ++ k ++ "}{" ++ get "title" (tex o.item.label ++ " is false as printed") ++ "}\n"
      r := r ++ "\\where{" ++ get "where" (tex o.item.label) ++ "}\n" ++ get "problem" ("The statement ``" ++ tex o.item.summary ++ "'' is false.") ++ "\n"
      r := r ++ label "greyfg" "EVIDENCE" ++ "Lean proves the negation of the printed statement: "
        ++ texCode (toString (o.decl.getD .anonymous)) ++ " in " ++ texCode o.file ++ ". " ++ get "evidence" "" ++ "\n"
      r := r ++ "\\par\\fix{" ++ get "fix" "None yet." ++ "}\n"
      if corrected o then
        r := r ++ label "okfg" "CORRECTION VERIFIED" ++ "Lean proves the corrected statement "
          ++ texCode s!"{name}.{o.item.id}.Corrected" ++ ": " ++ texCode s!"{name}.{o.item.id}.corrected_proved" ++ ".\n"
      else r := r ++ label "warnfg" "CORRECTION NOT YET VERIFIED" ++ "No corrected statement has been proved in Lean.\n"
      r := r ++ "\\end{finding}\n"
  let mut k := 0
  for f in fs do
    if f.key == "remark" then
      any := true
      k := k + 1
      r := r ++ "\\begin{finding}{I}{R" ++ toString k ++ "}{" ++ texUnicode (f.get "title") ++ "}\n"
      unless (f.get "where").isEmpty do r := r ++ "\\where{" ++ texUnicode (f.get "where") ++ "}\n"
      r := r ++ texUnicode (f.get "problem") ++ "\n"
      unless (f.get "fix").isEmpty do r := r ++ "\\par\\fix{" ++ texUnicode (f.get "fix") ++ "}\n"
      r := r ++ label "greyfg" "NOTE" ++ "This is a remark on the text, not a verdict by Lean.\n\\end{finding}\n"
  unless any do r := r ++ "None: Lean refuted no result.\n"
  -- cited, not checked
  r := r ++ "\n\\section{Cited results (hypotheses, not axioms)}\n"
  if cond.isEmpty then r := r ++ "No result rests on an unproved result of another paper.\n"
  else
    r := r ++ "Lean has not proved these. They are explicit hypotheses of the results named here.\n\\begin{itemize}[leftmargin=1.4em,itemsep=1pt]\n"
    for o in cond do
      r := r ++ "\\item \\textbf{" ++ tex o.item.label ++ "} assumes " ++ texCode s!"{name}.{o.item.id}.Cited" ++ ": " ++ tex (trim o.cited) ++ "\n"
    r := r ++ "\\end{itemize}\n"
  r := r ++ "\n\\section{Not checked, and why}\n\\begin{itemize}[leftmargin=1.4em,itemsep=1pt]\n"
  for o in nv do
    r := r ++ "\\item \\textbf{" ++ tex o.item.label ++ "}: " ++ tex (((split o.why "\n").head?.getD "")) ++ ".\n"
    if let some f := fs.find? (·.key == o.item.id) then r := r ++ texUnicode (f.get "problem") ++ "\n"
  for o in bad do
    r := r ++ "\\item \\textbf{" ++ tex o.item.label ++ "}: its corrected version is not proved.\n"
  for f in fs do
    if f.key == "not checked" then
      for (key, v) in f.fields do if key == "item" then r := r ++ "\\item " ++ texUnicode (trim v) ++ "\n"
  r := r ++ "\\item Faithfulness: Lean checks proofs, not translations. " ++ (if unsigned.isEmpty then
      "All " ++ toString os.size ++ " Lean statements have been approved." else
      toString (os.size - unsigned.size) ++ " of the " ++ toString os.size ++ " Lean statements have been approved so far.") ++ "\n\\end{itemize}\n"
  -- files
  r := r ++ "\n\\section{" ++ (if author then "Evidence package" else "Verification files") ++ "}\n\\begin{itemize}[leftmargin=1.4em,itemsep=1pt]\n"
  if author then
    r := r ++ "\\item Archive for readers: " ++ texCode (name ++ "_evidence" ++ (if draft then "_DRAFT" else "") ++ ".zip")
      ++ ": the Lean project (statements with the paper's text, proofs), the checker, an axiom audit, the log of the verification run, a README that maps every result of the paper to its Lean theorem and file, and a GitHub workflow that repeats the check on every push. This report is for the author and is \\emph{not} part of the archive.\n"
    if draft then r := r ++ "\\item The archive is a \\textbf{draft}. It becomes final when no result is false or unverified, every Lean statement is approved, and a license is chosen.\n"
    r := r ++ "\\item GitHub: " ++ (if pr.published.isEmpty then "not published; awaiting the author's confirmation" else "published at \\url{" ++ pr.published ++ "}") ++ ".\n"
  else r := r ++ "\\item The Lean project and the logs are kept locally and are available on request.\n"
  r := r ++ "\\item Size: " ++ many thms "theorem" "theorems" ++ " in " ++ many files "file" "files" ++ ".\n\\item Checks that were run: "
    ++ "; ".intercalate (checks.map tex) ++ ".\n\\end{itemize}\n"
  r := r ++ "\\end{document}\n"
  return r

/-- Write and compile the PDF report. Returns the lines to print about it. -/
def pdfReport (pr : Project) (os : Array Outcome) (checks : List String) : IO (List String) := do
  let some tp := templatePath | return []
  unless ← tp.pathExists do return []
  let fs ← readFindings pr
  let main : System.FilePath := s!"{pr.name}.lean"
  let files := #[main] ++ (← if ← System.FilePath.isDir (toString pr.name) then leanFiles (toString pr.name) else pure #[])
  let mut thms := 0
  for f in files do
    thms := thms + ((split (← IO.FS.readFile f) "\n").filter fun l =>
      ["theorem ", "lemma ", "private theorem ", "private lemma "].any fun p => (trim l).startsWith p).length
  let body := reportBody pr os checks fs (!(← packageProblems pr os).isEmpty) files.size thms
  let mut pre := (← IO.FS.readFile tp).replace "\r" ""
  if body.toList.any fun c => 0x400 ≤ c.toNat && c.toNat < 0x530 then   -- Cyrillic
    pre := ((pre.replace "\\usepackage[T1]{fontenc}" "\\usepackage[T1,T2A]{fontenc}").replace "\\usepackage{lmodern}\n" "").replace "\\usepackage{microtype}" "\\usepackage[expansion=false]{microtype}"
  let dir : System.FilePath := "report"
  IO.FS.createDirAll dir
  let base := "verification_report"
  IO.FS.writeFile (dir / s!"{base}.tex") (pre ++ body)
  let mut out : List String := []
  for o in os do
    if o.verdict == .disproved then
      let f := (fs.find? (·.key == o.item.id)).getD { key := o.item.id }
      let gaps := ["where", "problem", "fix"].filter fun k => (f.get k).isEmpty
      unless gaps.isEmpty do
        out := out ++ [s!"TO DO: findings.txt, [{o.item.id}] needs {", ".intercalate gaps}; then run `report`"]
  let raw := os.filter fun o => [o.item.label, o.item.summary].any fun s =>
    (split s "$").zipIdx.any fun (p, i) => i % 2 == 0 && p.toList.any fun c => c == '_' || c == '^'
  unless raw.isEmpty do
    out := out ++ [s!"TO DO: results.txt, write the formulas between $...$ in: {", ".intercalate (raw.toList.map (·.item.id))}"]
  unless pr.role == "author" || pr.role == "referee" do
    out := out ++ ["TO DO: results.txt needs `role: author` or `role: referee`: ask the user whose paper it is"]
  let pdf := dir / s!"{base}.pdf"
  if ← pdf.pathExists then
    try IO.FS.removeFile pdf
    catch _ => return out ++ [s!"The PDF report was not updated: {slashes pdf} is open in another program. Close it and run `report`."]
  for _ in [0:3] do
    let o ← try IO.Process.output { cmd := "pdflatex", args := #["-interaction=nonstopmode", s!"{base}.tex"], cwd := some dir, stdin := .null }
      catch _ => return out ++ [s!"No PDF was made: pdflatex is not installed. The report is in report/{base}.tex"]
    if !(← pdf.pathExists) then
      return out ++ [s!"No PDF was made, pdflatex failed:\n{lastLines 12 o.stdout}"]
  let log := (← IO.FS.readBinFile (dir / s!"{base}.log"))
  let logText := String.ofList (log.toList.map fun b => Char.ofNat b.toNat)
  for l in (split logText "\n").filter (·.startsWith "! ") do out := out ++ [s!"LaTeX error in the report, fix it in findings.txt or results.txt: {trim l}"]
  for e in ["aux", "log", "out"] do
    let f := dir / s!"{base}.{e}"
    if ← f.pathExists then IO.FS.removeFile f
  return out ++ [s!"Report: {slashes pdf}"]

/-! ## Commands -/

def toolPath (t : String) : IO System.FilePath := do
  let p := (← findSysroot) / "bin" / t
  return if System.Platform.isWindows then p.addExtension "exe" else p

/-- Load the compiled project and run `k` on it. -/
unsafe def withProject {α : Type} (root : Name) (k : MetaM α) : IO α := do
  let (c, out) ← sh "lake" #["env"]
  unless c == 0 do throw <| IO.userError s!"`lake env` failed:\n{out}"
  let some l := (split out "\n").find? (·.startsWith "LEAN_PATH=")
    | throw <| IO.userError "`lake env` gave no LEAN_PATH"
  let lib := (← findSysroot) / "lib" / "lean"
  searchPathRef.set (System.SearchPath.parse (trim (l.drop 10).toString) ++ [lib])
  enableInitializersExecution
  let env ← importModules #[{ module := root }] {} (trustLevel := 0) (loadExts := true)
  let ctx : Core.Context :=
    { fileName := "<leanonly>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  let (a, _) ← (k.run' {}).toIO ctx { env }
  return a

def build : IO Unit := do
  progress "Building with lake ..."
  let (c, out) ← sh "lake" #["build"]
  unless c == 0 do
    throw <| IO.userError s!"the project does not compile, so nothing is verified:\n{lastLines 40 ("\n".intercalate ((split out "\n").filter (!·.startsWith "trace:")))}"

/-- Does the project define notation or macros that could disguise a statement? -/
def hasCustomSyntax (env : Environment) (root : Name) : Bool :=
  env.constants.map₁.fold (init := false) fun b n ci =>
    b || (inProject env root n && ci.type.getUsedConstants.any fun c =>
      [``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Macro, ``Lean.PrettyPrinter.Unexpander].contains c)

/-- Project modules that were compiled, found from the source files. -/
partial def compiledModules (root : Name) : IO (Array Name) := do
  let dir := System.mkFilePath (root.components.map toString)
  let built := System.mkFilePath [".lake", "build", "lib", "lean"]
  let rec walk (d : System.FilePath) (m : Name) (acc : Array Name) : IO (Array Name) := do
    let mut acc := acc
    for e in ← d.readDir do
      let stem := e.path.fileStem.getD ""
      if ← e.path.isDir then acc ← walk e.path (m.str e.fileName) acc
      else if e.path.extension == some "lean" then
        if ← (built / (d / stem).addExtension "olean").pathExists then acc := acc.push (m.str stem)
    return acc
  let top := if ← (built / dir.addExtension "olean").pathExists then #[root] else #[]
  if ← dir.isDir then walk dir root top else return top

/-- Does a compiled module declare nothing at all (a file that only lists imports)? -/
def declaresNothing (m : Name) : IO Bool := do
  let f := (System.mkFilePath ([".lake", "build", "lib", "lean"] ++ m.components.map toString)).addExtension "olean"
  if ← (f.addExtension "private").pathExists then return false
  return (← readModuleData f).1.constNames.isEmpty

/-- Replay one module through the kernel. A rejection always comes with a message; a run that ends
without one, or that could not read a file, has crashed and is tried again. Only a run that finishes
successfully counts. -/
def replayModule (m : Name) : IO (Option String) := do
  let args := #["env", (← toolPath "leanchecker").toString, toString m]
  let mut last := ""
  for attempt in [1, 2, 3] do
    let (c, out) ← sh "lake" args
    if c == 0 then return none
    unless (trim out).isEmpty || (split out "failed to read file").length > 1 do
      return some s!"leanchecker rejected module {m}: {lastLines 5 out}"
    last := s!"exit code {c} {lastLines 3 out}"
    if attempt < 3 then progress s!"  the replay of {m} stopped early ({last}); trying again ..."
  return some s!"the kernel replay of module {m} could not finish, so nothing is verified. This says nothing about the proofs. Close other programs, or import only the Mathlib files you need. ({last})"

/-- Replay all modules, each in its own run: given several modules, `leanchecker` works on them in
parallel and can crash, because the first to finish frees memory that the others still use. A module
name also covers every module below it, so a file that only lists imports is skipped. -/
def replay (mods : Array Name) : IO (Option String) := do
  for m in mods do
    if ← declaresNothing m then continue
    if let some e ← replayModule m then return some e
  return none

/-- Compare every theorem with its claim. Returns the outcomes, the modules, and whether there is custom notation. -/
unsafe def judgeAll (pr : Project) : IO (Array Outcome × Array Name × Bool) := do
  let signed ← readSigned
  progress "Comparing each theorem with its claim ..."
  withProject pr.name do
    let env ← getEnv
    let os ← pr.items.mapM fun it => do
      let o ← judge pr.name signed it
      let file := match o.decl.bind env.getModuleIdxFor? with
        | some i => "/".intercalate (env.header.moduleNames[i.toNat]!.components.map toString) ++ ".lean"
        | none => ""
      let cited := (← findDocString? env (pr.name ++ it.id.toName ++ `Cited)).getD ""
      return { o with file, cited }
    return (os, env.header.moduleNames.filter pr.name.isPrefixOf, hasCustomSyntax env pr.name)

/-- The theorems that serve as evidence. -/
def evidence (pr : Project) (os : Array Outcome) : Array Name := Id.run do
  let mut decls := os.filterMap (·.decl)
  for o in os do
    if let some (true, _) := o.correction then
      decls := decls.push (pr.name ++ o.item.id.toName ++ `corrected_proved)
  return decls

def checkedFile : System.FilePath := System.mkFilePath [".lake", "leanonly-checked.txt"]

/-- Identifies the Lean version, the compiled files byte for byte, and the theorems used as evidence. -/
def checkedKey (mods decls : Array Name) : IO String := do
  let mut h : UInt64 := hash Lean.versionString
  for m in mods.qsort (toString · < toString ·) do
    let f := (System.mkFilePath ([".lake", "build", "lib", "lean"] ++ m.components.map toString)).addExtension "olean"
    h := mixHash h (hash (toString m))
    for g in [f, f.addExtension "private", f.addExtension "server"] do
      if ← g.pathExists then h := mixHash h (hash (← IO.FS.readBinFile g))
  for d in decls.qsort (toString · < toString ·) do h := mixHash h (hash (toString d))
  return toString h

/-- Write the reports and print the verdicts. -/
unsafe def finish (pr : Project) (os : Array Outcome) (checks : List String) (custom : Bool) : IO String := do
  let html ← withProject pr.name (report pr os checks custom)
  IO.FS.writeFile "report.html" html
  let mut log := ""
  for o in os do
    let mark := match o.signed with
      | "yes" => "" | "changed" => "  [translation changed after approval]" | _ => "  [translation not approved]"
    log := log ++ s!"{(o.verdict.text ++ "             ").take 13} {o.item.label}{mark}\n"
    unless o.verdict == .proved do log := log ++ s!"              {o.why.replace "\n" "\n              "}\n"
    if let some (ok, w) := o.correction then
      log := log ++ s!"              correction: {if ok then "PROVED" else "NOT VERIFIED"} ({w})\n"
  log := log ++ "\n" ++ String.join (checks.map fun c => s!"check: {c}\n") ++ s!"\n{headline os}\n"
  let out ← pdfReport pr os checks
  IO.println s!"\n{log}{"\n".intercalate (out ++ ["Every Lean statement in full: report.html"])}"
  return log

/-- Run all checks, write the report and print the verdicts. -/
unsafe def verifyCore (second : Bool) : IO (Project × Array Outcome × List String × String) := do
  let pr ← readProject
  build
  -- Replay every project declaration through the kernel again, from the compiled files. This comes
  -- first because it needs the most memory, and nothing else is loaded yet.
  progress "Replaying every declaration through the kernel (leanchecker) ..."
  let replayed ← compiledModules pr.name
  let mut broken ← replay replayed
  let (os, mods, custom) ← judgeAll pr
  let mut os := os
  let mut checks := [s!"lake build with Lean {Lean.versionString}: passed"]
  if broken.isNone then
    match mods.find? (!replayed.contains ·) with
    | some m => broken := some s!"module {m} was not replayed through the kernel"
    | none => checks := checks ++ ["leanchecker, kernel replay of the compiled files: passed"]
  -- a second, independent kernel, when this Lean version ships one
  let decls := evidence pr os
  let exporter ← toolPath "leanexport"
  let checker ← toolPath "con-leche"
  if broken.isNone then
    if decls.isEmpty then checks := checks ++ ["second kernel: nothing to check"]
    else if !second then checks := checks ++ ["second kernel: skipped on request"]
    else if !((← exporter.pathExists) && (← checker.pathExists)) then
      checks := checks ++ ["second kernel: this Lean version does not include one, not run"]
    else
      progress "Checking the proofs with a second, independent kernel (con-leche) ..."
      let f := System.mkFilePath [".lake", "leanonly-export.ndjson"]
      let o ← IO.Process.output
        { cmd := "lake", args := #["env", exporter.toString] ++ mods.map toString ++ #["--"] ++ decls.map toString }
      if o.exitCode != 0 then broken := some s!"the export for the second kernel failed: {lastLines 5 o.stderr}"
      else
        IO.FS.writeFile f o.stdout
        let (c, out) ← sh checker.toString #[f.toString]
        IO.FS.removeFile f
        if c == 0 then checks := checks ++ ["con-leche, an independent kernel, on every theorem used as evidence: passed"]
        else broken := some s!"the second kernel (con-leche) did not accept the proofs: {lastLines 5 out}"
  if let some b := broken then
    checks := checks ++ [b]
    os := os.map fun o => { o with verdict := .notVerified, why := b, decl := none, correction := none }
    if ← checkedFile.pathExists then IO.FS.removeFile checkedFile
  else IO.FS.writeFile checkedFile ("\n".intercalate ((← checkedKey mods decls) :: checks))
  let log ← finish pr os checks custom
  return (pr, os, checks, log)

unsafe def verify (second allowConditional : Bool) : IO UInt32 := do
  let (_, os, _, _) ← verifyCore second
  return if os.all fun o => o.verdict == .proved || (allowConditional && o.verdict == .conditional) then 0 else 1

/-- Rebuild the report after a change to `findings.txt`, `results.txt` or the approvals. The kernel checks of the last
`verify` are reused only if the compiled files are the same, byte for byte. -/
unsafe def reportAgain : IO UInt32 := do
  let pr ← readProject
  build
  let (os, mods, custom) ← judgeAll pr
  let old ← if ← checkedFile.pathExists then pure (split (← IO.FS.readFile checkedFile) "\n") else pure []
  match old with
  | key :: checks =>
    if key == (← checkedKey mods (evidence pr os)) then
      discard <| finish pr os checks custom
      return if os.all (·.verdict == .proved) then 0 else 1
  | [] => pure ()
  IO.println "The Lean files changed since the last complete check, or there was none. Run `verify`."
  return 2

unsafe def sign (ids : List String) : IO UInt32 := do
  let pr ← readProject
  build
  let all := ids.contains "--all"
  for i in ids do
    unless i == "--all" || pr.items.any (·.id == i) do
      throw <| IO.userError s!"no result '{i}' in results.txt"
  let prints ← withProject pr.name do
    let env ← getEnv
    return pr.items.filterMap fun it =>
      let c := pr.name ++ it.id.toName ++ `Claim
      if (all || ids.contains it.id) && env.contains c then some (it.id, fingerprint env pr.name c) else none
  let old := (← readSigned).filter fun (a, _) => !prints.any (·.1 == a)
  IO.FS.writeFile "signoff.txt" (String.join ((old ++ prints.toList).map fun (a, b) => s!"{a} {b}\n"))
  IO.println s!"approved: {", ".intercalate (prints.toList.map (·.1))}"
  return 0

/-! ## The evidence package for readers (and GitHub) -/

open Elab Term in
/-- The text of the file being compiled. -/
elab "this_file%" : term => do return mkStrLit (← IO.FS.readFile (← getFileName))

/-- This file, so that the package can carry its own checker. -/
def selfSource : String := this_file%

def ciFile : String := "name: Lean verification
on:
  push:
  pull_request:
  workflow_dispatch:
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: leanprover/lean-action@v1
      - name: Check every result with Lean
        run: lean --run leanonly.lean verify --allow-conditional
"

def howChecked (o : Outcome) : String :=
  match o.verdict with
  | .proved => "Proved in Lean"
  | .conditional => "Proved in Lean from cited results"
  | .disproved => "DISPROVED in Lean"
  | .notVerified => "NOT VERIFIED"

def readme (pr : Project) (os : Array Outcome) (checks : List String) (draft mathlib license : Bool)
    (files lines : Nat) : String := Id.run do
  let name := toString pr.name
  let repo := if pr.repo.isEmpty then s!"OWNER/{name}" else pr.repo
  let by' := if pr.authors.isEmpty then "" else pr.authors ++ ", "
  let cond := os.filter (·.verdict == .conditional)
  let mut r := s!"# {name}: Lean verification of “{pr.paper}”\n\n"
  if draft then
    r := r ++ "> **DRAFT.** Not every result is proved and approved yet. Do not cite this version.\n\n"
  r := r ++ s!"This repository accompanies the paper\n\n> {by'}*{pr.paper}*.\n\n"
  r := r ++ s!"It contains the evidence for {os.size} results of the paper. All of the evidence is in the [Lean 4](https://lean-lang.org) proof assistant, where a small trusted program, the kernel, checks every step of every proof. No other software and no informal argument is used as evidence.\n\n"
  r := r ++ s!"- **{count os .proved}** proved in Lean;\n- **{cond.size}** proved in Lean from results of other papers, which are listed below and which Lean has not proved.\n"
  if draft then r := r ++ s!"- **{count os .disproved}** disproved, **{count os .notVerified}** not verified.\n"
  r := r ++ "\n## Where to find each result\n"
  let mut sec := ""
  for o in os do
    if o.item.sect != sec then
      sec := o.item.sect
      r := r ++ s!"\n### {sec}\n\n| Result | What it says | Status | Lean theorem |\n|---|---|---|---|\n"
    let th := match o.decl with
      | some d => s!"`{d}` in [{o.file}]({o.file})"
      | none => "none"
    r := r ++ s!"| {o.item.label} | {o.item.summary.replace "|" "\\|"} | {howChecked o} | {th} |\n"
  r := r ++ s!"\nFor a result with id `x`, the statement is `{name}.x.Claim`, with the text of the paper above it. "
  r := r ++ s!"The theorem `{name}.x.proved` proves exactly that statement. `{name}.x.nonvacuous` shows that its hypotheses can be satisfied, where that is not obvious.\n"
  r := r ++ "\n## Results taken from other papers\n\n"
  if cond.isEmpty then r := r ++ "None.\n"
  else
    r := r ++ "Lean uses these as explicit hypotheses, never as axioms.\n\n"
    for o in cond do
      r := r ++ s!"- **{o.item.label}** assumes `{pr.name}.{o.item.id}.Cited`: {(trim o.cited).replace "\n" " "}\n"
  r := r ++ s!"\n## Check it yourself\n\nYou need [elan](https://github.com/leanprover/elan) (the Lean installer) and git{if mathlib then ", and about 8 GB of disk space for Mathlib" else ""}.\n\n```bash\ngit clone https://github.com/{repo}.git\ncd {(split repo "/").getLastD name}\n"
  if mathlib then r := r ++ "lake exe cache get            # downloads the prebuilt Mathlib\n"
  r := r ++ s!"lake build                    # checks every proof\nlean --run leanonly.lean verify{if cond.isEmpty then "" else " --allow-conditional"}\nlake env lean Audit.lean      # plain Lean: the axioms behind each theorem\n```\n\n"
  r := r ++ "`leanonly.lean` confirms that each theorem proves exactly its claim and that it uses no axioms beyond Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`), so no `sorry` and no `native_decide`. It then replays all proofs through the kernel and writes `report.html`.\n\n"
  if System.Platform.isWindows then
    r := r ++ "On Windows, use a folder with a short path, and run `lake build` again if it stops with `failed to read file`.\n\n"
  r := r ++ "Reference run by the author (full output in `verification_log.txt`):\n\n" ++ String.join (checks.map fun c => s!"- {c}\n")
  r := r ++ s!"\nLean does not check that a formal statement means the same as the sentence in the paper. To judge that, compare the statements with the paper texts above them{if draft then "" else "; the author has approved each of them"}.\n"
  r := r ++ s!"\n## Contents\n\n| File | Purpose |\n|---|---|\n| `{name}.lean`, `{name}/` | statements and proofs ({files} files, {lines} lines) |\n| `results.txt` | the list of results that are checked |\n| `signoff.txt` | fingerprints of the approved statements; a changed statement fails the check |\n| `leanonly.lean` | the checker, written in Lean |\n| `Audit.lean`, `axioms_audit.txt` | axioms of every theorem, and the expected output |\n| `verification_log.txt` | output of the author's run |\n| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | exact versions |\n"
  let bar := "```"
  r := r ++ s!"\n## How to cite\n\nPlease cite the paper, and this repository as the source of the verification:\n\n{bar}bibtex\n@misc\{{name},\n  author       = \{{pr.authors.replace ", " " and "}},\n  title        = \{\{{name}}: \{L}ean~4 verification of the results of ``{pr.paper}''},\n  version      = \{1.0},\n  howpublished = \{\\url\{https://github.com/{repo}/tree/v1.0}}\n}\n{bar}\n"
  if license then r := r ++ "\n## License\n\nSee [LICENSE](LICENSE).\n"
  return r

/-- Make a zip; packaging only, no evidence depends on it. -/
def zipFolder (parent : System.FilePath) (name zip : String) : IO (Option String) := do
  let (cmd, args) ← if System.Platform.isWindows then
      let root := (← IO.getEnv "SystemRoot").getD "C:\\Windows"
      pure (root ++ "\\System32\\tar.exe", #["-a", "-c", "-f", zip, "--exclude", s!"{name}/.git", name])
    else pure ("zip", #["-q", "-r", zip, name, "-x", s!"{name}/.git/*"])
  let o ← try IO.Process.output { cmd, args, cwd := some parent }
    catch e => return some s!"{e}"
  return if o.exitCode == 0 then none else some (o.stdout ++ o.stderr)

unsafe def bundle (draft second : Bool) : IO UInt32 := do
  unless (← readProject).role == "author" do
    throw <| IO.userError "the package is only for the user's own paper: ask whose paper it is, then put `role: author` in results.txt"
  let (pr, os, checks, log) ← verifyCore second
  let problems ← packageProblems pr os
  let hasLicense ← System.FilePath.pathExists "LICENSE"
  if !problems.isEmpty && !draft then
    IO.println "\nNo evidence package was made, because:"
    for p in problems do IO.println s!"- {p}"
    IO.println "Fix these first, or use `bundle --draft` for an interim package marked DRAFT."
    return 1
  let draft := !problems.isEmpty
  let name := toString pr.name
  let dist : System.FilePath := "dist"
  let out := dist / name
  -- start clean, but keep the git history of a package that is already published
  if ← out.pathExists then
    for e in ← out.readDir do
      unless e.fileName == ".git" do
        if ← e.path.isDir then IO.FS.removeDirAll e.path else IO.FS.removeFile e.path
  IO.FS.createDirAll (out / ".github" / "workflows")
  let main : System.FilePath := s!"{name}.lean"
  let files := #[main] ++ (← if ← System.FilePath.isDir name then leanFiles name else pure #[])
  let mut lines := 0
  for f in files do
    let s := (← IO.FS.readFile f).replace "\r" ""
    lines := lines + (split s "\n").length
    if let some d := (out / f).parent then IO.FS.createDirAll d
    IO.FS.writeFile (out / f) s
  for f in ["lean-toolchain", "results.txt", "signoff.txt", "LICENSE"] do
    if ← System.FilePath.pathExists f then IO.FS.writeFile (out / f) ((← IO.FS.readFile f).replace "\r" "")
  -- the shared Mathlib folder exists only on the author's computer
  let lake := (split ((← IO.FS.readFile "lakefile.toml").replace "\r" "") "\n").filter (!·.startsWith "packagesDir")
  IO.FS.writeFile (out / "lakefile.toml") ("\n".intercalate lake)
  let mathlib := lake.any fun l => (split l "\"mathlib\"").length > 1
  if ← System.FilePath.pathExists "lake-manifest.json" then
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
    IO.FS.writeFile (out / "lake-manifest.json") ((j.setObjVal! "packagesDir" (toJson ".lake/packages")).pretty ++ "\n")
  -- an audit that needs nothing but plain Lean
  let mut audit := s!"import {name}\n/-! For every result: the theorem proves exactly the claim, and these are the axioms it uses. -/\n"
  for o in os do
    if let some d := o.decl then audit := audit ++ s!"\n#check {d}\n#print axioms {d}\n"
  IO.FS.writeFile "Audit.lean" audit
  IO.FS.writeFile (out / "Audit.lean") audit
  progress "Running Audit.lean ..."
  let (c, auditOut) ← sh "lake" #["env", "lean", "Audit.lean"]
  IO.FS.removeFile "Audit.lean"
  unless c == 0 do throw <| IO.userError s!"Audit.lean failed:\n{auditOut}"
  IO.FS.writeFile (out / "axioms_audit.txt") (auditOut.replace "\r" "")
  IO.FS.writeFile (out / "verification_log.txt") log
  IO.FS.writeFile (out / "leanonly.lean") (selfSource.replace "\r" "")
  IO.FS.writeFile (out / ".gitignore") "/.lake/\n/report.html\n/dist/\n"
  IO.FS.writeFile (out / ".gitattributes") "* text=auto eol=lf\n"
  IO.FS.writeFile (out / ".github" / "workflows" / "lean.yml") ciFile
  IO.FS.writeFile (out / "README.md") (readme pr os checks draft mathlib hasLicense files.size lines)
  let zip := s!"{name}_evidence{if draft then "_DRAFT" else ""}.zip"
  if ← (dist / zip).pathExists then IO.FS.removeFile (dist / zip)
  if let some e ← zipFolder dist name zip then
    IO.println s!"The folder {slashes out} is ready, but it could not be zipped: {e}"
    return 1
  IO.println s!"\n{if draft then "DRAFT evidence package" else "Evidence package"}: dist/{zip}\nFolder for GitHub: {slashes out}"
  if draft then
    IO.println "It is a draft because:"
    for p in problems do IO.println s!"- {p}"
  return 0

/-! ### The shared Mathlib

One copy per Lean version in `~/Lean/mathlib-vX.Y.Z/` (`packages/` and `lake-manifest.json`), used by
every project through `packagesDir`, so that Mathlib is downloaded once. -/

def libraryRoot : IO System.FilePath := do
  let some h := (← IO.getEnv "USERPROFILE") <|> (← IO.getEnv "HOME")
    | throw <| IO.userError "cannot find the home folder"
  return System.FilePath.mk h / "Lean"

def libraryDir : IO System.FilePath := return (← libraryRoot) / s!"mathlib-v{Lean.versionString}"

def isBuilt (lib : System.FilePath) : IO Bool :=
  (lib / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean").pathExists

/-- List the shared copies; inside a project that has just downloaded one, also keep its manifest. -/
def library : IO UInt32 := do
  let lib ← libraryDir
  let here : System.FilePath := "lake-manifest.json"
  let kept := lib / "lake-manifest.json"
  if (← isBuilt lib) && !(← kept.pathExists) && (← here.pathExists) then
    IO.FS.writeFile kept (← IO.FS.readFile here)
  let root ← libraryRoot
  let mut found := false
  if ← root.pathExists then
    for e in ← root.readDir do
      if e.fileName.startsWith "mathlib-" then
        found := true
        let ok := (← isBuilt e.path) && (← (e.path / "lake-manifest.json").pathExists)
        IO.println s!"{e.path}: {if ok then "ready" else "INCOMPLETE"}"
  unless found do IO.println s!"no shared Mathlib in {root}"
  let ready := (← isBuilt lib) && (← kept.pathExists)
  IO.println s!"Lean {Lean.versionString}: {if ready then "Mathlib is here, no download needed" else "no Mathlib for this version yet"}"
  return if ready then 0 else 1

def newProject (dir : System.FilePath) (name : String) (mathlib : Bool) : IO UInt32 := do
  unless (name.toList.head?.any Char.isUpper) && name.toList.all Char.isAlphanum do
    throw <| IO.userError "NAME must be CamelCase letters and digits, such as MyPaper"
  if ← (dir / "lakefile.toml").pathExists then
    throw <| IO.userError s!"{dir} already holds a project"
  let v := "v" ++ Lean.versionString
  IO.FS.createDirAll (dir / name)
  IO.FS.writeFile (dir / "lean-toolchain") s!"leanprover/lean4:{v}\n"
  let lib ← libraryDir
  let ready := mathlib && (← isBuilt lib) && (← (lib / "lake-manifest.json").pathExists)
  let pk := if mathlib then s!"packagesDir = \"{(lib / "packages").toString.replace "\\" "/"}\"\n" else ""
  let req := if mathlib then s!"\n[[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = \"{v}\"\n" else ""
  IO.FS.writeFile (dir / "lakefile.toml")
    s!"name = \"{name}\"\nversion = \"0.1.0\"\ndefaultTargets = [\"{name}\"]\n{pk}{req}\n[[lean_lib]]\nname = \"{name}\"\n"
  IO.FS.writeFile (dir / s!"{name}.lean") s!"import {name}.Claims\n-- add one import per section here, such as `import {name}.S2`\n"
  IO.FS.writeFile (dir / name / "Claims.lean")
    s!"{if mathlib then "import Mathlib\n" else ""}/-! Statements only: one `def <id>.Claim : Prop` per result, with the paper's text as docstring. -/\nnamespace {name}\n\nend {name}\n"
  unless ← (dir / "results.txt").pathExists do
    IO.FS.writeFile (dir / "results.txt") s!"project: {name}\npaper: \nauthors: \nrole: \nfile: \nshort: \nrepo: \npublished: \n# id | label | section | one-line summary\n"
  if ready then
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (lib / "lake-manifest.json")))
    let j := (j.setObjVal! "name" (toJson name)).setObjVal! "packagesDir" (toJson ((lib / "packages").toString.replace "\\" "/"))
    IO.FS.writeFile (dir / "lake-manifest.json") (j.pretty ++ "\n")
  IO.println s!"Created {dir} for Lean {v}"
  if ready then IO.println s!"Using the Mathlib already in {lib}. No download needed; do not run `lake update`."
  else if mathlib then
    IO.println s!"No Mathlib for this Lean version in {lib}. To download it there once, run in the project: lake update, lake exe cache get, and then this tool's `library` command."
  return 0

/-- Text between the first `{` and its matching `}`, and what follows. -/
def braced (s : String) : Option (String × String) := Id.run do
  let mut rest := s.toList.dropWhile (· != '{')
  let mut depth := 0
  let mut acc : List Char := []
  while !rest.isEmpty do
    let c := rest.head!
    rest := rest.tail!
    if c == '{' then
      depth := depth + 1
      if depth == 1 then continue
    if c == '}' then
      depth := depth - 1
      if depth == 0 then return some (String.ofList acc.reverse, String.ofList rest)
    acc := c :: acc
  return none

/-- Drop a TeX comment (an unescaped `%` and what follows). -/
def noComment (l : String) : String := Id.run do
  let mut prev := ' '
  let mut acc : List Char := []
  for c in l.toList do
    if c == '%' && prev != '\\' then break
    acc := c :: acc
    prev := c
  return String.ofList acc.reverse

def occurs (s pat : String) : Bool := (split s pat).length > 1

def inventory (tex : System.FilePath) (out? : Option String) : IO UInt32 := do
  let src := (split ((← IO.FS.readFile tex).replace "\r" "") "\n").map noComment
  -- printed numbers, if the paper was compiled
  let aux := tex.withExtension "aux"
  let mut nums : List (String × String) := []
  if ← aux.pathExists then
    for l in split (← IO.FS.readFile aux) "\n" do
      if l.startsWith "\\newlabel" then
        if let some (lab, r) := braced l then
          if let some (body, _) := braced r then
            if let some (n, _) := braced body then nums := (lab, n) :: nums
  -- environment name ↦ printed name
  let mut kinds : List (String × String) := []
  for l in src do
    for p in (split l "\\newtheorem").drop 1 do
      if let some (env, r) := braced p then
        if let some (title, _) := braced r then kinds := (env, title) :: kinds
  let mut rows : Array String := #[]
  let mut sect := "Before the first section"
  let mut secNo := 0
  let mut cur : Option (String × Nat × Option String × String) := none
  let mut ln := 0
  for l in src do
    ln := ln + 1
    for p in (split l "\\section").drop 1 do
      if let some (t, _) := braced p then
        if p.startsWith "*" then sect := t
        else
          secNo := secNo + 1
          sect := s!"{secNo}. {t}"
    if cur.isNone then
      for (env, kind) in kinds do
        if occurs l ("\\begin{" ++ env ++ "}") then cur := some (env, ln, none, kind)
    if let some (env, start, lab, kind) := cur then
      let lab := match split l "\\label" with
        | _ :: r :: _ => lab <|> (braced r).map (·.1)
        | _ => lab
      cur := some (env, start, lab, kind)
      if occurs l ("\\end{" ++ env ++ "}") then
        let no := (lab.bind fun x => nums.lookup x).getD "?"
        let short := String.ofList ((kind.toLower.toList.filter Char.isAlphanum).take 4)
        let tail := if no == "?" then s!"line{start}" else no.replace "." "_"
        let lb := match lab with | some x => ", label " ++ x | none => ""
        rows := rows.push s!"{short}_{tail} | {kind} {no} | {sect} | line {start}{lb}"
        cur := none
  let text := String.join (rows.toList.map (· ++ "\n"))
  match out? with
  | none => IO.print text
  | some o =>
    let before ← if ← System.FilePath.pathExists o then IO.FS.readFile o else pure ""
    IO.FS.writeFile o (before ++ text)
  IO.eprintln s!"{rows.size} results found. Compare with the paper: unnumbered claims and unusual environments are not seen here."
  return 0

def usage : String :=
  "usage: new DIR NAME [--mathlib] | library | inventory PAPER.tex [OUT] | verify [--no-second-kernel] [--allow-conditional] | bundle [--draft] [--no-second-kernel] | report | sign ID ... | sign --all"

unsafe def run : List String → IO UInt32
  | ["new", dir, name] => newProject dir name false
  | ["new", dir, name, "--mathlib"] => newProject dir name true
  | ["library"] => library
  | ["inventory", tex] => inventory tex none
  | ["inventory", tex, out] => inventory tex (some out)
  | "verify" :: fs => do
    if let some f := fs.find? (!["--no-second-kernel", "--allow-conditional"].contains ·) then
      throw <| IO.userError s!"unknown option {f}"
    verify (!fs.contains "--no-second-kernel") (fs.contains "--allow-conditional")
  | "bundle" :: fs => do
    if let some f := fs.find? (!["--no-second-kernel", "--draft"].contains ·) then
      throw <| IO.userError s!"unknown option {f}"
    bundle (fs.contains "--draft") (!fs.contains "--no-second-kernel")
  | ["report"] => reportAgain
  | "sign" :: i :: is => sign (i :: is)
  | _ => do IO.eprintln usage; return 2

end LeanOnly

unsafe def main (args : List String) : IO UInt32 :=
  tryCatch (LeanOnly.run args) fun e => do IO.eprintln s!"ERROR: {e}"; return 2
