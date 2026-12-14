module

public import Lean
public import PreorderFilter

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, extended compiler-override
and meta/IO/partial source guard, and specification-lock audit for `PreorderFilter`
(Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `PreorderFilter.Statement` `.olean` isolation check:**
   imports `PreorderFilter.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `PreorderFilter.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `PreorderFilter.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `PreorderFilter/Master.lean`
   and every top-level `: Prop` specification in `PreorderFilter/Statement.lean`.
2. **Tier 1a — Computable real, Finset, and specification definitions (`!isNoncomputable && !isUnsafe`,
   standard `{propext, Classical.choice, Quot.sound}`):** covers exported computable definitions
   whose Mathlib `ℝ`, `Set`, or specification proof terms touch `Classical.choice`.
3. **Tier 1b — Choice-free discrete computable definitions (`!isNoncomputable && !isUnsafe`,
   strictly `{propext, Quot.sound}` — zero `Classical.choice`):** covers pure discrete
   graph, polymatroid rank, harmonic, shadow-certificate, and `Int` fixed-point reflection
   definitions.
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   headline and principal theorems spanning all 12 proof modules.
5. **Tier 3 — Fail-closed compiler-override, `unsafe`, and extended meta/IO/partial source guard:**
   scans `PreorderFilter.lean`, all 13 `.lean` files in `PreorderFilter/`, and
   `scripts/specification_checks.lean` (15 files total) after stripping nested block/line
   comments, string literals, raw strings, and char literals (keeping `«...»` guillemets
   atomic), failing closed if any `unsafe`, `implemented_by`, `csimp`, attribute
   `implemented_by`/`extern`/`csimp`, or extended forbidden token (`partial`, `initialize`,
   `builtin_initialize`, `run_cmd`, `IO.`, `Lean.Elab`, `opaque`, `macro`, `macro_rules`,
   `syntax`) appears.
-/

section StatementLocks

example : PreorderFilter.MainTheorem1Spec :=
  PreorderFilter.mainTheorem1Spec

example : PreorderFilter.MainTheorem2Spec :=
  PreorderFilter.mainTheorem2Spec

example : PreorderFilter.MainTheorem3Spec :=
  PreorderFilter.mainTheorem3Spec

example : PreorderFilter.MainTheorem4Spec :=
  PreorderFilter.mainTheorem4Spec

example : PreorderFilter.NonVacuitySpec :=
  PreorderFilter.nonVacuitySpec

example :
    PreorderFilter.MainTheorem1Spec ∧ PreorderFilter.MainTheorem2Spec ∧
      PreorderFilter.MainTheorem3Spec ∧ PreorderFilter.MainTheorem4Spec ∧
      PreorderFilter.NonVacuitySpec :=
  PreorderFilter.preorderFilterMaster

end StatementLocks

namespace AuditHelpers

meta section

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "PreorderFilter" || s.startsWith "PreorderFilter."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def containsDottedPrefix (s : String) (lhs : String) (rhs? : Option String := none) : Bool := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  while i < n do
    if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      let tok := String.ofList buf.toList
      if tok == lhs && j < n && cs[j]! == '.' then
        match rhs? with
        | none => return true
        | some want =>
          let mut k := j + 1
          let mut buf2 : Array Char := #[]
          while k < n && isIdentChar cs[k]! do
            buf2 := buf2.push cs[k]!
            k := k + 1
          if String.ofList buf2.toList == want then
            return true
      i := j
    else
      i := i + 1
  return false

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: PreorderFilter.Statement .olean Isolation Check ==="
  let stmtMod : Name := `PreorderFilter.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable real, Finset, and specification defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `PreorderFilter.stdBasisVec,
    `PreorderFilter.dilatedSet,
    `PreorderFilter.latticePoints,
    `PreorderFilter.MinkowskiPolytopeContainsOne,
    `PreorderFilter.draconianFinset,
    `PreorderFilter.IsEhrhartPoly,
    `PreorderFilter.IsMagicPositive,
    `PreorderFilter.IsRealRooted,
    `PreorderFilter.harmonicRat,
    `PreorderFilter.circulantGraph,
    `PreorderFilter.acyclicBand3Graph,
    `PreorderFilter.circulantDisjointEdge,
    `PreorderFilter.singleFullGraph,
    `PreorderFilter.IntegralPolymatroid.Valid,
    `PreorderFilter.polymatroidPolytope,
    `PreorderFilter.pgRankFn,
    `PreorderFilter.pgPolymatroid,
    `PreorderFilter.rank2RankFn,
    `PreorderFilter.rank2Polymatroid,
    `PreorderFilter.rank2ClassSize,
    `PreorderFilter.rank2IndepPolytope,
    `PreorderFilter.rank2BasePolytope,
    `PreorderFilter.MainTheorem1Spec,
    `PreorderFilter.MainTheorem2Spec,
    `PreorderFilter.MainTheorem3Spec,
    `PreorderFilter.MainTheorem4Spec,
    `PreorderFilter.NonVacuitySpec
  ]
  IO.println "=== Tier 1a: Computable Real/Finset/Spec Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free discrete computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := [
    `PreorderFilter.weightUnitLast,
    `PreorderFilter.cubeAugGraph,
    `PreorderFilter.cubeAugWeight,
    `PreorderFilter.rank2AddFree,
    `PreorderFilter.rank2IncrClass,
    `PreorderFilter.twoClassMap,
    `PreorderFilter.threeClassMap,
    `PreorderFilter.shadowHall,
    `PreorderFilter.shadowValidS,
    `PreorderFilter.shadowAltSum,
    `PreorderFilter.shadowContribLoop,
    `PreorderFilter.shadowContribInt,
    `PreorderFilter.concTriple,
    `PreorderFilter.concErrBound,
    `PreorderFilter.concCheckBool,
    `PreorderFilter.infCertData,
    `PreorderFilter.infErrBase,
    `PreorderFilter.infCheckBool
  ]
  IO.println "=== Tier 1b: Choice-Free Discrete Computable Defs (strictly [propext, Quot.sound], zero choice) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 12 proof modules
  let tier2Targets : List Name := [
    -- Master (7)
    `PreorderFilter.mainTheorem1Spec,
    `PreorderFilter.mainTheorem2Spec,
    `PreorderFilter.mainTheorem3Spec,
    `PreorderFilter.mainTheorem4Spec,
    `PreorderFilter.nonVacuitySpec,
    `PreorderFilter.preorderFilterMaster,
    `PreorderFilter.universal_disproofs_and_cube_aug,
    -- TreeFlow (5)
    `PreorderFilter.cutFlow_conserve_left,
    `PreorderFilter.cutFlow_conserve_right,
    `PreorderFilter.eq_cutFlow_of_conserve,
    `PreorderFilter.isTree_insert_erase_of_mem_path,
    `PreorderFilter.pow3_edge_ne_treePot_sum,
    -- Postnikov (9)
    `PreorderFilter.pgPolymatroid_valid,
    `PreorderFilter.mem_coordSimplex_iff,
    `PreorderFilter.minkowskiPolytope_eq_polymatroidPolytope,
    `PreorderFilter.minkowskiPolytopeContainsOne_iff_hall,
    `PreorderFilter.minkowskiPolytopeContainsOne_iff_exists_matching,
    `PreorderFilter.minkowskiLatticePoints_finite_and_card,
    `PreorderFilter.existsUnique_wRegularTree,
    `PreorderFilter.card_genDraconian_eq_dual,
    `PreorderFilter.postnikov_ehrhart,
    -- MagicDisproof (9)
    `PreorderFilter.magicPoly_inversion,
    `PreorderFilter.magicPoly_pgEhrhartPoly,
    `PreorderFilter.magicPoly_coeff_zero_and_one,
    `PreorderFilter.magicPoly_coeff_one_nonneg,
    `PreorderFilter.magicPoly_unit_coeff_top_and_pred,
    `PreorderFilter.circulantGraph_cNm1,
    `PreorderFilter.circulantGraph_odd_disproof,
    `PreorderFilter.acyclicBand3Graph_cNm1,
    `PreorderFilter.circulantDisjointEdge_disproof,
    -- MagicShadows (3)
    `PreorderFilter.vertex_contrib_eq_shadowContribInt,
    `PreorderFilter.cNm1_nonneg_n4,
    `PreorderFilter.cNm1_nonneg_n5,
    -- MagicSharp (5)
    `PreorderFilter.magicPositive_n1,
    `PreorderFilter.magicPositive_n2,
    `PreorderFilter.magicPositive_n3,
    `PreorderFilter.mainTheorem2_proved,
    `PreorderFilter.pgEhrhartPoly_perm_right,
    -- Rank2Bridge (8)
    `PreorderFilter.hStarPoly_binomial_basis,
    `PreorderFilter.rank2Polymatroid_valid,
    `PreorderFilter.rank2IndepPolytope_latticePointCount,
    `PreorderFilter.rank2BasePolytope_latticePointCount,
    `PreorderFilter.rank2Indep_ehrhart_and_hStar,
    `PreorderFilter.rank2Base_ehrhart_and_hStar,
    `PreorderFilter.rank2AddFree_bridge,
    `PreorderFilter.rank2IncrClass_bridge,
    -- LaguerreDisproof (6)
    `PreorderFilter.isRealRooted_laguerre_rat,
    `PreorderFilter.isRealRooted_recScaledPoly,
    `PreorderFilter.not_isRealRooted_of_recScaled_laguerre_viol,
    `PreorderFilter.rank2IndepHStarCoeff_threeClass3,
    `PreorderFilter.conc_int_cert_pass,
    `PreorderFilter.concrete_disproof_3e,
    -- InfiniteFamily (3)
    `PreorderFilter.inf_int_cert_pass,
    `PreorderFilter.infinite_disproof_3f,
    `PreorderFilter.mainTheorem3_proved,
    -- Boundaries (8)
    `PreorderFilter.rank2IndepHStarPoly_twoClass,
    `PreorderFilter.rank2IndepHStarPoly_threeClass1,
    `PreorderFilter.rank2IndepHStarPoly_threeClass2,
    `PreorderFilter.rodrigues_jacobi_identity,
    `PreorderFilter.jacobiHypergeom_isRealRooted,
    `PreorderFilter.c63_hStarPoly_eq,
    `PreorderFilter.c63_separation_4c,
    `PreorderFilter.nonVacuity_proved,
    -- Problem64 (3)
    `PreorderFilter.permCycleSum_succ,
    `PreorderFilter.cyclePolyS_eq_factorial_mul_thawinrakS,
    `PreorderFilter.cyclePolyT_eq_factorial_mul_thawinrakT,
    -- CubeAug (4)
    `PreorderFilter.posDraconian_cube_aug_law,
    `PreorderFilter.minkowskiPolytope_cubeAug_eq,
    `PreorderFilter.cubeAug_magicPoly_and_integrality,
    `PreorderFilter.mainTheorem4_proved
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 12 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override, unsafe, and extended meta/IO/partial source guard
  IO.println "=== Tier 3: Exported .lean Compiler-Override, Unsafe & Extended Meta/IO/Partial Source Guard ==="
  let pkgDir : System.FilePath := "PreorderFilter"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["PreorderFilter.lean", "scripts/specification_checks.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 15 then
    violations := violations.push
      s!"[Tier 3] expected exactly 15 non-exempt .lean files (13 modules + barrel + specification_checks), found {leanFiles.size}"
  let forbiddenIdents : List String := [
    "unsafe", "implemented_by", "csimp",
    "partial", "initialize", "builtin_initialize", "run_cmd",
    "opaque", "macro", "macro_rules", "syntax"
  ]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    if AuditHelpers.containsDottedPrefix stripped "IO" none then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `IO.`"
    if AuditHelpers.containsDottedPrefix stripped "Lean" (some "Elab") then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `Lean.Elab`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe/implemented_by/extern/csimp/partial/initialize/run_cmd/IO./Lean.Elab/opaque/macro/syntax)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable real/spec defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free discrete computable defs, [propext, Quot.sound]), Tier 2 ({tier2Targets.length} principal theorems across 12 proof modules), Tier 3 ({leanFiles.size} non-exempt .lean files clean)."
