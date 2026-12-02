/-
导出本项目全部常量的依赖关系（只保留项目内部常量），供 DEPENDENCY.md 的
图与树使用。不作为 `lake build` 的目标，单独运行：

    lake env lean analysis/ExportDeps.lean

输出 `analysis/deps.tsv`，每行：

    模块 \t 种类 \t 名字 \t 直接依赖（逗号分隔） \t 传递依赖（逗号分隔）

种类取 `thm` / `def` / `ctor` / `rec` / `ind` / `other`。
-/
import UnifiedField
import Vec3Calculus
import HelixCalculus
import MomentumCalculus
import GravityCalculus
import LorentzReal
import FieldChecks
import MovingFieldCalculus
import NuclearFieldChecks
import SolidAngleMeasure
import PointChargeSource
import InertialForceChecks
import HelixSourceChecks
import NuclearComparison
import CommonSourceChecks
import MovingChargeFlux
import MaxwellSourceReduction
import MovingChargeIntegrability
import CommonSourceLaw
import SectorSource
import NuclearCoupling
import NuclearSource
import SectorMerge
import StreamlineFamily
import EllipsoidArea
import EllipsoidFlux
import SurfaceMeasure
import BoxFlux
import FieldSmooth
import FieldTrace
import FieldCoords
import FieldBox
import FieldWeak
import MaxwellVacuum
import BoxShell
import Cutoff
import GridPartition
import Bump
import FieldCover
import FieldCompact
import FieldCompact2

open Lean Elab Command

/-- 本项目模块名（用于把常量归属到模块）。 -/
def projectModules : NameSet :=
  .ofList
    [`UnifiedField, `Vec3Calculus, `HelixCalculus, `MomentumCalculus, `GravityCalculus,
     `LorentzReal, `FieldChecks, `MovingFieldCalculus, `NuclearFieldChecks,
     `SolidAngleMeasure, `PointChargeSource, `InertialForceChecks, `HelixSourceChecks,
     `NuclearComparison, `CommonSourceChecks, `MovingChargeFlux, `MaxwellSourceReduction,
     `MovingChargeIntegrability, `CommonSourceLaw, `SectorSource, `NuclearCoupling,
     `NuclearSource, `SectorMerge, `StreamlineFamily, `EllipsoidArea, `EllipsoidFlux,
     `SurfaceMeasure, `BoxFlux, `FieldSmooth, `FieldTrace, `FieldCoords, `FieldBox,
     `FieldWeak, `MaxwellVacuum, `BoxShell, `Cutoff, `GridPartition, `Bump,
     `FieldCover, `FieldCompact, `FieldCompact2]

def kindOf (c : ConstantInfo) : String :=
  if c.isTheorem then "thm"
  else match c with
    | .defnInfo _ => "def"
    | .thmInfo _ => "thm"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .inductInfo _ => "ind"
    | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec"
    | _ => "other"

/-- 名字是否属于本项目（按模块归属判断），排除自动生成的名字。 -/
def isProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | none => false
    | some mod => projectModules.contains mod && !n.isInternalDetail

/-- 传递闭包：从 roots 出发，沿项目内常量展开。 -/
partial def transitiveDeps (env : Environment) (roots : NameSet) : NameSet :=
  let rec go (frontier : Array Name) (acc : NameSet) : NameSet :=
    if frontier.isEmpty then acc
    else Id.run do
      let mut next := #[]
      let mut acc := acc
      for n in frontier do
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet.toArray do
            if isProject env d && !acc.contains d then
              acc := acc.insert d
              next := next.push d
      go next acc
  go roots.toArray {}

elab "#export_deps" : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  for (n, _) in env.constants.toList do
    if !isProject env n then continue
    let some ci := env.find? n | continue
    let mod :=
      match env.getModuleIdxFor? n with
      | some idx => (env.header.moduleNames[idx.toNat]?).getD `unknown |>.toString
      | none => "unknown"
    let direct := ci.getUsedConstantsAsSet.toArray.filterMap fun d =>
      if isProject env d then some d.toString else none
    let trans := (transitiveDeps env (NameSet.ofList [n])).toArray.map (·.toString)
    lines := lines.push s!"{mod}\t{kindOf ci}\t{n}\t{",".intercalate direct.toList}\t{",".intercalate trans.toList}"
  let out := "\n".intercalate lines.toList
  IO.FS.writeFile "analysis/deps.tsv" (out ++ "\n")
  logInfo s!"导出 {lines.size} 个常量 → analysis/deps.tsv"

#export_deps
