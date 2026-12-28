import VersoBlueprint.Site
import PDEBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual

/-- The blueprint site, built by `lake exe vbp build`. -/
def PDEBlueprint.site : Informal.SiteBuild := fun capture args ↦
  Informal.buildSite capture (%doc PDEBlueprint.Blueprint) args
