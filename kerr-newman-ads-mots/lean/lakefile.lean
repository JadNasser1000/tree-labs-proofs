import Lake
open Lake DSL

package «kerr_newman_ads_mots» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib «KerrNewmanAdSMOTS» where
  globs := #[.andSubmodules `KerrNewmanAdSMOTS]
