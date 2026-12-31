import Lake
open Lake DSL
package Kourovka1599
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
require PrimeCert from git "https://github.com/b-mehta/PrimeCert" @ "5c55752a2fcdf49b8d67f93484414d5f79231295"
@[default_target] lean_lib Kourovka where
  globs := #[.submodules `Kourovka]

-- P3Group, Li Xiang, pinned licensed vendor/; see NOTICE-ORIGIN.md.
lean_lib P3Group where
  srcDir := "vendor/p3group"
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩, ⟨`maxSynthPendingDepth, 3⟩]

-- R8 direct kernel certificate module, exact Colab wrapper.
lean_lib R8DAG where
  roots := #[`R8DAG]
