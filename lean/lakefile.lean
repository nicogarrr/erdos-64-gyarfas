import Lake
open Lake DSL

package «lean-cabina» where
  version := v!"0.1.0"

@[default_target]
lean_lib Cabina where
  roots := #[`Cabina]
