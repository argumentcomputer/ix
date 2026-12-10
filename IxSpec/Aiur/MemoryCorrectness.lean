import Aiur.AST

namespace Aiur

/-- Canonical entry values: the address map is immaterial because arguments contain no pointers. -/
def entryValues [Zero F] (args : List (SourceValue F)) : List (Value F) :=
  args.map (Value.mapAddress (fun _ => 0))

end Aiur
