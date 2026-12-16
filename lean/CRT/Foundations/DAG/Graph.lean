module

@[expose] public section

namespace Incidence

namespace AffineGraph

/-- Ordered endpoints. Parallel edges and loops are distinct named occurrences.
The historical namespace is retained for compatibility with graph operators. -/
structure Graph (V : Type u) (E : Type v) where
  source : E → V
  target : E → V

end AffineGraph
end Incidence
