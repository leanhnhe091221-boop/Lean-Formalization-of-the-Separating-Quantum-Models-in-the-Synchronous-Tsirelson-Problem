import SynchronousBinary.Tsirelson.ContrastPolar
import SynchronousBinary.Tsirelson.LocalChart

/-! Uniform analytic charts and the explicit sign-test Hessian give the
five-dimensional cluster comparison of §16.3. -/
namespace SynchronousBinary.Tsirelson.Dual.Clusters

theorem shifted_identification (K : Band.Edges) (hK : ∀ i j, K i j = K j i) :
    ShiftedChartIdentification K :=
  shifted_identification_of_charts K hK physical_charts

theorem physical_cluster_variation (K : Band.Edges) (hK : ∀ i j, K i j = K j i) :
    ClusterVariation K :=
  shifted_cluster_variation K (shifted_identification K hK)

end SynchronousBinary.Tsirelson.Dual.Clusters
