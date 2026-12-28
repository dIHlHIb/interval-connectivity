import Separation
import Reduction

namespace StreamGraph

theorem uniqueLower : CommunicationBound := Encoding.wide Differences.separation

theorem connectivityLower : ConnectivityBound := Encoding.transferBound uniqueLower

#print axioms uniqueLower
#print axioms connectivityLower

end StreamGraph
