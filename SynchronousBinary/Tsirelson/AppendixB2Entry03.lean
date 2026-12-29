import SynchronousBinary.Tsirelson.AppendixB2Data
namespace SynchronousBinary.Tsirelson.AppendixB

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000
theorem entry03 : IntEnclosure trial0 trial3 43522692748352245503375 := by
  unfold IntEnclosure
  decide +kernel

end SynchronousBinary.Tsirelson.AppendixB
