import SynchronousBinary.Tsirelson.AppendixB2Data
namespace SynchronousBinary.Tsirelson.AppendixB

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000
theorem entry01 : IntEnclosure trial0 trial1 52660287946695616271685 := by
  unfold IntEnclosure
  decide +kernel

end SynchronousBinary.Tsirelson.AppendixB
