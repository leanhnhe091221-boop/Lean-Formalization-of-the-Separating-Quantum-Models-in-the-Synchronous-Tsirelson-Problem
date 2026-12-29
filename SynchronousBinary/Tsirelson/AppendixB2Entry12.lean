import SynchronousBinary.Tsirelson.AppendixB2Data
namespace SynchronousBinary.Tsirelson.AppendixB

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000
theorem entry12 : IntEnclosure trial1 trial2 47514682348351893788147 := by
  unfold IntEnclosure
  decide +kernel

end SynchronousBinary.Tsirelson.AppendixB
