import Wheel.S8Grid149Part0
import Wheel.S8Grid149Part1
import Wheel.S8Grid149Part2
import Wheel.S8Grid149Part3
import Wheel.S8Grid149Part4
import Wheel.S8Grid149Part5
import Wheel.S8Grid149Part6
namespace ClosedCusp.S8Grid149
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paid (s : AbelStep) (hs : s∈suffix) : PrimeHeightJob row job s := by
  simp only [suffix,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with eq | hs
  · exact eq ▸ paid1872
  rcases hs with eq | hs
  · exact eq ▸ paid1880
  rcases hs with eq | hs
  · exact eq ▸ paid1888
  rcases hs with eq | hs
  · exact eq ▸ paid1896
  rcases hs with eq | hs
  · exact eq ▸ paid1904
  rcases hs with eq | hs
  · exact eq ▸ paid1912
  rcases hs with eq | hs
  · exact eq ▸ paid1920
  rcases hs with eq | hs
  · exact eq ▸ paid1928
  rcases hs with eq | hs
  · exact eq ▸ paid1936
  rcases hs with eq | hs
  · exact eq ▸ paid1944
  rcases hs with eq | hs
  · exact eq ▸ paid1952
  rcases hs with eq | hs
  · exact eq ▸ paid1960
  rcases hs with eq | hs
  · exact eq ▸ paid1968
  rcases hs with eq | hs
  · exact eq ▸ paid1976
  rcases hs with eq | hs
  · exact eq ▸ paid1984
  rcases hs with eq | hs
  · exact eq ▸ paid1992
  rcases hs with eq | hs
  · exact eq ▸ paid2000
  rcases hs with eq | hs
  · exact eq ▸ paid2008
  rcases hs with eq | hs
  · exact eq ▸ paid2016
  rcases hs with eq | hs
  · exact eq ▸ paid2024
  rcases hs with eq | hs
  · exact eq ▸ paid2032
  rcases hs with eq | hs
  · exact eq ▸ paid2040
  rcases hs with eq | hs
  · exact eq ▸ paid2048
  rcases hs with eq | hs
  · exact eq ▸ paid2056
  rcases hs with eq | hs
  · exact eq ▸ paid2064
  rcases hs with eq | hs
  · exact eq ▸ paid2072
  rcases hs with eq | hs
  · exact eq ▸ paid2080
  rcases hs with eq | hs
  · exact eq ▸ paid2088
  rcases hs with eq | hs
  · exact eq ▸ paid2096
  rcases hs with eq | hs
  · exact eq ▸ paid2104
  rcases hs with eq | hs
  · exact eq ▸ paid2112
  rcases hs with eq | hs
  · exact eq ▸ paid2120
  rcases hs with eq | hs
  · exact eq ▸ paid2128
  rcases hs with eq | hs
  · exact eq ▸ paid2136
  rcases hs with eq | hs
  · exact eq ▸ paid2144
  rcases hs with eq | hs
  · exact eq ▸ paid2152
  rcases hs with eq | hs
  · exact eq ▸ paid2160
  rcases hs with eq | hs
  · exact eq ▸ paid2168
  rcases hs with eq | hs
  · exact eq ▸ paid2176
  rcases hs with eq | hs
  · exact eq ▸ paid2184
  rcases hs with eq | hs
  · exact eq ▸ paid2192
  rcases hs with eq | hs
  · exact eq ▸ paid2200
  rcases hs with eq | hs
  · exact eq ▸ paid2208
  rcases hs with eq | hs
  · exact eq ▸ paid2216
  rcases hs with eq | hs
  · exact eq ▸ paid2224
  rcases hs with eq | hs
  · exact eq ▸ paid2232
  rcases hs with eq | hs
  · exact eq ▸ paid2240
  rcases hs with eq | hs
  · exact eq ▸ paid2248
  rcases hs with eq | hs
  · exact eq ▸ paid2256
  rcases hs with eq | hs
  · exact eq ▸ paid2264
  rcases hs with eq | hs
  · exact eq ▸ paid2272
  rcases hs with eq | hs
  · exact eq ▸ paid2280
  rcases hs with eq | hs
  · exact eq ▸ paid2288
  exact hs ▸ paid2296
#print axioms paid
end ClosedCusp.S8Grid149
