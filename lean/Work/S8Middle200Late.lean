import S8Middle200Core
import S8Middle200DenseWheel
import S8Middle200Plans
import S8Middle200Wheel

-- SmoothPrices.MiddleAux.R200Light.Physical360
section
namespace ClosedCusp.Aux200LightFunding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1320.paid pe
  · exact Aux200Receipt1324.paid pe
  · exact Aux200Receipt1328.paid pe
  · exact Aux200Receipt1332.paid pe
  · exact Aux200Receipt1336.paid pe
  · exact Aux200Receipt1340.paid pe
  · exact Aux200Receipt1344.paid pe
  · exact Aux200Receipt1348.paid pe
  · exact Aux200Receipt1352.paid pe
  · exact Aux200Receipt1356.paid pe
  · exact Aux200Receipt1360.paid pe
  · exact Aux200Receipt1364.paid pe
  · exact Aux200Receipt1368.paid pe
  · exact Aux200Receipt1372.paid pe
  · exact Aux200Receipt1376.paid pe
  · exact Aux200Receipt1380.paid pe
  · exact Aux200Receipt1384.paid pe
  · exact Aux200Receipt1388.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1392.paid pe
  · exact Aux200Receipt1396.paid pe
  · exact Aux200Receipt1400.paid pe
  · exact Aux200Receipt1404.paid pe
  · exact Aux200Receipt1408.paid pe
  · exact Aux200Receipt1412.paid pe
  · exact Aux200Receipt1416.paid pe
  · exact Aux200Receipt1420.paid pe
  · exact Aux200Receipt1424.paid pe
  · exact Aux200Receipt1428.paid pe
  · exact Aux200Receipt1432.paid pe
  · exact Aux200Receipt1436.paid pe
  · exact Aux200Receipt1440.paid pe
  · exact Aux200Receipt1444.paid pe
  · exact Aux200Receipt1448.paid pe
  · exact Aux200Receipt1452.paid pe
  · exact Aux200Receipt1456.paid pe
  · exact Aux200Receipt1460.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1464.paid pe
  · exact Aux200Receipt1468.paid pe
  · exact Aux200Receipt1472.paid pe
  · exact Aux200Receipt1476.paid pe
  · exact Aux200Receipt1480.paid pe
  · exact Aux200Receipt1484.paid pe
  · exact Aux200Receipt1488.paid pe
  · exact Aux200Receipt1492.paid pe
  · exact Aux200Receipt1496.paid pe
  · exact Aux200Receipt1500.paid pe
  · exact Aux200Receipt1504.paid pe
  · exact Aux200Receipt1508.paid pe
  · exact Aux200Receipt1512.paid pe
  · exact Aux200Receipt1516.paid pe
  · exact Aux200Receipt1520.paid pe
  · exact Aux200Receipt1524.paid pe
  · exact Aux200Receipt1528.paid pe
  · exact Aux200Receipt1532.paid pe
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1536.paid pe
  · exact Aux200Receipt1540.paid pe
  · exact Aux200Receipt1544.paid pe
  · exact Aux200Receipt1548.paid pe
  · exact Aux200Receipt1552.paid pe
  · exact Aux200Receipt1556.paid pe
  · exact Aux200Receipt1560.paid pe
  · exact Aux200Receipt1564.paid pe
  · exact Aux200Receipt1568.paid pe
  · exact Aux200Receipt1572.paid pe
  · exact Aux200Receipt1576.paid pe
  · exact Aux200Receipt1580.paid pe
  · exact Aux200Receipt1584.paid pe
  · exact Aux200Receipt1588.paid pe
  · exact Aux200Receipt1592.paid pe
  · exact Aux200Receipt1596.paid pe
  · exact Aux200Receipt1600.paid pe
  · exact Aux200Receipt1604.paid pe
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1608.paid pe
  · exact Aux200Receipt1612.paid pe
  · exact Aux200Receipt1616.paid pe
  · exact Aux200Receipt1620.paid pe
  · exact Aux200Receipt1624.paid pe
  · exact Aux200Receipt1628.paid pe
  · exact Aux200Receipt1632.paid pe
  · exact Aux200Receipt1636.paid pe
  · exact Aux200Receipt1640.paid pe
  · exact Aux200Receipt1644.paid pe
  · exact Aux200Receipt1648.paid pe
  · exact Aux200Receipt1652.paid pe
  · exact Aux200Receipt1656.paid pe
  · exact Aux200Receipt1660.paid pe
  · exact Aux200Receipt1664.paid pe
  · exact Aux200Receipt1668.paid pe
  · exact Aux200Receipt1672.paid pe
  · exact Aux200Receipt1676.paid pe
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1680.paid pe
  · exact Aux200Receipt1684.paid pe
  · exact Aux200Receipt1688.paid pe
  · exact Aux200Receipt1692.paid pe
  · exact Aux200Receipt1696.paid pe
  · exact Aux200Receipt1700.paid pe
  · exact Aux200Receipt1704.paid pe
  · exact Aux200Receipt1708.paid pe
  · exact Aux200Receipt1712.paid pe
  · exact Aux200Receipt1716.paid pe
  · exact Aux200Receipt1720.paid pe
  · exact Aux200Receipt1724.paid pe
  · exact Aux200Receipt1728.paid pe
  · exact Aux200Receipt1732.paid pe
  · exact Aux200Receipt1736.paid pe
  · exact Aux200Receipt1740.paid pe
  · exact Aux200Receipt1744.paid pe
  · exact Aux200Receipt1748.paid pe
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1752.paid pe
  · exact Aux200Receipt1756.paid pe
  · exact Aux200Receipt1760.paid pe
  · exact Aux200Receipt1764.paid pe
  · exact Aux200Receipt1768.paid pe
  · exact Aux200PureFixed1772.paid pe
  · exact Aux200PureFixed1776.paid pe
  · exact Aux200PureFixed1780.paid pe
  · exact Aux200PureFixed1784.paid pe
  · exact Aux200PureFixed1788.paid pe
  · exact Aux200PureFixed1792.paid pe
  · exact Aux200PureFixed1796.paid pe
  · exact Aux200PureFixed1800.paid pe
  · exact Aux200PureFixed1804.paid pe
  · exact Aux200PureFixed1808.paid pe
  · exact Aux200PureFixed1812.paid pe
  · exact Aux200PureFixed1816.paid pe
  · exact Aux200PureFixed1820.paid pe
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200PureFixed1824.paid pe
  · exact Aux200PureFixed1828.paid pe
  · exact Aux200PureFixed1832.paid pe
  · exact Aux200PureFixed1836.paid pe
  · exact Aux200PureFixed1840.paid pe
  · exact Aux200PureFixed1844.paid pe
  · exact Aux200PureFixed1848.paid pe
  · exact Aux200PureFixed1852.paid pe
  · exact Aux200PureFixed1856.paid pe
  · exact Aux200PureFixed1860.paid pe
  · exact Aux200PureFixed1864.paid pe
  · exact Aux200PureFixed1868.paid pe
  · exact Aux200PureFixed1872.paid pe
  · exact Aux200PureFixed1876.paid pe
  · exact Aux200PureFixed1880.paid pe
  · exact Aux200LightWAt1884t2302Part0.paid1884
  · exact Aux200LightWAt1884t2302Part0.paid1886
  · exact Aux200LightWAt1884t2302Part0.paid1888
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part0.paid1890
  · exact Aux200LightWAt1884t2302Part0.paid1892
  · exact Aux200LightWAt1884t2302Part0.paid1894
  · exact Aux200LightWAt1884t2302Part0.paid1896
  · exact Aux200LightWAt1884t2302Part0.paid1898
  · exact Aux200LightWAt1884t2302Part1.paid1900
  · exact Aux200LightWAt1884t2302Part1.paid1902
  · exact Aux200LightWAt1884t2302Part1.paid1904
  · exact Aux200LightWAt1884t2302Part1.paid1906
  · exact Aux200LightWAt1884t2302Part1.paid1908
  · exact Aux200LightWAt1884t2302Part1.paid1910
  · exact Aux200LightWAt1884t2302Part1.paid1912
  · exact Aux200LightWAt1884t2302Part1.paid1914
  · exact Aux200LightWAt1884t2302Part2.paid1916
  · exact Aux200LightWAt1884t2302Part2.paid1918
  · exact Aux200LightWAt1884t2302Part2.paid1920
  · exact Aux200LightWAt1884t2302Part2.paid1922
  · exact Aux200LightWAt1884t2302Part2.paid1924
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part2.paid1926
  · exact Aux200LightWAt1884t2302Part2.paid1928
  · exact Aux200LightWAt1884t2302Part2.paid1930
  · exact Aux200LightWAt1884t2302Part3.paid1932
  · exact Aux200LightWAt1884t2302Part3.paid1934
  · exact Aux200LightWAt1884t2302Part3.paid1936
  · exact Aux200LightWAt1884t2302Part3.paid1938
  · exact Aux200LightWAt1884t2302Part3.paid1940
  · exact Aux200LightWAt1884t2302Part3.paid1942
  · exact Aux200LightWAt1884t2302Part3.paid1944
  · exact Aux200LightWAt1884t2302Part3.paid1946
  · exact Aux200LightWAt1884t2302Part4.paid1948
  · exact Aux200LightWAt1884t2302Part4.paid1950
  · exact Aux200LightWAt1884t2302Part4.paid1952
  · exact Aux200LightWAt1884t2302Part4.paid1954
  · exact Aux200LightWAt1884t2302Part4.paid1956
  · exact Aux200LightWAt1884t2302Part4.paid1958
  · exact Aux200LightWAt1884t2302Part4.paid1960
#print axioms block522
end ClosedCusp.Aux200LightFunding
end

-- SmoothPrices.MiddleAux.R200Light.Physical540
section
namespace ClosedCusp.Aux200LightFunding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part4.paid1962
  · exact Aux200LightWAt1884t2302Part5.paid1964
  · exact Aux200LightWAt1884t2302Part5.paid1966
  · exact Aux200LightWAt1884t2302Part5.paid1968
  · exact Aux200LightWAt1884t2302Part5.paid1970
  · exact Aux200LightWAt1884t2302Part5.paid1972
  · exact Aux200LightWAt1884t2302Part5.paid1974
  · exact Aux200LightWAt1884t2302Part5.paid1976
  · exact Aux200LightWAt1884t2302Part5.paid1978
  · exact Aux200LightWAt1884t2302Part6.paid1980
  · exact Aux200LightWAt1884t2302Part6.paid1982
  · exact Aux200LightWAt1884t2302Part6.paid1984
  · exact Aux200LightWAt1884t2302Part6.paid1986
  · exact Aux200LightWAt1884t2302Part6.paid1988
  · exact Aux200LightWAt1884t2302Part6.paid1990
  · exact Aux200LightWAt1884t2302Part6.paid1992
  · exact Aux200LightWAt1884t2302Part6.paid1994
  · exact Aux200LightWAt1884t2302Part7.paid1996
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part7.paid1998
  · exact Aux200LightWAt1884t2302Part7.paid2000
  · exact Aux200LightWAt1884t2302Part7.paid2002
  · exact Aux200LightWAt1884t2302Part7.paid2004
  · exact Aux200LightWAt1884t2302Part7.paid2006
  · exact Aux200LightWAt1884t2302Part7.paid2008
  · exact Aux200LightWAt1884t2302Part7.paid2010
  · exact Aux200LightWAt1884t2302Part8.paid2012
  · exact Aux200LightWAt1884t2302Part8.paid2014
  · exact Aux200LightWAt1884t2302Part8.paid2016
  · exact Aux200LightWAt1884t2302Part8.paid2018
  · exact Aux200LightWAt1884t2302Part8.paid2020
  · exact Aux200LightWAt1884t2302Part8.paid2022
  · exact Aux200LightWAt1884t2302Part8.paid2024
  · exact Aux200LightWAt1884t2302Part8.paid2026
  · exact Aux200LightWAt1884t2302Part9.paid2028
  · exact Aux200LightWAt1884t2302Part9.paid2030
  · exact Aux200LightWAt1884t2302Part9.paid2032
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part9.paid2034
  · exact Aux200LightWAt1884t2302Part9.paid2036
  · exact Aux200LightWAt1884t2302Part9.paid2038
  · exact Aux200LightWAt1884t2302Part9.paid2040
  · exact Aux200LightWAt1884t2302Part9.paid2042
  · exact Aux200LightWAt1884t2302Part10.paid2044
  · exact Aux200LightWAt1884t2302Part10.paid2046
  · exact Aux200LightWAt1884t2302Part10.paid2048
  · exact Aux200LightWAt1884t2302Part10.paid2050
  · exact Aux200LightWAt1884t2302Part10.paid2052
  · exact Aux200LightWAt1884t2302Part10.paid2054
  · exact Aux200LightWAt1884t2302Part10.paid2056
  · exact Aux200LightWAt1884t2302Part10.paid2058
  · exact Aux200LightWAt1884t2302Part11.paid2060
  · exact Aux200LightWAt1884t2302Part11.paid2062
  · exact Aux200LightWAt1884t2302Part11.paid2064
  · exact Aux200LightWAt1884t2302Part11.paid2066
  · exact Aux200LightWAt1884t2302Part11.paid2068
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part11.paid2070
  · exact Aux200LightWAt1884t2302Part11.paid2072
  · exact Aux200LightWAt1884t2302Part11.paid2074
  · exact Aux200LightWAt1884t2302Part12.paid2076
  · exact Aux200LightWAt1884t2302Part12.paid2078
  · exact Aux200LightWAt1884t2302Part12.paid2080
  · exact Aux200LightWAt1884t2302Part12.paid2082
  · exact Aux200LightWAt1884t2302Part12.paid2084
  · exact Aux200LightWAt1884t2302Part12.paid2086
  · exact Aux200LightWAt1884t2302Part12.paid2088
  · exact Aux200LightWAt1884t2302Part12.paid2090
  · exact Aux200LightWAt1884t2302Part13.paid2092
  · exact Aux200LightWAt1884t2302Part13.paid2094
  · exact Aux200LightWAt1884t2302Part13.paid2096
  · exact Aux200LightWAt1884t2302Part13.paid2098
  · exact Aux200LightWAt1884t2302Part13.paid2100
  · exact Aux200LightWAt1884t2302Part13.paid2102
  · exact Aux200LightWAt1884t2302Part13.paid2104
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 630) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part13.paid2106
  · exact Aux200LightWAt1884t2302Part14.paid2108
  · exact Aux200LightWAt1884t2302Part14.paid2110
  · exact Aux200LightWAt1884t2302Part14.paid2112
  · exact Aux200LightWAt1884t2302Part14.paid2114
  · exact Aux200LightWAt1884t2302Part14.paid2116
  · exact Aux200LightWAt1884t2302Part14.paid2118
  · exact Aux200LightWAt1884t2302Part14.paid2120
  · exact Aux200LightWAt1884t2302Part14.paid2122
  · exact Aux200LightWAt1884t2302Part15.paid2124
  · exact Aux200LightWAt1884t2302Part15.paid2126
  · exact Aux200LightWAt1884t2302Part15.paid2128
  · exact Aux200LightWAt1884t2302Part15.paid2130
  · exact Aux200LightWAt1884t2302Part15.paid2132
  · exact Aux200LightWAt1884t2302Part15.paid2134
  · exact Aux200LightWAt1884t2302Part15.paid2136
  · exact Aux200LightWAt1884t2302Part15.paid2138
  · exact Aux200LightWAt1884t2302Part16.paid2140
theorem block630 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 630 ≤ i) (hi : i < 648) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part16.paid2142
  · exact Aux200LightWAt1884t2302Part16.paid2144
  · exact Aux200LightWAt1884t2302Part16.paid2146
  · exact Aux200LightWAt1884t2302Part16.paid2148
  · exact Aux200LightWAt1884t2302Part16.paid2150
  · exact Aux200LightWAt1884t2302Part16.paid2152
  · exact Aux200LightWAt1884t2302Part16.paid2154
  · exact Aux200LightWAt1884t2302Part17.paid2156
  · exact Aux200LightWAt1884t2302Part17.paid2158
  · exact Aux200LightWAt1884t2302Part17.paid2160
  · exact Aux200LightWAt1884t2302Part17.paid2162
  · exact Aux200LightWAt1884t2302Part17.paid2164
  · exact Aux200LightWAt1884t2302Part17.paid2166
  · exact Aux200LightWAt1884t2302Part17.paid2168
  · exact Aux200LightWAt1884t2302Part17.paid2170
  · exact Aux200LightWAt1884t2302Part18.paid2172
  · exact Aux200LightWAt1884t2302Part18.paid2174
  · exact Aux200LightWAt1884t2302Part18.paid2176
theorem block648 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 648 ≤ i) (hi : i < 666) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part18.paid2178
  · exact Aux200LightWAt1884t2302Part18.paid2180
  · exact Aux200LightWAt1884t2302Part18.paid2182
  · exact Aux200LightWAt1884t2302Part18.paid2184
  · exact Aux200LightWAt1884t2302Part18.paid2186
  · exact Aux200LightWAt1884t2302Part19.paid2188
  · exact Aux200LightWAt1884t2302Part19.paid2190
  · exact Aux200LightWAt1884t2302Part19.paid2192
  · exact Aux200LightWAt1884t2302Part19.paid2194
  · exact Aux200LightWAt1884t2302Part19.paid2196
  · exact Aux200LightWAt1884t2302Part19.paid2198
  · exact Aux200LightWAt1884t2302Part19.paid2200
  · exact Aux200LightWAt1884t2302Part19.paid2202
  · exact Aux200LightWAt1884t2302Part20.paid2204
  · exact Aux200LightWAt1884t2302Part20.paid2206
  · exact Aux200LightWAt1884t2302Part20.paid2208
  · exact Aux200LightWAt1884t2302Part20.paid2210
  · exact Aux200LightWAt1884t2302Part20.paid2212
theorem block666 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 666 ≤ i) (hi : i < 684) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part20.paid2214
  · exact Aux200LightWAt1884t2302Part20.paid2216
  · exact Aux200LightWAt1884t2302Part20.paid2218
  · exact Aux200LightWAt1884t2302Part21.paid2220
  · exact Aux200LightWAt1884t2302Part21.paid2222
  · exact Aux200LightWAt1884t2302Part21.paid2224
  · exact Aux200LightWAt1884t2302Part21.paid2226
  · exact Aux200LightWAt1884t2302Part21.paid2228
  · exact Aux200LightWAt1884t2302Part21.paid2230
  · exact Aux200LightWAt1884t2302Part21.paid2232
  · exact Aux200LightWAt1884t2302Part21.paid2234
  · exact Aux200LightWAt1884t2302Part22.paid2236
  · exact Aux200LightWAt1884t2302Part22.paid2238
  · exact Aux200LightWAt1884t2302Part22.paid2240
  · exact Aux200LightWAt1884t2302Part22.paid2242
  · exact Aux200LightWAt1884t2302Part22.paid2244
  · exact Aux200LightWAt1884t2302Part22.paid2246
  · exact Aux200LightWAt1884t2302Part22.paid2248
theorem block684 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 684 ≤ i) (hi : i < 702) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part22.paid2250
  · exact Aux200LightWAt1884t2302Part23.paid2252
  · exact Aux200LightWAt1884t2302Part23.paid2254
  · exact Aux200LightWAt1884t2302Part23.paid2256
  · exact Aux200LightWAt1884t2302Part23.paid2258
  · exact Aux200LightWAt1884t2302Part23.paid2260
  · exact Aux200LightWAt1884t2302Part23.paid2262
  · exact Aux200LightWAt1884t2302Part23.paid2264
  · exact Aux200LightWAt1884t2302Part23.paid2266
  · exact Aux200LightWAt1884t2302Part24.paid2268
  · exact Aux200LightWAt1884t2302Part24.paid2270
  · exact Aux200LightWAt1884t2302Part24.paid2272
  · exact Aux200LightWAt1884t2302Part24.paid2274
  · exact Aux200LightWAt1884t2302Part24.paid2276
  · exact Aux200LightWAt1884t2302Part24.paid2278
  · exact Aux200LightWAt1884t2302Part24.paid2280
  · exact Aux200LightWAt1884t2302Part24.paid2282
  · exact Aux200LightWAt1884t2302Part25.paid2284
theorem block702 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 702 ≤ i) (hi : i < 711) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200LightWAt1884t2302Part25.paid2286
  · exact Aux200LightWAt1884t2302Part25.paid2288
  · exact Aux200LightWAt1884t2302Part25.paid2290
  · exact Aux200LightWAt1884t2302Part25.paid2292
  · exact Aux200LightWAt1884t2302Part25.paid2294
  · exact Aux200LightWAt1884t2302Part25.paid2296
  · exact Aux200LightWAt1884t2302Part25.paid2298
  · exact Aux200LightWAt1884t2302Part26.paid2300
  · exact Aux200LightWAt1884t2302Part26.paid2302
#print axioms block702
end ClosedCusp.Aux200LightFunding
end
