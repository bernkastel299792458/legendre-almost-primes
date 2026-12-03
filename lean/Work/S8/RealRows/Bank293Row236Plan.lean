import S8.RealRows.Funded236
import SmoothPrices.Restore
namespace ClosedCusp.Bank293Row236
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev r := Funded236.r
abbrev context := Funded236.context
def values : Ledger.Heights := [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some [q4Scaled 1614291284457445153,q4Scaled 1612350986128310738,q4Scaled 1529887602397000000,q4Scaled 1529887602397000000,q4Scaled 1599162754120925808,q4Scaled 1596565765481578665,q4Scaled 1526859572866000000,q4Scaled 1526859572866000000,q4Scaled 1583824287477361901,q4Scaled 1581330601020344984,q4Scaled 1461306724700000000,q4Scaled 1455239814700000000,q4Scaled 1569189149041734627,q4Scaled 1566834196161218370,q4Scaled 1449182197000000000,q4Scaled 1444291872200000000,q4Scaled 1560091339107657957,q4Scaled 1559487509374298970,q4Scaled 1434908480000000000,q4Scaled 1431936872000000000,q4Scaled 1548698391235886171,q4Scaled 1541296165351229596,q4Scaled 1426072882100000000,q4Scaled 1422123695600000000,q4Scaled 1532641575360530803,q4Scaled 1532032159630866490,q4Scaled 1413338231600000000,q4Scaled 1409575445600000000,q4Scaled 1404483500000000000,q4Scaled 1402235357900000000,q4Scaled 1400367835700000000,q4Scaled 1398301333900000000,q4Scaled 1393880733000000000,q4Scaled 1392132299600000000,q4Scaled 1392108753700000000,q4Scaled 1515634916343002284],some [q4Scaled 1388229271900000000,q4Scaled 1386306761700000000,q4Scaled 1384713090300000000,q4Scaled 1384029283000000000,q4Scaled 1380725736000000000,q4Scaled 1375828172500000000,q4Scaled 1374580864800000000,q4Scaled 1372687438800000000,q4Scaled 1368602001900000000,q4Scaled 1363847139800000000,q4Scaled 1363537607500000000,q4Scaled 1363388024000000000,q4Scaled 1362063539600000000,q4Scaled 1358364646500000000,q4Scaled 1357164291300000000,q4Scaled 1357061837900000000,q4Scaled 1355441015800000000,q4Scaled 1351469836800000000,q4Scaled 1349828054800000000,q4Scaled 1348939071700000000,q4Scaled 1345295217800000000,q4Scaled 1339999794000000000,q4Scaled 1337023439700000000,q4Scaled 1337997037400000000,q4Scaled 1337027413300000000,q4Scaled 1333134173200000000,q4Scaled 1331953432400000000,q4Scaled 1332822698800000000,q4Scaled 1331769358200000000,q4Scaled 1327191854900000000,q4Scaled 1327366737200000000,q4Scaled 1329407344800000000,q4Scaled 1328823014500000000,q4Scaled 1324281983400000000,q4Scaled 1322903568300000000,q4Scaled 1321377304800000000],some [q4Scaled 1320713170800000000,q4Scaled 1320168865100000000,q4Scaled 1315697466400000000,q4Scaled 1314410643300000000,q4Scaled 1315050484600000000,q4Scaled 1312542117100000000,q4Scaled 1309892607900000000,q4Scaled 1310022427100000000,q4Scaled 1312403792800000000,q4Scaled 1311052321900000000,q4Scaled 1307129894800000000,q4Scaled 1306685099000000000,q4Scaled 1309387345400000000,q4Scaled 1307668429600000000,q4Scaled 1304099183600000000,q4Scaled 1302354602600000000,q4Scaled 1304003470700000000,q4Scaled 1299494745600000000],some [q4Scaled 1298639155800000000,q4Scaled 1297587082500000000,q4Scaled 1295773508600000000,q4Scaled 1295208430400000000,q4Scaled 1293092105300000000,q4Scaled 1288303370200000000,q4Scaled 1286736582100000000,q4Scaled 1288512471600000000,q4Scaled 1287245122700000000,q4Scaled 1282697741500000000,q4Scaled 1282721488900000000,q4Scaled 1284800133700000000,q4Scaled 1283756685300000000,q4Scaled 1282313569700000000,q4Scaled 1281820712600000000,q4Scaled 1283615234800000000,q4Scaled 1281584493300000000,q4Scaled 1277567397400000000,q4Scaled 1470172544131456138],some [q4Scaled 1276721693000000000,q4Scaled 1276958923900000000,q4Scaled 1271171530500000000,q4Scaled 1265985030100000000,q4Scaled 1263606028300000000,q4Scaled 1265563349900000000,q4Scaled 1264282419800000000,q4Scaled 1260422275700000000,q4Scaled 1260134287300000000,q4Scaled 1261304866400000000,q4Scaled 1260072398500000000,q4Scaled 1256024852400000000,q4Scaled 1255554803200000000,q4Scaled 1256630306700000000,q4Scaled 1254529556900000000,q4Scaled 1249888906100000000,q4Scaled 1246704684400000000,q4Scaled 1245149702000000000],some [q4Scaled 1239730856600000000,q4Scaled 1243732864400000000,q4Scaled 1239861906100000000,q4Scaled 1238940745800000000,q4Scaled 1241038524400000000,q4Scaled 1238812127700000000,q4Scaled 1302458075877091229,q4Scaled 1263819970017735896,q4Scaled 1264573276795310211,q4Scaled 1262020835843373495,q4Scaled 1257069553865557575,q4Scaled 1255438289276077404,q4Scaled 1254398972683371003,q4Scaled 1251679302151288560,q4Scaled 1246667872610856271,q4Scaled 1245083589203922908,q4Scaled 1246776231099236068,q4Scaled 1243880304687500002],none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some [q4Scaled 587720000000000000,q4Scaled 593190000000000000,q4Scaled 573190000000000000,q4Scaled 574350000000000000,q4Scaled 552320000000000000],some [q4Scaled 563770000000000000,q4Scaled 574080000000000000,q4Scaled 549330000000000000,q4Scaled 554550000000000000,q4Scaled 549140000000000000],some [q4Scaled 530880000000000000,q4Scaled 554150000000000000,q4Scaled 545270000000000000,q4Scaled 519000000000000000,q4Scaled 513510000000000000],some [q4Scaled 976453534102122630,q4Scaled 511060000000000000,q4Scaled 509700000000000000,q4Scaled 505050000000000000,q4Scaled 490030000000000000,q4Scaled 480820000000000000],some [q4Scaled 497270000000000000,q4Scaled 497900000000000000,q4Scaled 493050000000000000,q4Scaled 473410000000000000,q4Scaled 469530000000000000],some [q4Scaled 471790000000000000,q4Scaled 464140000000000000,q4Scaled 433790000000000000,q4Scaled 430170000000000000,q4Scaled 399430000000000000],some [q4Scaled 393310000000000000,q4Scaled 399630000000000000,q4Scaled 400750000000000000,q4Scaled 393800000000000000,q4Scaled 366710000000000000,q4Scaled 1059236108383998777],some [q4Scaled 360200000000000000,q4Scaled 361750000000000000,q4Scaled 372240000000000000,q4Scaled 377358251214878891,q4Scaled 365269104275800427],some [q4Scaled 387241185717979305,q4Scaled 392930139506979558,q4Scaled 321060000000000000,q4Scaled 320050000000000000,q4Scaled 379557819631463463,q4Scaled 362545747057430932],some [q4Scaled 368965825264126205,q4Scaled 306630000000000000,q4Scaled 258880000000000000,q4Scaled 247790000000000000,q4Scaled 365695870367207102],some [q4Scaled 360224373224965103,q4Scaled 248330000000000000,q4Scaled 243022674801522388,q4Scaled 227112182233261656,q4Scaled 226523757464800721,q4Scaled 212525451032867436]]
abbrev plan := Ledger.plan Funded236.plan values
def debit : ℚ := (29028485913/10000000000)
theorem affordable : debit<r.grant ∧ plan.check (GrantRows.recost r debit)=true := by decide +kernel
theorem exactBill : plan.receipt.amount=(2902848591175920288534396070863342121/1000000000000000000000000000000000000) := by decide +kernel
abbrev job0 := Funded236.job0
abbrev job1 := Funded236.job1
abbrev job2 := Funded236.job2
abbrev job3 := Funded236.job3
abbrev job4 := Funded236.job4
abbrev job5 := Funded236.job5
abbrev job6 := Funded236.job6
abbrev job7 := Funded236.job7
abbrev job8 := Funded236.job8
abbrev job9 := Funded236.job9
abbrev job10 := Funded236.job10
abbrev job11 := Funded236.job11
abbrev job12 := Funded236.job12
abbrev job13 := Funded236.job13
abbrev job14 := Funded236.job14
abbrev job15 := Funded236.job15
abbrev job16 := Funded236.job16
abbrev job17 := Funded236.job17
abbrev job18 := Funded236.job18
abbrev job19 := Funded236.job19
abbrev job20 := Funded236.job20
abbrev job21 := Funded236.job21
abbrev job22 := Funded236.job22
abbrev job23 := Funded236.job23
abbrev job24 := Funded236.job24
abbrev job25 := Funded236.job25
abbrev job26 := Funded236.job26
abbrev job27 := Funded236.job27
abbrev job28 := Funded236.job28
abbrev job29 := Funded236.job29
abbrev job30 := Funded236.job30
abbrev job31 := Funded236.job31
abbrev job32 := Funded236.job32
abbrev job33 := Funded236.job33
abbrev job34 := Funded236.job34
abbrev job35 := Funded236.job35
abbrev job36 := Funded236.job36
abbrev job37 := Funded236.job37
abbrev job38 := Funded236.job38
abbrev job39 := Funded236.job39
abbrev job40 := Funded236.job40
abbrev job41 := Funded236.job41
abbrev job42 := Funded236.job42
abbrev job43 := Funded236.job43
abbrev job44 := Funded236.job44
abbrev job45 := Funded236.job45
abbrev job46 := Funded236.job46
abbrev job47 := Funded236.job47
abbrev job48 := Funded236.job48
abbrev job49 := Funded236.job49
abbrev job50 := Funded236.job50
abbrev job51 := Funded236.job51
abbrev job52 := Funded236.job52
abbrev job53 := Funded236.job53
abbrev job54 := Funded236.job54
abbrev job55 := Funded236.job55
abbrev job56 := Funded236.job56
abbrev job57 := Funded236.job57
abbrev job58 := Funded236.job58
abbrev job59 := Funded236.job59
abbrev job60 := Funded236.job60
abbrev job61 := Funded236.job61
abbrev job62 := Funded236.job62
abbrev job63 := Funded236.job63
abbrev job64 := Funded236.job64
abbrev job65 := Funded236.job65
abbrev job66 := Funded236.job66
abbrev job67 := Funded236.job67
abbrev job68 := Funded236.job68
abbrev job69 := Funded236.job69
abbrev job70 := Funded236.job70
abbrev job71 := Funded236.job71
abbrev job72 := Ledger.editJob values 72 Funded236.job72
abbrev job73 := Ledger.editJob values 73 Funded236.job73
abbrev job74 := Ledger.editJob values 74 Funded236.job74
abbrev job75 := Ledger.editJob values 75 Funded236.job75
abbrev job76 := Ledger.editJob values 76 Funded236.job76
abbrev job77 := Ledger.editJob values 77 Funded236.job77
abbrev job78 := Funded236.job78
abbrev job79 := Funded236.job79
abbrev job80 := Funded236.job80
abbrev job81 := Funded236.job81
abbrev job82 := Funded236.job82
abbrev job83 := Funded236.job83
abbrev job84 := Funded236.job84
abbrev job85 := Funded236.job85
abbrev job86 := Funded236.job86
abbrev job87 := Funded236.job87
abbrev job88 := Funded236.job88
abbrev job89 := Funded236.job89
abbrev job90 := Funded236.job90
abbrev job91 := Funded236.job91
abbrev job92 := Funded236.job92
abbrev job93 := Funded236.job93
abbrev job94 := Funded236.job94
abbrev job95 := Funded236.job95
abbrev job96 := Funded236.job96
abbrev job97 := Funded236.job97
abbrev job98 := Funded236.job98
abbrev job99 := Funded236.job99
abbrev job100 := Funded236.job100
abbrev job101 := Funded236.job101
abbrev job102 := Funded236.job102
abbrev job103 := Funded236.job103
abbrev job104 := Funded236.job104
abbrev job105 := Funded236.job105
abbrev job106 := Funded236.job106
abbrev job107 := Funded236.job107
abbrev job108 := Funded236.job108
abbrev job109 := Funded236.job109
abbrev job110 := Ledger.editJob values 110 Funded236.job110
abbrev job111 := Ledger.editJob values 111 Funded236.job111
abbrev job112 := Ledger.editJob values 112 Funded236.job112
abbrev job113 := Ledger.editJob values 113 Funded236.job113
abbrev job114 := Ledger.editJob values 114 Funded236.job114
abbrev job115 := Ledger.editJob values 115 Funded236.job115
abbrev job116 := Ledger.editJob values 116 Funded236.job116
abbrev job117 := Ledger.editJob values 117 Funded236.job117
abbrev job118 := Ledger.editJob values 118 Funded236.job118
abbrev job119 := Ledger.editJob values 119 Funded236.job119
abbrev job120 := Ledger.editJob values 120 Funded236.job120
abbrev job121 := Funded236.job121
abbrev job122 := Funded236.job122
abbrev job123 := Funded236.job123
abbrev job124 := Funded236.job124
#print axioms affordable
#print axioms exactBill
end
end ClosedCusp.Bank293Row236
