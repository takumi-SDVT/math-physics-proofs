import Kourovka.LowLadderOffers
import PrimeCert
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
namespace Kourovka1599.R4TrimLadder
open LowLadderOffers LowSeedPairs
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem pilot_prime_150001 : Nat.Prime 150001 := prime_cert%
  [small {2; 3; 5},
   pock (150001, 7, 2 ^ 4 * 3 * 5 ^ 5)]

theorem pilot_prime_172561 : Nat.Prime 172561 := prime_cert%
  [small {2; 3; 5; 719},
   pock (172561, 23, 2 ^ 4 * 3 * 5 * 719)]

theorem pilot_prime_195121 : Nat.Prime 195121 := prime_cert%
  [small {2; 3; 5; 271},
   pock (195121, 17, 2 ^ 4 * 3 ^ 2 * 5 * 271)]

theorem pilot_prime_217681 : Nat.Prime 217681 := prime_cert%
  [small {2; 3; 5; 907},
   pock (217681, 22, 2 ^ 4 * 3 * 5 * 907)]

theorem pilot_prime_240049 : Nat.Prime 240049 := prime_cert%
  [small {2; 3; 1667},
   pock (240049, 7, 2 ^ 4 * 3 ^ 2 * 1667)]

theorem pilot_prime_262513 : Nat.Prime 262513 := prime_cert%
  [small {2; 3; 1823},
   pock (262513, 5, 2 ^ 4 * 3 ^ 2 * 1823)]

theorem pilot_prime_284881 : Nat.Prime 284881 := prime_cert%
  [small {2; 3; 5; 1187},
   pock (284881, 34, 2 ^ 4 * 3 * 5 * 1187)]

theorem pilot_prime_307201 : Nat.Prime 307201 := prime_cert%
  [small {2; 3; 5},
   pock (307201, 14, 2 ^ 12 * 3 * 5 ^ 2)]

theorem pilot_prime_329761 : Nat.Prime 329761 := prime_cert%
  [small {2; 3; 5; 229},
   pock (329761, 7, 2 ^ 5 * 3 ^ 2 * 5 * 229)]

theorem pilot_prime_352273 : Nat.Prime 352273 := prime_cert%
  [small {2; 3; 41; 179},
   pock (352273, 10, 2 ^ 4 * 3 * 41 * 179)]

theorem pilot_prime_374641 : Nat.Prime 374641 := prime_cert%
  [small {2; 3; 5; 7; 223},
   pock (374641, 19, 2 ^ 4 * 3 * 5 * 7 * 223)]

theorem pilot_prime_397153 : Nat.Prime 397153 := prime_cert%
  [small {2; 3; 7; 197},
   pock (397153, 5, 2 ^ 5 * 3 ^ 2 * 7 * 197)]

theorem pilot_prime_419473 : Nat.Prime 419473 := prime_cert%
  [small {2; 3; 971},
   pock (419473, 5, 2 ^ 4 * 3 ^ 3 * 971)]

theorem pilot_prime_442033 : Nat.Prime 442033 := prime_cert%
  [small {2; 3; 1151},
   pock (9209, 3, 2 ^ 3 * 1151),
   pock (442033, 5, 2 ^ 4 * 3 * 9209)]

theorem pilot_prime_464257 : Nat.Prime 464257 := prime_cert%
  [small {2; 3; 13; 31},
   pock (464257, 7, 2 ^ 7 * 3 ^ 2 * 13 * 31)]

theorem pilot_prime_486817 : Nat.Prime 486817 := prime_cert%
  [small {2; 3; 11; 461},
   pock (486817, 10, 2 ^ 5 * 3 * 11 * 461)]

theorem pilot_prime_509329 : Nat.Prime 509329 := prime_cert%
  [small {2; 3; 131},
   pock (509329, 13, 2 ^ 4 * 3 ^ 5 * 131)]

theorem pilot_prime_531841 : Nat.Prime 531841 := prime_cert%
  [small {2; 3; 5; 277},
   pock (531841, 13, 2 ^ 7 * 3 * 5 * 277)]

theorem pilot_prime_554209 : Nat.Prime 554209 := prime_cert%
  [small {2; 3; 23; 251},
   pock (554209, 7, 2 ^ 5 * 3 * 23 * 251)]

theorem pilot_prime_576769 : Nat.Prime 576769 := prime_cert%
  [small {2; 3; 751},
   pock (576769, 13, 2 ^ 8 * 3 * 751)]

theorem pilot_prime_599281 : Nat.Prime 599281 := prime_cert%
  [small {2; 3; 5; 11; 227},
   pock (599281, 17, 2 ^ 4 * 3 * 5 * 11 * 227)]

theorem pilot_prime_621697 : Nat.Prime 621697 := prime_cert%
  [small {2; 3; 1619},
   pock (621697, 7, 2 ^ 7 * 3 * 1619)]

theorem pilot_prime_644257 : Nat.Prime 644257 := prime_cert%
  [small {2; 3; 2237},
   pock (644257, 5, 2 ^ 5 * 3 ^ 2 * 2237)]

theorem pilot_prime_666769 : Nat.Prime 666769 := prime_cert%
  [small {2; 3; 29; 479},
   pock (666769, 7, 2 ^ 4 * 3 * 29 * 479)]

theorem pilot_prime_689233 : Nat.Prime 689233 := prime_cert%
  [small {2; 3; 83; 173},
   pock (689233, 7, 2 ^ 4 * 3 * 83 * 173)]

theorem pilot_prime_711793 : Nat.Prime 711793 := prime_cert%
  [small {2; 3; 7; 353},
   pock (4943, 7, 2 * 7 * 353),
   pock (711793, 5, 2 ^ 4 * 3 ^ 2 * 4943)]

theorem pilot_prime_734113 : Nat.Prime 734113 := prime_cert%
  [small {2; 3; 2549},
   pock (734113, 5, 2 ^ 5 * 3 ^ 2 * 2549)]

theorem pilot_prime_756673 : Nat.Prime 756673 := prime_cert%
  [small {2; 3; 7; 563},
   pock (756673, 17, 2 ^ 6 * 3 * 7 * 563)]

theorem pilot_prime_779137 : Nat.Prime 779137 := prime_cert%
  [small {2; 3; 2029},
   pock (779137, 10, 2 ^ 7 * 3 * 2029)]

theorem pilot_prime_801217 : Nat.Prime 801217 := prime_cert%
  [small {2; 3; 13; 107},
   pock (801217, 5, 2 ^ 6 * 3 ^ 2 * 13 * 107)]

theorem pilot_prime_823777 : Nat.Prime 823777 := prime_cert%
  [small {2; 3; 5; 11; 13},
   pock (8581, 6, 2 ^ 2 * 3 * 5 * 11 * 13),
   pock (823777, 7, 2 ^ 5 * 3 * 8581)]

theorem pilot_prime_845809 : Nat.Prime 845809 := prime_cert%
  [small {2; 3; 67; 263},
   pock (845809, 7, 2 ^ 4 * 3 * 67 * 263)]

theorem pilot_prime_868369 : Nat.Prime 868369 := prime_cert%
  [small {2; 3; 79; 229},
   pock (868369, 7, 2 ^ 4 * 3 * 79 * 229)]

theorem pilot_prime_890881 : Nat.Prime 890881 := prime_cert%
  [small {2; 3; 5; 29},
   pock (890881, 7, 2 ^ 11 * 3 * 5 * 29)]

theorem pilot_prime_913441 : Nat.Prime 913441 := prime_cert%
  [small {2; 3; 5; 11; 173},
   pock (913441, 34, 2 ^ 5 * 3 * 5 * 11 * 173)]

theorem pilot_prime_935761 : Nat.Prime 935761 := prime_cert%
  [small {2; 3; 5; 7; 557},
   pock (935761, 11, 2 ^ 4 * 3 * 5 * 7 * 557)]

theorem pilot_prime_957937 : Nat.Prime 957937 := prime_cert%
  [small {2; 3; 7; 2851},
   pock (957937, 10, 2 ^ 4 * 3 * 7 * 2851)]

theorem pilot_prime_980449 : Nat.Prime 980449 := prime_cert%
  [small {2; 3; 7; 1459},
   pock (980449, 11, 2 ^ 5 * 3 * 7 * 1459)]

theorem pilot_prime_1002913 : Nat.Prime 1002913 := prime_cert%
  [small {2; 3; 31; 337},
   pock (1002913, 11, 2 ^ 5 * 3 * 31 * 337)]

theorem pilot_prime_1025281 : Nat.Prime 1025281 := prime_cert%
  [small {2; 3; 5; 89},
   pock (1025281, 7, 2 ^ 8 * 3 ^ 2 * 5 * 89)]

theorem pilot_prime_1047841 : Nat.Prime 1047841 := prime_cert%
  [small {2; 3; 5; 37; 59},
   pock (1047841, 17, 2 ^ 5 * 3 * 5 * 37 * 59)]

theorem pilot_prime_1070257 : Nat.Prime 1070257 := prime_cert%
  [small {2; 3; 11; 2027},
   pock (1070257, 7, 2 ^ 4 * 3 * 11 * 2027)]

theorem pilot_prime_1092433 : Nat.Prime 1092433 := prime_cert%
  [small {2; 3; 11; 2069},
   pock (1092433, 41, 2 ^ 4 * 3 * 11 * 2069)]

theorem pilot_prime_1114849 : Nat.Prime 1114849 := prime_cert%
  [small {2; 3; 7; 79},
   pock (1114849, 11, 2 ^ 5 * 3 ^ 2 * 7 ^ 2 * 79)]

theorem pilot_prime_1137313 : Nat.Prime 1137313 := prime_cert%
  [small {2; 3; 11; 359},
   pock (1137313, 5, 2 ^ 5 * 3 ^ 2 * 11 * 359)]

theorem pilot_prime_1159777 : Nat.Prime 1159777 := prime_cert%
  [small {2; 3; 11; 61},
   pock (4027, 3, 2 * 3 * 11 * 61),
   pock (1159777, 5, 2 ^ 5 * 3 ^ 2 * 4027)]

theorem pilot_prime_1182289 : Nat.Prime 1182289 := prime_cert%
  [small {2; 3; 5; 821},
   pock (24631, 3, 2 * 3 * 5 * 821),
   pock (1182289, 19, 2 ^ 4 * 3 * 24631)]

theorem pilot_prime_1204561 : Nat.Prime 1204561 := prime_cert%
  [small {2; 3; 5; 7; 239},
   pock (1204561, 29, 2 ^ 4 * 3 ^ 2 * 5 * 7 * 239)]

theorem pilot_prime_1226977 : Nat.Prime 1226977 := prime_cert%
  [small {2; 3; 5; 71},
   pock (12781, 2, 2 ^ 2 * 3 ^ 2 * 5 * 71),
   pock (1226977, 7, 2 ^ 5 * 3 * 12781)]

theorem pilot_prime_1249489 : Nat.Prime 1249489 := prime_cert%
  [small {2; 3; 241},
   pock (8677, 2, 2 ^ 2 * 3 ^ 2 * 241),
   pock (1249489, 11, 2 ^ 4 * 3 ^ 2 * 8677)]

theorem pilot_prime_1272049 : Nat.Prime 1272049 := prime_cert%
  [small {2; 3; 5; 53},
   pock (26501, 2, 2 ^ 2 * 5 ^ 3 * 53),
   pock (1272049, 17, 2 ^ 4 * 3 * 26501)]

theorem pilot_prime_1294609 : Nat.Prime 1294609 := prime_cert%
  [small {2; 3; 7; 107},
   pock (3853, 2, 2 ^ 2 * 3 ^ 2 * 107),
   pock (1294609, 22, 2 ^ 4 * 3 * 7 * 3853)]

theorem pilot_prime_1316881 : Nat.Prime 1316881 := prime_cert%
  [small {2; 3; 5; 31; 59},
   pock (1316881, 13, 2 ^ 4 * 3 ^ 2 * 5 * 31 * 59)]

theorem pilot_prime_1339297 : Nat.Prime 1339297 := prime_cert%
  [small {2; 3; 7; 1993},
   pock (1339297, 5, 2 ^ 5 * 3 * 7 * 1993)]

theorem pilot_prime_1361809 : Nat.Prime 1361809 := prime_cert%
  [small {2; 3; 7; 193},
   pock (1361809, 17, 2 ^ 4 * 3 ^ 2 * 7 ^ 2 * 193)]

theorem pilot_prime_1383937 : Nat.Prime 1383937 := prime_cert%
  [small {2; 3; 17; 53},
   pock (1383937, 5, 2 ^ 9 * 3 * 17 * 53)]

theorem pilot_prime_1406497 : Nat.Prime 1406497 := prime_cert%
  [small {2; 3; 7; 13; 23},
   pock (1406497, 10, 2 ^ 5 * 3 * 7 ^ 2 * 13 * 23)]

theorem pilot_prime_1428769 : Nat.Prime 1428769 := prime_cert%
  [small {2; 3; 11; 41},
   pock (1428769, 35, 2 ^ 5 * 3 ^ 2 * 11 ^ 2 * 41)]

theorem pilot_prime_1451041 : Nat.Prime 1451041 := prime_cert%
  [small {2; 3; 5; 1511},
   pock (3023, 5, 2 * 1511),
   pock (1451041, 13, 2 ^ 5 * 3 * 5 * 3023)]

theorem pilot_prime_1473601 : Nat.Prime 1473601 := prime_cert%
  [small {2; 3; 5; 307},
   pock (1473601, 7, 2 ^ 6 * 3 * 5 ^ 2 * 307)]

theorem pilot_prime_1495777 : Nat.Prime 1495777 := prime_cert%
  [small {2; 3; 5; 19; 41},
   pock (15581, 2, 2 ^ 2 * 5 * 19 * 41),
   pock (1495777, 5, 2 ^ 5 * 3 * 15581)]

theorem pilot_prime_1518337 : Nat.Prime 1518337 := prime_cert%
  [small {2; 3; 659},
   pock (1518337, 5, 2 ^ 8 * 3 ^ 2 * 659)]

theorem pilot_prime_1540849 : Nat.Prime 1540849 := prime_cert%
  [small {2; 3; 47; 683},
   pock (1540849, 11, 2 ^ 4 * 3 * 47 * 683)]

theorem pilot_prime_1563409 : Nat.Prime 1563409 := prime_cert%
  [small {2; 3; 7; 11; 47},
   pock (1563409, 19, 2 ^ 4 * 3 ^ 3 * 7 * 11 * 47)]

theorem pilot_prime_1585537 : Nat.Prime 1585537 := prime_cert%
  [small {2; 3; 43},
   pock (4129, 13, 2 ^ 5 * 3 * 43),
   pock (1585537, 5, 2 ^ 7 * 3 * 4129)]

theorem pilot_prime_1607857 : Nat.Prime 1607857 := prime_cert%
  [small {2; 3; 19; 41; 43},
   pock (1607857, 5, 2 ^ 4 * 3 * 19 * 41 * 43)]

theorem pilot_prime_1630273 : Nat.Prime 1630273 := prime_cert%
  [small {2; 3; 7; 1213},
   pock (1630273, 10, 2 ^ 6 * 3 * 7 * 1213)]

theorem pilot_prime_1652737 : Nat.Prime 1652737 := prime_cert%
  [small {2; 3; 269},
   pock (1652737, 5, 2 ^ 11 * 3 * 269)]

theorem pilot_prime_1675057 : Nat.Prime 1675057 := prime_cert%
  [small {2; 3; 727},
   pock (34897, 5, 2 ^ 4 * 3 * 727),
   pock (1675057, 5, 2 ^ 4 * 3 * 34897)]

theorem pilot_prime_1697041 : Nat.Prime 1697041 := prime_cert%
  [small {2; 3; 5; 2357},
   pock (1697041, 21, 2 ^ 4 * 3 ^ 2 * 5 * 2357)]

theorem pilot_prime_1719409 : Nat.Prime 1719409 := prime_cert%
  [small {2; 3; 113; 317},
   pock (1719409, 7, 2 ^ 4 * 3 * 113 * 317)]

theorem pilot_prime_1741969 : Nat.Prime 1741969 := prime_cert%
  [small {2; 3; 7},
   pock (12097, 5, 2 ^ 6 * 3 ^ 3 * 7),
   pock (1741969, 14, 2 ^ 4 * 3 ^ 2 * 12097)]

theorem pilot_prime_1764289 : Nat.Prime 1764289 := prime_cert%
  [small {2; 3; 1021},
   pock (1764289, 11, 2 ^ 6 * 3 ^ 3 * 1021)]

theorem pilot_prime_1786753 : Nat.Prime 1786753 := prime_cert%
  [small {2; 3; 11; 47},
   pock (1786753, 7, 2 ^ 7 * 3 ^ 3 * 11 * 47)]

theorem pilot_prime_1809217 : Nat.Prime 1809217 := prime_cert%
  [small {2; 3; 349},
   pock (1809217, 5, 2 ^ 6 * 3 ^ 4 * 349)]

theorem pilot_prime_1831681 : Nat.Prime 1831681 := prime_cert%
  [small {2; 3; 5; 53},
   pock (1831681, 7, 2 ^ 8 * 3 ^ 3 * 5 * 53)]

theorem pilot_prime_1853857 : Nat.Prime 1853857 := prime_cert%
  [small {2; 3; 41; 157},
   pock (1853857, 5, 2 ^ 5 * 3 ^ 2 * 41 * 157)]

theorem pilot_prime_1876417 : Nat.Prime 1876417 := prime_cert%
  [small {2; 3; 29; 337},
   pock (1876417, 10, 2 ^ 6 * 3 * 29 * 337)]

theorem pilot_prime_1898977 : Nat.Prime 1898977 := prime_cert%
  [small {2; 3; 131; 151},
   pock (1898977, 5, 2 ^ 5 * 3 * 131 * 151)]

theorem pilot_prime_1921537 : Nat.Prime 1921537 := prime_cert%
  [small {2; 3; 139},
   pock (1921537, 5, 2 ^ 9 * 3 ^ 3 * 139)]

theorem pilot_prime_1944049 : Nat.Prime 1944049 := prime_cert%
  [small {2; 3; 101; 401},
   pock (1944049, 11, 2 ^ 4 * 3 * 101 * 401)]

theorem pilot_prime_1966561 : Nat.Prime 1966561 := prime_cert%
  [small {2; 3; 5; 17; 241},
   pock (1966561, 46, 2 ^ 5 * 3 * 5 * 17 * 241)]

theorem pilot_prime_1989073 : Nat.Prime 1989073 := prime_cert%
  [small {2; 3; 19; 727},
   pock (1989073, 10, 2 ^ 4 * 3 ^ 2 * 19 * 727)]

theorem pilot_prime_2011441 : Nat.Prime 2011441 := prime_cert%
  [small {2; 3; 5; 17; 29},
   pock (2011441, 14, 2 ^ 4 * 3 * 5 * 17 ^ 2 * 29)]

theorem pilot_prime_2033953 : Nat.Prime 2033953 := prime_cert%
  [small {2; 3; 11; 107},
   pock (21187, 2, 2 * 3 ^ 2 * 11 * 107),
   pock (2033953, 5, 2 ^ 5 * 3 * 21187)]

theorem pilot_prime_2056081 : Nat.Prime 2056081 := prime_cert%
  [small {2; 3; 5; 13; 659},
   pock (2056081, 7, 2 ^ 4 * 3 * 5 * 13 * 659)]

theorem pilot_prime_2078497 : Nat.Prime 2078497 := prime_cert%
  [small {2; 3; 7; 1031},
   pock (2078497, 10, 2 ^ 5 * 3 ^ 2 * 7 * 1031)]

theorem pilot_prime_2100913 : Nat.Prime 2100913 := prime_cert%
  [small {2; 3; 11; 23; 173},
   pock (2100913, 5, 2 ^ 4 * 3 * 11 * 23 * 173)]

theorem pilot_prime_2123377 : Nat.Prime 2123377 := prime_cert%
  [small {2; 3; 31; 1427},
   pock (2123377, 10, 2 ^ 4 * 3 * 31 * 1427)]

theorem pilot_prime_2145937 : Nat.Prime 2145937 := prime_cert%
  [small {2; 3; 13; 19; 181},
   pock (2145937, 10, 2 ^ 4 * 3 * 13 * 19 * 181)]

theorem pilot_prime_2168497 : Nat.Prime 2168497 := prime_cert%
  [small {2; 3; 11; 37},
   pock (2168497, 5, 2 ^ 4 * 3 ^ 2 * 11 * 37 ^ 2)]

theorem pilot_prime_2190817 : Nat.Prime 2190817 := prime_cert%
  [small {2; 3; 1901},
   pock (3803, 2, 2 * 1901),
   pock (7607, 5, 2 * 3803),
   pock (2190817, 5, 2 ^ 5 * 3 ^ 2 * 7607)]

theorem pilot_prime_2213137 : Nat.Prime 2213137 := prime_cert%
  [small {2; 3; 47; 109},
   pock (2213137, 5, 2 ^ 4 * 3 ^ 3 * 47 * 109)]

theorem pilot_prime_2235553 : Nat.Prime 2235553 := prime_cert%
  [small {2; 3; 11; 29; 73},
   pock (2235553, 5, 2 ^ 5 * 3 * 11 * 29 * 73)]

theorem pilot_prime_2257873 : Nat.Prime 2257873 := prime_cert%
  [small {2; 3; 17; 2767},
   pock (2257873, 5, 2 ^ 4 * 3 * 17 * 2767)]

theorem pilot_prime_2280433 : Nat.Prime 2280433 := prime_cert%
  [small {2; 3; 7; 11; 617},
   pock (2280433, 20, 2 ^ 4 * 3 * 7 * 11 * 617)]

theorem pilot_prime_2302753 : Nat.Prime 2302753 := prime_cert%
  [small {2; 3; 17; 83},
   pock (2302753, 7, 2 ^ 5 * 3 * 17 ^ 2 * 83)]

theorem pilot_prime_2324929 : Nat.Prime 2324929 := prime_cert%
  [small {2; 3; 1009},
   pock (12109, 6, 2 ^ 2 * 3 * 1009),
   pock (2324929, 7, 2 ^ 6 * 3 * 12109)]

theorem pilot_prime_2347441 : Nat.Prime 2347441 := prime_cert%
  [small {2; 3; 5; 163},
   pock (9781, 6, 2 ^ 2 * 3 * 5 * 163),
   pock (2347441, 13, 2 ^ 4 * 3 * 5 * 9781)]

theorem pilot_prime_2369761 : Nat.Prime 2369761 := prime_cert%
  [small {2; 3; 5; 617},
   pock (4937, 3, 2 ^ 3 * 617),
   pock (2369761, 17, 2 ^ 5 * 3 * 5 * 4937)]

theorem pilot_prime_2391937 : Nat.Prime 2391937 := prime_cert%
  [small {2; 3; 173},
   pock (6229, 2, 2 ^ 2 * 3 ^ 2 * 173),
   pock (2391937, 5, 2 ^ 7 * 3 * 6229)]

theorem pilot_prime_2414353 : Nat.Prime 2414353 := prime_cert%
  [small {2; 3; 179; 281},
   pock (2414353, 11, 2 ^ 4 * 3 * 179 * 281)]

theorem pilot_prime_2436529 : Nat.Prime 2436529 := prime_cert%
  [small {2; 3; 23; 2207},
   pock (2436529, 11, 2 ^ 4 * 3 * 23 * 2207)]

theorem pilot_prime_2458609 : Nat.Prime 2458609 := prime_cert%
  [small {2; 3; 17; 23; 131},
   pock (2458609, 21, 2 ^ 4 * 3 * 17 * 23 * 131)]

theorem pilot_prime_2481169 : Nat.Prime 2481169 := prime_cert%
  [small {2; 3; 5; 1723},
   pock (51691, 10, 2 * 3 * 5 * 1723),
   pock (2481169, 7, 2 ^ 4 * 3 * 51691)]

theorem pilot_prime_2503729 : Nat.Prime 2503729 := prime_cert%
  [small {2; 3; 41; 53},
   pock (8693, 2, 2 ^ 2 * 41 * 53),
   pock (17387, 2, 2 * 8693),
   pock (2503729, 29, 2 ^ 4 * 3 ^ 2 * 17387)]

theorem pilot_prime_2526289 : Nat.Prime 2526289 := prime_cert%
  [small {2; 3; 5; 19; 277},
   pock (52631, 13, 2 * 5 * 19 * 277),
   pock (2526289, 7, 2 ^ 4 * 3 * 52631)]

theorem pilot_prime_2548849 : Nat.Prime 2548849 := prime_cert%
  [small {2; 3; 5; 59},
   pock (53101, 2, 2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 59),
   pock (2548849, 17, 2 ^ 4 * 3 * 53101)]

theorem pilot_prime_2571409 : Nat.Prime 2571409 := prime_cert%
  [small {2; 3; 7; 2551},
   pock (2571409, 29, 2 ^ 4 * 3 ^ 2 * 7 * 2551)]

theorem pilot_prime_2593777 : Nat.Prime 2593777 := prime_cert%
  [small {2; 3; 19; 79},
   pock (54037, 2, 2 ^ 2 * 3 ^ 2 * 19 * 79),
   pock (2593777, 10, 2 ^ 4 * 3 * 54037)]

theorem pilot_prime_2616241 : Nat.Prime 2616241 := prime_cert%
  [small {2; 3; 5; 11; 991},
   pock (2616241, 7, 2 ^ 4 * 3 * 5 * 11 * 991)]

theorem pilot_prime_2638561 : Nat.Prime 2638561 := prime_cert%
  [small {2; 3; 5; 23; 239},
   pock (2638561, 19, 2 ^ 5 * 3 * 5 * 23 * 239)]

theorem pilot_prime_2660737 : Nat.Prime 2660737 := prime_cert%
  [small {2; 3; 13; 41},
   pock (2660737, 11, 2 ^ 7 * 3 * 13 ^ 2 * 41)]

theorem pilot_prime_2683201 : Nat.Prime 2683201 := prime_cert%
  [small {2; 3; 5; 13; 43},
   pock (2683201, 7, 2 ^ 6 * 3 * 5 ^ 2 * 13 * 43)]

theorem pilot_prime_2705761 : Nat.Prime 2705761 := prime_cert%
  [small {2; 3; 5; 1879},
   pock (2705761, 13, 2 ^ 5 * 3 ^ 2 * 5 * 1879)]

theorem c0_0_0 : Offers 100000 48000 56000 (0:Fin 8) 1619039 1747039 := single 100000 48000 56000 150001 (0:Fin 8) pilot_prime_150001 (by decide) (by decide) (by decide)
theorem c0_1_1 : Offers 100000 48000 56000 (0:Fin 8) 1746879 1874879 := single 100000 48000 56000 172561 (0:Fin 8) pilot_prime_172561 (by decide) (by decide) (by decide)
theorem c0_0_1 : Offers 100000 48000 56000 (0:Fin 8) 1619039 1874879 := join c0_0_0 c0_1_1 (by decide) (by decide) (by decide)
theorem c0_2_2 : Offers 100000 48000 56000 (0:Fin 8) 1874719 2002719 := single 100000 48000 56000 195121 (0:Fin 8) pilot_prime_195121 (by decide) (by decide) (by decide)
theorem c0_3_3 : Offers 100000 48000 56000 (0:Fin 8) 2002559 2130559 := single 100000 48000 56000 217681 (0:Fin 8) pilot_prime_217681 (by decide) (by decide) (by decide)
theorem c0_2_3 : Offers 100000 48000 56000 (0:Fin 8) 1874719 2130559 := join c0_2_2 c0_3_3 (by decide) (by decide) (by decide)
theorem c0_0_3 : Offers 100000 48000 56000 (0:Fin 8) 1619039 2130559 := join c0_0_1 c0_2_3 (by decide) (by decide) (by decide)
theorem c0_4_4 : Offers 100000 48000 56000 (0:Fin 8) 2129311 2257311 := single 100000 48000 56000 240049 (0:Fin 8) pilot_prime_240049 (by decide) (by decide) (by decide)
theorem c0_5_5 : Offers 100000 48000 56000 (0:Fin 8) 2256607 2384607 := single 100000 48000 56000 262513 (0:Fin 8) pilot_prime_262513 (by decide) (by decide) (by decide)
theorem c0_4_5 : Offers 100000 48000 56000 (0:Fin 8) 2129311 2384607 := join c0_4_4 c0_5_5 (by decide) (by decide) (by decide)
theorem c0_6_6 : Offers 100000 48000 56000 (0:Fin 8) 2383359 2511359 := single 100000 48000 56000 284881 (0:Fin 8) pilot_prime_284881 (by decide) (by decide) (by decide)
theorem c0_7_7 : Offers 100000 48000 56000 (0:Fin 8) 2509839 2637839 := single 100000 48000 56000 307201 (0:Fin 8) pilot_prime_307201 (by decide) (by decide) (by decide)
theorem c0_6_7 : Offers 100000 48000 56000 (0:Fin 8) 2383359 2637839 := join c0_6_6 c0_7_7 (by decide) (by decide) (by decide)
theorem c0_4_7 : Offers 100000 48000 56000 (0:Fin 8) 2129311 2637839 := join c0_4_5 c0_6_7 (by decide) (by decide) (by decide)
theorem c0_0_7 : Offers 100000 48000 56000 (0:Fin 8) 1619039 2637839 := join c0_0_3 c0_4_7 (by decide) (by decide) (by decide)
theorem c0_8_8 : Offers 100000 48000 56000 (0:Fin 8) 2637679 2765679 := single 100000 48000 56000 329761 (0:Fin 8) pilot_prime_329761 (by decide) (by decide) (by decide)
theorem c0_9_9 : Offers 100000 48000 56000 (0:Fin 8) 2765247 2893247 := single 100000 48000 56000 352273 (0:Fin 8) pilot_prime_352273 (by decide) (by decide) (by decide)
theorem c0_8_9 : Offers 100000 48000 56000 (0:Fin 8) 2637679 2893247 := join c0_8_8 c0_9_9 (by decide) (by decide) (by decide)
theorem c0_10_10 : Offers 100000 48000 56000 (0:Fin 8) 2891999 3019999 := single 100000 48000 56000 374641 (0:Fin 8) pilot_prime_374641 (by decide) (by decide) (by decide)
theorem c0_11_11 : Offers 100000 48000 56000 (0:Fin 8) 3019567 3147567 := single 100000 48000 56000 397153 (0:Fin 8) pilot_prime_397153 (by decide) (by decide) (by decide)
theorem c0_10_11 : Offers 100000 48000 56000 (0:Fin 8) 2891999 3147567 := join c0_10_10 c0_11_11 (by decide) (by decide) (by decide)
theorem c0_8_11 : Offers 100000 48000 56000 (0:Fin 8) 2637679 3147567 := join c0_8_9 c0_10_11 (by decide) (by decide) (by decide)
theorem c0_12_12 : Offers 100000 48000 56000 (0:Fin 8) 3146047 3274047 := single 100000 48000 56000 419473 (0:Fin 8) pilot_prime_419473 (by decide) (by decide) (by decide)
theorem c0_13_13 : Offers 100000 48000 56000 (0:Fin 8) 3273887 3401887 := single 100000 48000 56000 442033 (0:Fin 8) pilot_prime_442033 (by decide) (by decide) (by decide)
theorem c0_12_13 : Offers 100000 48000 56000 (0:Fin 8) 3146047 3401887 := join c0_12_12 c0_13_13 (by decide) (by decide) (by decide)
theorem c0_14_14 : Offers 100000 48000 56000 (0:Fin 8) 3399823 3527823 := single 100000 48000 56000 464257 (0:Fin 8) pilot_prime_464257 (by decide) (by decide) (by decide)
theorem c0_12_14 : Offers 100000 48000 56000 (0:Fin 8) 3146047 3527823 := join c0_12_13 c0_14_14 (by decide) (by decide) (by decide)
theorem c0_8_14 : Offers 100000 48000 56000 (0:Fin 8) 2637679 3527823 := join c0_8_11 c0_12_14 (by decide) (by decide) (by decide)
theorem c0_0_14 : Offers 100000 48000 56000 (0:Fin 8) 1619039 3527823 := join c0_0_7 c0_8_14 (by decide) (by decide) (by decide)
theorem c0_15_15 : Offers 100000 48000 56000 (0:Fin 8) 3527663 3655663 := single 100000 48000 56000 486817 (0:Fin 8) pilot_prime_486817 (by decide) (by decide) (by decide)
theorem c0_16_16 : Offers 100000 48000 56000 (0:Fin 8) 3655231 3783231 := single 100000 48000 56000 509329 (0:Fin 8) pilot_prime_509329 (by decide) (by decide) (by decide)
theorem c0_15_16 : Offers 100000 48000 56000 (0:Fin 8) 3527663 3783231 := join c0_15_15 c0_16_16 (by decide) (by decide) (by decide)
theorem c0_17_17 : Offers 100000 48000 56000 (0:Fin 8) 3782799 3910799 := single 100000 48000 56000 531841 (0:Fin 8) pilot_prime_531841 (by decide) (by decide) (by decide)
theorem c0_18_18 : Offers 100000 48000 56000 (0:Fin 8) 3909551 4037551 := single 100000 48000 56000 554209 (0:Fin 8) pilot_prime_554209 (by decide) (by decide) (by decide)
theorem c0_17_18 : Offers 100000 48000 56000 (0:Fin 8) 3782799 4037551 := join c0_17_17 c0_18_18 (by decide) (by decide) (by decide)
theorem c0_15_18 : Offers 100000 48000 56000 (0:Fin 8) 3527663 4037551 := join c0_15_16 c0_17_18 (by decide) (by decide) (by decide)
theorem c0_19_19 : Offers 100000 48000 56000 (0:Fin 8) 4037391 4165391 := single 100000 48000 56000 576769 (0:Fin 8) pilot_prime_576769 (by decide) (by decide) (by decide)
theorem c0_20_20 : Offers 100000 48000 56000 (0:Fin 8) 4164959 4292959 := single 100000 48000 56000 599281 (0:Fin 8) pilot_prime_599281 (by decide) (by decide) (by decide)
theorem c0_19_20 : Offers 100000 48000 56000 (0:Fin 8) 4037391 4292959 := join c0_19_19 c0_20_20 (by decide) (by decide) (by decide)
theorem c0_21_21 : Offers 100000 48000 56000 (0:Fin 8) 4291983 4419983 := single 100000 48000 56000 621697 (0:Fin 8) pilot_prime_621697 (by decide) (by decide) (by decide)
theorem c0_19_21 : Offers 100000 48000 56000 (0:Fin 8) 4037391 4419983 := join c0_19_20 c0_21_21 (by decide) (by decide) (by decide)
theorem c0_15_21 : Offers 100000 48000 56000 (0:Fin 8) 3527663 4419983 := join c0_15_18 c0_19_21 (by decide) (by decide) (by decide)
theorem c0_22_22 : Offers 100000 48000 56000 (0:Fin 8) 4419823 4547823 := single 100000 48000 56000 644257 (0:Fin 8) pilot_prime_644257 (by decide) (by decide) (by decide)
theorem c0_23_23 : Offers 100000 48000 56000 (0:Fin 8) 4547391 4675391 := single 100000 48000 56000 666769 (0:Fin 8) pilot_prime_666769 (by decide) (by decide) (by decide)
theorem c0_22_23 : Offers 100000 48000 56000 (0:Fin 8) 4419823 4675391 := join c0_22_22 c0_23_23 (by decide) (by decide) (by decide)
theorem c0_24_24 : Offers 100000 48000 56000 (0:Fin 8) 4674687 4802687 := single 100000 48000 56000 689233 (0:Fin 8) pilot_prime_689233 (by decide) (by decide) (by decide)
theorem c0_25_25 : Offers 100000 48000 56000 (0:Fin 8) 4802527 4930527 := single 100000 48000 56000 711793 (0:Fin 8) pilot_prime_711793 (by decide) (by decide) (by decide)
theorem c0_24_25 : Offers 100000 48000 56000 (0:Fin 8) 4674687 4930527 := join c0_24_24 c0_25_25 (by decide) (by decide) (by decide)
theorem c0_22_25 : Offers 100000 48000 56000 (0:Fin 8) 4419823 4930527 := join c0_22_23 c0_24_25 (by decide) (by decide) (by decide)
theorem c0_26_26 : Offers 100000 48000 56000 (0:Fin 8) 4929007 5057007 := single 100000 48000 56000 734113 (0:Fin 8) pilot_prime_734113 (by decide) (by decide) (by decide)
theorem c0_27_27 : Offers 100000 48000 56000 (0:Fin 8) 5056847 5184847 := single 100000 48000 56000 756673 (0:Fin 8) pilot_prime_756673 (by decide) (by decide) (by decide)
theorem c0_26_27 : Offers 100000 48000 56000 (0:Fin 8) 4929007 5184847 := join c0_26_26 c0_27_27 (by decide) (by decide) (by decide)
theorem c0_28_28 : Offers 100000 48000 56000 (0:Fin 8) 5184143 5312143 := single 100000 48000 56000 779137 (0:Fin 8) pilot_prime_779137 (by decide) (by decide) (by decide)
theorem c0_26_28 : Offers 100000 48000 56000 (0:Fin 8) 4929007 5312143 := join c0_26_27 c0_28_28 (by decide) (by decide) (by decide)
theorem c0_22_28 : Offers 100000 48000 56000 (0:Fin 8) 4419823 5312143 := join c0_22_25 c0_26_28 (by decide) (by decide) (by decide)
theorem c0_15_28 : Offers 100000 48000 56000 (0:Fin 8) 3527663 5312143 := join c0_15_21 c0_22_28 (by decide) (by decide) (by decide)
theorem c0_0_28 : Offers 100000 48000 56000 (0:Fin 8) 1619039 5312143 := join c0_0_14 c0_15_28 (by decide) (by decide) (by decide)
theorem c0_29_29 : Offers 100000 48000 56000 (0:Fin 8) 5309263 5437263 := single 100000 48000 56000 801217 (0:Fin 8) pilot_prime_801217 (by decide) (by decide) (by decide)
theorem c0_30_30 : Offers 100000 48000 56000 (0:Fin 8) 5437103 5565103 := single 100000 48000 56000 823777 (0:Fin 8) pilot_prime_823777 (by decide) (by decide) (by decide)
theorem c0_29_30 : Offers 100000 48000 56000 (0:Fin 8) 5309263 5565103 := join c0_29_29 c0_30_30 (by decide) (by decide) (by decide)
theorem c0_31_31 : Offers 100000 48000 56000 (0:Fin 8) 5561951 5689951 := single 100000 48000 56000 845809 (0:Fin 8) pilot_prime_845809 (by decide) (by decide) (by decide)
theorem c0_32_32 : Offers 100000 48000 56000 (0:Fin 8) 5689791 5817791 := single 100000 48000 56000 868369 (0:Fin 8) pilot_prime_868369 (by decide) (by decide) (by decide)
theorem c0_31_32 : Offers 100000 48000 56000 (0:Fin 8) 5561951 5817791 := join c0_31_31 c0_32_32 (by decide) (by decide) (by decide)
theorem c0_29_32 : Offers 100000 48000 56000 (0:Fin 8) 5309263 5817791 := join c0_29_30 c0_31_32 (by decide) (by decide) (by decide)
theorem c0_33_33 : Offers 100000 48000 56000 (0:Fin 8) 5817359 5945359 := single 100000 48000 56000 890881 (0:Fin 8) pilot_prime_890881 (by decide) (by decide) (by decide)
theorem c0_34_34 : Offers 100000 48000 56000 (0:Fin 8) 5945199 6073199 := single 100000 48000 56000 913441 (0:Fin 8) pilot_prime_913441 (by decide) (by decide) (by decide)
theorem c0_33_34 : Offers 100000 48000 56000 (0:Fin 8) 5817359 6073199 := join c0_33_33 c0_34_34 (by decide) (by decide) (by decide)
theorem c0_35_35 : Offers 100000 48000 56000 (0:Fin 8) 6071679 6199679 := single 100000 48000 56000 935761 (0:Fin 8) pilot_prime_935761 (by decide) (by decide) (by decide)
theorem c0_36_36 : Offers 100000 48000 56000 (0:Fin 8) 6197343 6325343 := single 100000 48000 56000 957937 (0:Fin 8) pilot_prime_957937 (by decide) (by decide) (by decide)
theorem c0_35_36 : Offers 100000 48000 56000 (0:Fin 8) 6071679 6325343 := join c0_35_35 c0_36_36 (by decide) (by decide) (by decide)
theorem c0_33_36 : Offers 100000 48000 56000 (0:Fin 8) 5817359 6325343 := join c0_33_34 c0_35_36 (by decide) (by decide) (by decide)
theorem c0_29_36 : Offers 100000 48000 56000 (0:Fin 8) 5309263 6325343 := join c0_29_32 c0_33_36 (by decide) (by decide) (by decide)
theorem c0_37_37 : Offers 100000 48000 56000 (0:Fin 8) 6324911 6452911 := single 100000 48000 56000 980449 (0:Fin 8) pilot_prime_980449 (by decide) (by decide) (by decide)
theorem c0_38_38 : Offers 100000 48000 56000 (0:Fin 8) 6452207 6580207 := single 100000 48000 56000 1002913 (0:Fin 8) pilot_prime_1002913 (by decide) (by decide) (by decide)
theorem c0_37_38 : Offers 100000 48000 56000 (0:Fin 8) 6324911 6580207 := join c0_37_37 c0_38_38 (by decide) (by decide) (by decide)
theorem c0_39_39 : Offers 100000 48000 56000 (0:Fin 8) 6578959 6706959 := single 100000 48000 56000 1025281 (0:Fin 8) pilot_prime_1025281 (by decide) (by decide) (by decide)
theorem c0_40_40 : Offers 100000 48000 56000 (0:Fin 8) 6706799 6834799 := single 100000 48000 56000 1047841 (0:Fin 8) pilot_prime_1047841 (by decide) (by decide) (by decide)
theorem c0_39_40 : Offers 100000 48000 56000 (0:Fin 8) 6578959 6834799 := join c0_39_39 c0_40_40 (by decide) (by decide) (by decide)
theorem c0_37_40 : Offers 100000 48000 56000 (0:Fin 8) 6324911 6834799 := join c0_37_38 c0_39_40 (by decide) (by decide) (by decide)
theorem c0_41_41 : Offers 100000 48000 56000 (0:Fin 8) 6833823 6961823 := single 100000 48000 56000 1070257 (0:Fin 8) pilot_prime_1070257 (by decide) (by decide) (by decide)
theorem c0_42_42 : Offers 100000 48000 56000 (0:Fin 8) 6959487 7087487 := single 100000 48000 56000 1092433 (0:Fin 8) pilot_prime_1092433 (by decide) (by decide) (by decide)
theorem c0_41_42 : Offers 100000 48000 56000 (0:Fin 8) 6833823 7087487 := join c0_41_41 c0_42_42 (by decide) (by decide) (by decide)
theorem c0_43_43 : Offers 100000 48000 56000 (0:Fin 8) 7086511 7214511 := single 100000 48000 56000 1114849 (0:Fin 8) pilot_prime_1114849 (by decide) (by decide) (by decide)
theorem c0_41_43 : Offers 100000 48000 56000 (0:Fin 8) 6833823 7214511 := join c0_41_42 c0_43_43 (by decide) (by decide) (by decide)
theorem c0_37_43 : Offers 100000 48000 56000 (0:Fin 8) 6324911 7214511 := join c0_37_40 c0_41_43 (by decide) (by decide) (by decide)
theorem c0_29_43 : Offers 100000 48000 56000 (0:Fin 8) 5309263 7214511 := join c0_29_36 c0_37_43 (by decide) (by decide) (by decide)
theorem c0_44_44 : Offers 100000 48000 56000 (0:Fin 8) 7213807 7341807 := single 100000 48000 56000 1137313 (0:Fin 8) pilot_prime_1137313 (by decide) (by decide) (by decide)
theorem c0_45_45 : Offers 100000 48000 56000 (0:Fin 8) 7341103 7469103 := single 100000 48000 56000 1159777 (0:Fin 8) pilot_prime_1159777 (by decide) (by decide) (by decide)
theorem c0_44_45 : Offers 100000 48000 56000 (0:Fin 8) 7213807 7469103 := join c0_44_44 c0_45_45 (by decide) (by decide) (by decide)
theorem c0_46_46 : Offers 100000 48000 56000 (0:Fin 8) 7468671 7596671 := single 100000 48000 56000 1182289 (0:Fin 8) pilot_prime_1182289 (by decide) (by decide) (by decide)
theorem c0_47_47 : Offers 100000 48000 56000 (0:Fin 8) 7594879 7722879 := single 100000 48000 56000 1204561 (0:Fin 8) pilot_prime_1204561 (by decide) (by decide) (by decide)
theorem c0_46_47 : Offers 100000 48000 56000 (0:Fin 8) 7468671 7722879 := join c0_46_46 c0_47_47 (by decide) (by decide) (by decide)
theorem c0_44_47 : Offers 100000 48000 56000 (0:Fin 8) 7213807 7722879 := join c0_44_45 c0_46_47 (by decide) (by decide) (by decide)
theorem c0_48_48 : Offers 100000 48000 56000 (0:Fin 8) 7721903 7849903 := single 100000 48000 56000 1226977 (0:Fin 8) pilot_prime_1226977 (by decide) (by decide) (by decide)
theorem c0_49_49 : Offers 100000 48000 56000 (0:Fin 8) 7849471 7977471 := single 100000 48000 56000 1249489 (0:Fin 8) pilot_prime_1249489 (by decide) (by decide) (by decide)
theorem c0_48_49 : Offers 100000 48000 56000 (0:Fin 8) 7721903 7977471 := join c0_48_48 c0_49_49 (by decide) (by decide) (by decide)
theorem c0_50_50 : Offers 100000 48000 56000 (0:Fin 8) 7977311 8105311 := single 100000 48000 56000 1272049 (0:Fin 8) pilot_prime_1272049 (by decide) (by decide) (by decide)
theorem c0_48_50 : Offers 100000 48000 56000 (0:Fin 8) 7721903 8105311 := join c0_48_49 c0_50_50 (by decide) (by decide) (by decide)
theorem c0_44_50 : Offers 100000 48000 56000 (0:Fin 8) 7213807 8105311 := join c0_44_47 c0_48_50 (by decide) (by decide) (by decide)
theorem c0_51_51 : Offers 100000 48000 56000 (0:Fin 8) 8105151 8233151 := single 100000 48000 56000 1294609 (0:Fin 8) pilot_prime_1294609 (by decide) (by decide) (by decide)
theorem c0_52_52 : Offers 100000 48000 56000 (0:Fin 8) 8231359 8359359 := single 100000 48000 56000 1316881 (0:Fin 8) pilot_prime_1316881 (by decide) (by decide) (by decide)
theorem c0_51_52 : Offers 100000 48000 56000 (0:Fin 8) 8105151 8359359 := join c0_51_51 c0_52_52 (by decide) (by decide) (by decide)
theorem c0_53_53 : Offers 100000 48000 56000 (0:Fin 8) 8358383 8486383 := single 100000 48000 56000 1339297 (0:Fin 8) pilot_prime_1339297 (by decide) (by decide) (by decide)
theorem c0_54_54 : Offers 100000 48000 56000 (0:Fin 8) 8485951 8613951 := single 100000 48000 56000 1361809 (0:Fin 8) pilot_prime_1361809 (by decide) (by decide) (by decide)
theorem c0_53_54 : Offers 100000 48000 56000 (0:Fin 8) 8358383 8613951 := join c0_53_53 c0_54_54 (by decide) (by decide) (by decide)
theorem c0_51_54 : Offers 100000 48000 56000 (0:Fin 8) 8105151 8613951 := join c0_51_52 c0_53_54 (by decide) (by decide) (by decide)
theorem c0_55_55 : Offers 100000 48000 56000 (0:Fin 8) 8611343 8739343 := single 100000 48000 56000 1383937 (0:Fin 8) pilot_prime_1383937 (by decide) (by decide) (by decide)
theorem c0_56_56 : Offers 100000 48000 56000 (0:Fin 8) 8739183 8867183 := single 100000 48000 56000 1406497 (0:Fin 8) pilot_prime_1406497 (by decide) (by decide) (by decide)
theorem c0_55_56 : Offers 100000 48000 56000 (0:Fin 8) 8611343 8867183 := join c0_55_55 c0_56_56 (by decide) (by decide) (by decide)
theorem c0_57_57 : Offers 100000 48000 56000 (0:Fin 8) 8865391 8993391 := single 100000 48000 56000 1428769 (0:Fin 8) pilot_prime_1428769 (by decide) (by decide) (by decide)
theorem c0_55_57 : Offers 100000 48000 56000 (0:Fin 8) 8611343 8993391 := join c0_55_56 c0_57_57 (by decide) (by decide) (by decide)
theorem c0_51_57 : Offers 100000 48000 56000 (0:Fin 8) 8105151 8993391 := join c0_51_54 c0_55_57 (by decide) (by decide) (by decide)
theorem c0_44_57 : Offers 100000 48000 56000 (0:Fin 8) 7213807 8993391 := join c0_44_50 c0_51_57 (by decide) (by decide) (by decide)
theorem c0_29_57 : Offers 100000 48000 56000 (0:Fin 8) 5309263 8993391 := join c0_29_43 c0_44_57 (by decide) (by decide) (by decide)
theorem c0_0_57 : Offers 100000 48000 56000 (0:Fin 8) 1619039 8993391 := join c0_0_28 c0_29_57 (by decide) (by decide) (by decide)
theorem c0_58_58 : Offers 100000 48000 56000 (0:Fin 8) 8991599 9119599 := single 100000 48000 56000 1451041 (0:Fin 8) pilot_prime_1451041 (by decide) (by decide) (by decide)
theorem c0_59_59 : Offers 100000 48000 56000 (0:Fin 8) 9119439 9247439 := single 100000 48000 56000 1473601 (0:Fin 8) pilot_prime_1473601 (by decide) (by decide) (by decide)
theorem c0_58_59 : Offers 100000 48000 56000 (0:Fin 8) 8991599 9247439 := join c0_58_58 c0_59_59 (by decide) (by decide) (by decide)
theorem c0_60_60 : Offers 100000 48000 56000 (0:Fin 8) 9245103 9373103 := single 100000 48000 56000 1495777 (0:Fin 8) pilot_prime_1495777 (by decide) (by decide) (by decide)
theorem c0_61_61 : Offers 100000 48000 56000 (0:Fin 8) 9372943 9500943 := single 100000 48000 56000 1518337 (0:Fin 8) pilot_prime_1518337 (by decide) (by decide) (by decide)
theorem c0_60_61 : Offers 100000 48000 56000 (0:Fin 8) 9245103 9500943 := join c0_60_60 c0_61_61 (by decide) (by decide) (by decide)
theorem c0_58_61 : Offers 100000 48000 56000 (0:Fin 8) 8991599 9500943 := join c0_58_59 c0_60_61 (by decide) (by decide) (by decide)
theorem c0_62_62 : Offers 100000 48000 56000 (0:Fin 8) 9500511 9628511 := single 100000 48000 56000 1540849 (0:Fin 8) pilot_prime_1540849 (by decide) (by decide) (by decide)
theorem c0_63_63 : Offers 100000 48000 56000 (0:Fin 8) 9628351 9756351 := single 100000 48000 56000 1563409 (0:Fin 8) pilot_prime_1563409 (by decide) (by decide) (by decide)
theorem c0_62_63 : Offers 100000 48000 56000 (0:Fin 8) 9500511 9756351 := join c0_62_62 c0_63_63 (by decide) (by decide) (by decide)
theorem c0_64_64 : Offers 100000 48000 56000 (0:Fin 8) 9753743 9881743 := single 100000 48000 56000 1585537 (0:Fin 8) pilot_prime_1585537 (by decide) (by decide) (by decide)
theorem c0_65_65 : Offers 100000 48000 56000 (0:Fin 8) 9880223 10008223 := single 100000 48000 56000 1607857 (0:Fin 8) pilot_prime_1607857 (by decide) (by decide) (by decide)
theorem c0_64_65 : Offers 100000 48000 56000 (0:Fin 8) 9753743 10008223 := join c0_64_64 c0_65_65 (by decide) (by decide) (by decide)
theorem c0_62_65 : Offers 100000 48000 56000 (0:Fin 8) 9500511 10008223 := join c0_62_63 c0_64_65 (by decide) (by decide) (by decide)
theorem c0_58_65 : Offers 100000 48000 56000 (0:Fin 8) 8991599 10008223 := join c0_58_61 c0_62_65 (by decide) (by decide) (by decide)
theorem c0_66_66 : Offers 100000 48000 56000 (0:Fin 8) 10007247 10135247 := single 100000 48000 56000 1630273 (0:Fin 8) pilot_prime_1630273 (by decide) (by decide) (by decide)
theorem c0_67_67 : Offers 100000 48000 56000 (0:Fin 8) 10134543 10262543 := single 100000 48000 56000 1652737 (0:Fin 8) pilot_prime_1652737 (by decide) (by decide) (by decide)
theorem c0_66_67 : Offers 100000 48000 56000 (0:Fin 8) 10007247 10262543 := join c0_66_66 c0_67_67 (by decide) (by decide) (by decide)
theorem c0_68_68 : Offers 100000 48000 56000 (0:Fin 8) 10261023 10389023 := single 100000 48000 56000 1675057 (0:Fin 8) pilot_prime_1675057 (by decide) (by decide) (by decide)
theorem c0_69_69 : Offers 100000 48000 56000 (0:Fin 8) 10385599 10513599 := single 100000 48000 56000 1697041 (0:Fin 8) pilot_prime_1697041 (by decide) (by decide) (by decide)
theorem c0_68_69 : Offers 100000 48000 56000 (0:Fin 8) 10261023 10513599 := join c0_68_68 c0_69_69 (by decide) (by decide) (by decide)
theorem c0_66_69 : Offers 100000 48000 56000 (0:Fin 8) 10007247 10513599 := join c0_66_67 c0_68_69 (by decide) (by decide) (by decide)
theorem c0_70_70 : Offers 100000 48000 56000 (0:Fin 8) 10512351 10640351 := single 100000 48000 56000 1719409 (0:Fin 8) pilot_prime_1719409 (by decide) (by decide) (by decide)
theorem c0_71_71 : Offers 100000 48000 56000 (0:Fin 8) 10640191 10768191 := single 100000 48000 56000 1741969 (0:Fin 8) pilot_prime_1741969 (by decide) (by decide) (by decide)
theorem c0_70_71 : Offers 100000 48000 56000 (0:Fin 8) 10512351 10768191 := join c0_70_70 c0_71_71 (by decide) (by decide) (by decide)
theorem c0_72_72 : Offers 100000 48000 56000 (0:Fin 8) 10766671 10894671 := single 100000 48000 56000 1764289 (0:Fin 8) pilot_prime_1764289 (by decide) (by decide) (by decide)
theorem c0_70_72 : Offers 100000 48000 56000 (0:Fin 8) 10512351 10894671 := join c0_70_71 c0_72_72 (by decide) (by decide) (by decide)
theorem c0_66_72 : Offers 100000 48000 56000 (0:Fin 8) 10007247 10894671 := join c0_66_69 c0_70_72 (by decide) (by decide) (by decide)
theorem c0_58_72 : Offers 100000 48000 56000 (0:Fin 8) 8991599 10894671 := join c0_58_65 c0_66_72 (by decide) (by decide) (by decide)
theorem c0_73_73 : Offers 100000 48000 56000 (0:Fin 8) 10893967 11021967 := single 100000 48000 56000 1786753 (0:Fin 8) pilot_prime_1786753 (by decide) (by decide) (by decide)
theorem c0_74_74 : Offers 100000 48000 56000 (0:Fin 8) 11021263 11149263 := single 100000 48000 56000 1809217 (0:Fin 8) pilot_prime_1809217 (by decide) (by decide) (by decide)
theorem c0_73_74 : Offers 100000 48000 56000 (0:Fin 8) 10893967 11149263 := join c0_73_73 c0_74_74 (by decide) (by decide) (by decide)
theorem c0_75_75 : Offers 100000 48000 56000 (0:Fin 8) 11148559 11276559 := single 100000 48000 56000 1831681 (0:Fin 8) pilot_prime_1831681 (by decide) (by decide) (by decide)
theorem c0_76_76 : Offers 100000 48000 56000 (0:Fin 8) 11274223 11402223 := single 100000 48000 56000 1853857 (0:Fin 8) pilot_prime_1853857 (by decide) (by decide) (by decide)
theorem c0_75_76 : Offers 100000 48000 56000 (0:Fin 8) 11148559 11402223 := join c0_75_75 c0_76_76 (by decide) (by decide) (by decide)
theorem c0_73_76 : Offers 100000 48000 56000 (0:Fin 8) 10893967 11402223 := join c0_73_74 c0_75_76 (by decide) (by decide) (by decide)
theorem c0_77_77 : Offers 100000 48000 56000 (0:Fin 8) 11402063 11530063 := single 100000 48000 56000 1876417 (0:Fin 8) pilot_prime_1876417 (by decide) (by decide) (by decide)
theorem c0_78_78 : Offers 100000 48000 56000 (0:Fin 8) 11529903 11657903 := single 100000 48000 56000 1898977 (0:Fin 8) pilot_prime_1898977 (by decide) (by decide) (by decide)
theorem c0_77_78 : Offers 100000 48000 56000 (0:Fin 8) 11402063 11657903 := join c0_77_77 c0_78_78 (by decide) (by decide) (by decide)
theorem c0_79_79 : Offers 100000 48000 56000 (0:Fin 8) 11657743 11785743 := single 100000 48000 56000 1921537 (0:Fin 8) pilot_prime_1921537 (by decide) (by decide) (by decide)
theorem c0_77_79 : Offers 100000 48000 56000 (0:Fin 8) 11402063 11785743 := join c0_77_78 c0_79_79 (by decide) (by decide) (by decide)
theorem c0_73_79 : Offers 100000 48000 56000 (0:Fin 8) 10893967 11785743 := join c0_73_76 c0_77_79 (by decide) (by decide) (by decide)
theorem c0_80_80 : Offers 100000 48000 56000 (0:Fin 8) 11785311 11913311 := single 100000 48000 56000 1944049 (0:Fin 8) pilot_prime_1944049 (by decide) (by decide) (by decide)
theorem c0_81_81 : Offers 100000 48000 56000 (0:Fin 8) 11912879 12040879 := single 100000 48000 56000 1966561 (0:Fin 8) pilot_prime_1966561 (by decide) (by decide) (by decide)
theorem c0_80_81 : Offers 100000 48000 56000 (0:Fin 8) 11785311 12040879 := join c0_80_80 c0_81_81 (by decide) (by decide) (by decide)
theorem c0_82_82 : Offers 100000 48000 56000 (0:Fin 8) 12040447 12168447 := single 100000 48000 56000 1989073 (0:Fin 8) pilot_prime_1989073 (by decide) (by decide) (by decide)
theorem c0_83_83 : Offers 100000 48000 56000 (0:Fin 8) 12167199 12295199 := single 100000 48000 56000 2011441 (0:Fin 8) pilot_prime_2011441 (by decide) (by decide) (by decide)
theorem c0_82_83 : Offers 100000 48000 56000 (0:Fin 8) 12040447 12295199 := join c0_82_82 c0_83_83 (by decide) (by decide) (by decide)
theorem c0_80_83 : Offers 100000 48000 56000 (0:Fin 8) 11785311 12295199 := join c0_80_81 c0_82_83 (by decide) (by decide) (by decide)
theorem c0_84_84 : Offers 100000 48000 56000 (0:Fin 8) 12294767 12422767 := single 100000 48000 56000 2033953 (0:Fin 8) pilot_prime_2033953 (by decide) (by decide) (by decide)
theorem c0_85_85 : Offers 100000 48000 56000 (0:Fin 8) 12420159 12548159 := single 100000 48000 56000 2056081 (0:Fin 8) pilot_prime_2056081 (by decide) (by decide) (by decide)
theorem c0_84_85 : Offers 100000 48000 56000 (0:Fin 8) 12294767 12548159 := join c0_84_84 c0_85_85 (by decide) (by decide) (by decide)
theorem c0_86_86 : Offers 100000 48000 56000 (0:Fin 8) 12547183 12675183 := single 100000 48000 56000 2078497 (0:Fin 8) pilot_prime_2078497 (by decide) (by decide) (by decide)
theorem c0_84_86 : Offers 100000 48000 56000 (0:Fin 8) 12294767 12675183 := join c0_84_85 c0_86_86 (by decide) (by decide) (by decide)
theorem c0_80_86 : Offers 100000 48000 56000 (0:Fin 8) 11785311 12675183 := join c0_80_83 c0_84_86 (by decide) (by decide) (by decide)
theorem c0_73_86 : Offers 100000 48000 56000 (0:Fin 8) 10893967 12675183 := join c0_73_79 c0_80_86 (by decide) (by decide) (by decide)
theorem c0_58_86 : Offers 100000 48000 56000 (0:Fin 8) 8991599 12675183 := join c0_58_72 c0_73_86 (by decide) (by decide) (by decide)
theorem c0_87_87 : Offers 100000 48000 56000 (0:Fin 8) 12674207 12802207 := single 100000 48000 56000 2100913 (0:Fin 8) pilot_prime_2100913 (by decide) (by decide) (by decide)
theorem c0_88_88 : Offers 100000 48000 56000 (0:Fin 8) 12801503 12929503 := single 100000 48000 56000 2123377 (0:Fin 8) pilot_prime_2123377 (by decide) (by decide) (by decide)
theorem c0_87_88 : Offers 100000 48000 56000 (0:Fin 8) 12674207 12929503 := join c0_87_87 c0_88_88 (by decide) (by decide) (by decide)
theorem c0_89_89 : Offers 100000 48000 56000 (0:Fin 8) 12929343 13057343 := single 100000 48000 56000 2145937 (0:Fin 8) pilot_prime_2145937 (by decide) (by decide) (by decide)
theorem c0_90_90 : Offers 100000 48000 56000 (0:Fin 8) 13057183 13185183 := single 100000 48000 56000 2168497 (0:Fin 8) pilot_prime_2168497 (by decide) (by decide) (by decide)
theorem c0_89_90 : Offers 100000 48000 56000 (0:Fin 8) 12929343 13185183 := join c0_89_89 c0_90_90 (by decide) (by decide) (by decide)
theorem c0_87_90 : Offers 100000 48000 56000 (0:Fin 8) 12674207 13185183 := join c0_87_88 c0_89_90 (by decide) (by decide) (by decide)
theorem c0_91_91 : Offers 100000 48000 56000 (0:Fin 8) 13183663 13311663 := single 100000 48000 56000 2190817 (0:Fin 8) pilot_prime_2190817 (by decide) (by decide) (by decide)
theorem c0_92_92 : Offers 100000 48000 56000 (0:Fin 8) 13310143 13438143 := single 100000 48000 56000 2213137 (0:Fin 8) pilot_prime_2213137 (by decide) (by decide) (by decide)
theorem c0_91_92 : Offers 100000 48000 56000 (0:Fin 8) 13183663 13438143 := join c0_91_91 c0_92_92 (by decide) (by decide) (by decide)
theorem c0_93_93 : Offers 100000 48000 56000 (0:Fin 8) 13437167 13565167 := single 100000 48000 56000 2235553 (0:Fin 8) pilot_prime_2235553 (by decide) (by decide) (by decide)
theorem c0_91_93 : Offers 100000 48000 56000 (0:Fin 8) 13183663 13565167 := join c0_91_92 c0_93_93 (by decide) (by decide) (by decide)
theorem c0_87_93 : Offers 100000 48000 56000 (0:Fin 8) 12674207 13565167 := join c0_87_90 c0_91_93 (by decide) (by decide) (by decide)
theorem c0_94_94 : Offers 100000 48000 56000 (0:Fin 8) 13563647 13691647 := single 100000 48000 56000 2257873 (0:Fin 8) pilot_prime_2257873 (by decide) (by decide) (by decide)
theorem c0_95_95 : Offers 100000 48000 56000 (0:Fin 8) 13691487 13819487 := single 100000 48000 56000 2280433 (0:Fin 8) pilot_prime_2280433 (by decide) (by decide) (by decide)
theorem c0_94_95 : Offers 100000 48000 56000 (0:Fin 8) 13563647 13819487 := join c0_94_94 c0_95_95 (by decide) (by decide) (by decide)
theorem c0_96_96 : Offers 100000 48000 56000 (0:Fin 8) 13817967 13945967 := single 100000 48000 56000 2302753 (0:Fin 8) pilot_prime_2302753 (by decide) (by decide) (by decide)
theorem c0_97_97 : Offers 100000 48000 56000 (0:Fin 8) 13943631 14071631 := single 100000 48000 56000 2324929 (0:Fin 8) pilot_prime_2324929 (by decide) (by decide) (by decide)
theorem c0_96_97 : Offers 100000 48000 56000 (0:Fin 8) 13817967 14071631 := join c0_96_96 c0_97_97 (by decide) (by decide) (by decide)
theorem c0_94_97 : Offers 100000 48000 56000 (0:Fin 8) 13563647 14071631 := join c0_94_95 c0_96_97 (by decide) (by decide) (by decide)
theorem c0_98_98 : Offers 100000 48000 56000 (0:Fin 8) 14071199 14199199 := single 100000 48000 56000 2347441 (0:Fin 8) pilot_prime_2347441 (by decide) (by decide) (by decide)
theorem c0_99_99 : Offers 100000 48000 56000 (0:Fin 8) 14197679 14325679 := single 100000 48000 56000 2369761 (0:Fin 8) pilot_prime_2369761 (by decide) (by decide) (by decide)
theorem c0_98_99 : Offers 100000 48000 56000 (0:Fin 8) 14071199 14325679 := join c0_98_98 c0_99_99 (by decide) (by decide) (by decide)
theorem c0_100_100 : Offers 100000 48000 56000 (0:Fin 8) 14323343 14451343 := single 100000 48000 56000 2391937 (0:Fin 8) pilot_prime_2391937 (by decide) (by decide) (by decide)
theorem c0_98_100 : Offers 100000 48000 56000 (0:Fin 8) 14071199 14451343 := join c0_98_99 c0_100_100 (by decide) (by decide) (by decide)
theorem c0_94_100 : Offers 100000 48000 56000 (0:Fin 8) 13563647 14451343 := join c0_94_97 c0_98_100 (by decide) (by decide) (by decide)
theorem c0_87_100 : Offers 100000 48000 56000 (0:Fin 8) 12674207 14451343 := join c0_87_93 c0_94_100 (by decide) (by decide) (by decide)
theorem c0_101_101 : Offers 100000 48000 56000 (0:Fin 8) 14450367 14578367 := single 100000 48000 56000 2414353 (0:Fin 8) pilot_prime_2414353 (by decide) (by decide) (by decide)
theorem c0_102_102 : Offers 100000 48000 56000 (0:Fin 8) 14576031 14704031 := single 100000 48000 56000 2436529 (0:Fin 8) pilot_prime_2436529 (by decide) (by decide) (by decide)
theorem c0_101_102 : Offers 100000 48000 56000 (0:Fin 8) 14450367 14704031 := join c0_101_101 c0_102_102 (by decide) (by decide) (by decide)
theorem c0_103_103 : Offers 100000 48000 56000 (0:Fin 8) 14701151 14829151 := single 100000 48000 56000 2458609 (0:Fin 8) pilot_prime_2458609 (by decide) (by decide) (by decide)
theorem c0_104_104 : Offers 100000 48000 56000 (0:Fin 8) 14828991 14956991 := single 100000 48000 56000 2481169 (0:Fin 8) pilot_prime_2481169 (by decide) (by decide) (by decide)
theorem c0_103_104 : Offers 100000 48000 56000 (0:Fin 8) 14701151 14956991 := join c0_103_103 c0_104_104 (by decide) (by decide) (by decide)
theorem c0_101_104 : Offers 100000 48000 56000 (0:Fin 8) 14450367 14956991 := join c0_101_102 c0_103_104 (by decide) (by decide) (by decide)
theorem c0_105_105 : Offers 100000 48000 56000 (0:Fin 8) 14956831 15084831 := single 100000 48000 56000 2503729 (0:Fin 8) pilot_prime_2503729 (by decide) (by decide) (by decide)
theorem c0_106_106 : Offers 100000 48000 56000 (0:Fin 8) 15084671 15212671 := single 100000 48000 56000 2526289 (0:Fin 8) pilot_prime_2526289 (by decide) (by decide) (by decide)
theorem c0_105_106 : Offers 100000 48000 56000 (0:Fin 8) 14956831 15212671 := join c0_105_105 c0_106_106 (by decide) (by decide) (by decide)
theorem c0_107_107 : Offers 100000 48000 56000 (0:Fin 8) 15212511 15340511 := single 100000 48000 56000 2548849 (0:Fin 8) pilot_prime_2548849 (by decide) (by decide) (by decide)
theorem c0_105_107 : Offers 100000 48000 56000 (0:Fin 8) 14956831 15340511 := join c0_105_106 c0_107_107 (by decide) (by decide) (by decide)
theorem c0_101_107 : Offers 100000 48000 56000 (0:Fin 8) 14450367 15340511 := join c0_101_104 c0_105_107 (by decide) (by decide) (by decide)
theorem c0_108_108 : Offers 100000 48000 56000 (0:Fin 8) 15340351 15468351 := single 100000 48000 56000 2571409 (0:Fin 8) pilot_prime_2571409 (by decide) (by decide) (by decide)
theorem c0_109_109 : Offers 100000 48000 56000 (0:Fin 8) 15467103 15595103 := single 100000 48000 56000 2593777 (0:Fin 8) pilot_prime_2593777 (by decide) (by decide) (by decide)
theorem c0_108_109 : Offers 100000 48000 56000 (0:Fin 8) 15340351 15595103 := join c0_108_108 c0_109_109 (by decide) (by decide) (by decide)
theorem c0_110_110 : Offers 100000 48000 56000 (0:Fin 8) 15594399 15722399 := single 100000 48000 56000 2616241 (0:Fin 8) pilot_prime_2616241 (by decide) (by decide) (by decide)
theorem c0_111_111 : Offers 100000 48000 56000 (0:Fin 8) 15720879 15848879 := single 100000 48000 56000 2638561 (0:Fin 8) pilot_prime_2638561 (by decide) (by decide) (by decide)
theorem c0_110_111 : Offers 100000 48000 56000 (0:Fin 8) 15594399 15848879 := join c0_110_110 c0_111_111 (by decide) (by decide) (by decide)
theorem c0_108_111 : Offers 100000 48000 56000 (0:Fin 8) 15340351 15848879 := join c0_108_109 c0_110_111 (by decide) (by decide) (by decide)
theorem c0_112_112 : Offers 100000 48000 56000 (0:Fin 8) 15846543 15974543 := single 100000 48000 56000 2660737 (0:Fin 8) pilot_prime_2660737 (by decide) (by decide) (by decide)
theorem c0_113_113 : Offers 100000 48000 56000 (0:Fin 8) 15973839 16101839 := single 100000 48000 56000 2683201 (0:Fin 8) pilot_prime_2683201 (by decide) (by decide) (by decide)
theorem c0_112_113 : Offers 100000 48000 56000 (0:Fin 8) 15846543 16101839 := join c0_112_112 c0_113_113 (by decide) (by decide) (by decide)
theorem c0_114_114 : Offers 100000 48000 56000 (0:Fin 8) 16101679 16229679 := single 100000 48000 56000 2705761 (0:Fin 8) pilot_prime_2705761 (by decide) (by decide) (by decide)
theorem c0_112_114 : Offers 100000 48000 56000 (0:Fin 8) 15846543 16229679 := join c0_112_113 c0_114_114 (by decide) (by decide) (by decide)
theorem c0_108_114 : Offers 100000 48000 56000 (0:Fin 8) 15340351 16229679 := join c0_108_111 c0_112_114 (by decide) (by decide) (by decide)
theorem c0_101_114 : Offers 100000 48000 56000 (0:Fin 8) 14450367 16229679 := join c0_101_107 c0_108_114 (by decide) (by decide) (by decide)
theorem c0_87_114 : Offers 100000 48000 56000 (0:Fin 8) 12674207 16229679 := join c0_87_100 c0_101_114 (by decide) (by decide) (by decide)
theorem c0_58_114 : Offers 100000 48000 56000 (0:Fin 8) 8991599 16229679 := join c0_58_86 c0_87_114 (by decide) (by decide) (by decide)
theorem c0_0_114 : Offers 100000 48000 56000 (0:Fin 8) 1619039 16229679 := join c0_0_57 c0_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150151 : Nat.Prime 150151 := prime_cert%
  [small {2; 3; 5; 7; 11; 13},
   pock (150151, 6, 2 * 3 * 5 ^ 2 * 7 * 11 * 13)]

theorem pilot_prime_172663 : Nat.Prime 172663 := prime_cert%
  [small {2; 3; 5; 7; 137},
   pock (4111, 12, 2 * 3 * 5 * 137),
   pock (172663, 3, 2 * 3 * 7 * 4111)]

theorem pilot_prime_195127 : Nat.Prime 195127 := prime_cert%
  [small {2; 3; 17; 1913},
   pock (195127, 3, 2 * 3 * 17 * 1913)]

theorem pilot_prime_217687 : Nat.Prime 217687 := prime_cert%
  [small {2; 3; 7; 71; 73},
   pock (217687, 3, 2 * 3 * 7 * 71 * 73)]

theorem pilot_prime_240151 : Nat.Prime 240151 := prime_cert%
  [small {2; 3; 5; 1601},
   pock (240151, 7, 2 * 3 * 5 ^ 2 * 1601)]

theorem pilot_prime_262567 : Nat.Prime 262567 := prime_cert%
  [small {2; 3; 29; 503},
   pock (262567, 5, 2 * 3 ^ 2 * 29 * 503)]

theorem pilot_prime_285079 : Nat.Prime 285079 := prime_cert%
  [small {2; 3; 2969},
   pock (5939, 2, 2 * 2969),
   pock (47513, 3, 2 ^ 3 * 5939),
   pock (285079, 3, 2 * 3 * 47513)]

theorem pilot_prime_307639 : Nat.Prime 307639 := prime_cert%
  [small {2; 3; 211},
   pock (307639, 3, 2 * 3 ^ 6 * 211)]

theorem pilot_prime_330199 : Nat.Prime 330199 := prime_cert%
  [small {2; 3; 11; 41; 61},
   pock (5003, 2, 2 * 41 * 61),
   pock (330199, 3, 2 * 3 * 11 * 5003)]

theorem pilot_prime_352711 : Nat.Prime 352711 := prime_cert%
  [small {2; 3; 5; 653},
   pock (3919, 3, 2 * 3 * 653),
   pock (352711, 6, 2 * 3 ^ 2 * 5 * 3919)]

theorem pilot_prime_375223 : Nat.Prime 375223 := prime_cert%
  [small {2; 3; 23; 2719},
   pock (375223, 3, 2 * 3 * 23 * 2719)]

theorem pilot_prime_397687 : Nat.Prime 397687 := prime_cert%
  [small {2; 3; 79; 839},
   pock (397687, 6, 2 * 3 * 79 * 839)]

theorem pilot_prime_420103 : Nat.Prime 420103 := prime_cert%
  [small {2; 3; 7; 1667},
   pock (23339, 2, 2 * 7 * 1667),
   pock (420103, 3, 2 * 3 ^ 2 * 23339)]

theorem pilot_prime_442327 : Nat.Prime 442327 := prime_cert%
  [small {2; 3; 5; 19; 97},
   pock (73721, 6, 2 ^ 3 * 5 * 19 * 97),
   pock (442327, 7, 2 * 3 * 73721)]

theorem pilot_prime_464647 : Nat.Prime 464647 := prime_cert%
  [small {2; 3; 7; 13; 23; 37},
   pock (464647, 5, 2 * 3 * 7 * 13 * 23 * 37)]

theorem pilot_prime_487111 : Nat.Prime 487111 := prime_cert%
  [small {2; 3; 5; 13; 1249},
   pock (487111, 3, 2 * 3 * 5 * 13 * 1249)]

theorem pilot_prime_509623 : Nat.Prime 509623 := prime_cert%
  [small {2; 3; 157; 541},
   pock (509623, 3, 2 * 3 * 157 * 541)]

theorem pilot_prime_532183 : Nat.Prime 532183 := prime_cert%
  [small {2; 3; 5; 7; 181},
   pock (12671, 14, 2 * 5 * 7 * 181),
   pock (532183, 3, 2 * 3 * 7 * 12671)]

theorem pilot_prime_554503 : Nat.Prime 554503 := prime_cert%
  [small {2; 3; 13; 1777},
   pock (7109, 2, 2 ^ 2 * 1777),
   pock (554503, 11, 2 * 3 * 13 * 7109)]

theorem pilot_prime_577063 : Nat.Prime 577063 := prime_cert%
  [small {2; 3; 13; 137},
   pock (32059, 2, 2 * 3 ^ 2 * 13 * 137),
   pock (577063, 5, 2 * 3 ^ 2 * 32059)]

theorem pilot_prime_599623 : Nat.Prime 599623 := prime_cert%
  [small {2; 3; 37; 73},
   pock (599623, 3, 2 * 3 * 37 ^ 2 * 73)]

theorem pilot_prime_621799 : Nat.Prime 621799 := prime_cert%
  [small {2; 3; 31; 557},
   pock (3343, 5, 2 * 3 * 557),
   pock (621799, 3, 2 * 3 * 31 * 3343)]

theorem pilot_prime_644359 : Nat.Prime 644359 := prime_cert%
  [small {2; 3; 11; 13; 751},
   pock (644359, 3, 2 * 3 * 11 * 13 * 751)]

theorem pilot_prime_666871 : Nat.Prime 666871 := prime_cert%
  [small {2; 3; 5; 463},
   pock (5557, 2, 2 ^ 2 * 3 * 463),
   pock (22229, 2, 2 ^ 2 * 5557),
   pock (666871, 3, 2 * 3 * 5 * 22229)]

theorem pilot_prime_689431 : Nat.Prime 689431 := prime_cert%
  [small {2; 3; 5; 7; 67},
   pock (689431, 7, 2 * 3 * 5 * 7 ^ 3 * 67)]

theorem pilot_prime_711847 : Nat.Prime 711847 := prime_cert%
  [small {2; 3; 71; 557},
   pock (711847, 5, 2 * 3 ^ 2 * 71 * 557)]

theorem pilot_prime_734263 : Nat.Prime 734263 := prime_cert%
  [small {2; 3; 53; 2309},
   pock (734263, 3, 2 * 3 * 53 * 2309)]

theorem pilot_prime_756727 : Nat.Prime 756727 := prime_cert%
  [small {2; 3; 29; 1087},
   pock (4349, 2, 2 ^ 2 * 1087),
   pock (756727, 3, 2 * 3 * 29 * 4349)]

theorem pilot_prime_779239 : Nat.Prime 779239 := prime_cert%
  [small {2; 3; 5; 13; 37},
   pock (43291, 3, 2 * 3 ^ 2 * 5 * 13 * 37),
   pock (779239, 3, 2 * 3 ^ 2 * 43291)]

theorem pilot_prime_801607 : Nat.Prime 801607 := prime_cert%
  [small {2; 3; 13; 43; 239},
   pock (801607, 7, 2 * 3 * 13 * 43 * 239)]

theorem pilot_prime_823831 : Nat.Prime 823831 := prime_cert%
  [small {2; 3; 5; 7; 37; 53},
   pock (3923, 2, 2 * 37 * 53),
   pock (823831, 3, 2 * 3 * 5 * 7 * 3923)]

theorem pilot_prime_846343 : Nat.Prime 846343 := prime_cert%
  [small {2; 3; 7; 2239},
   pock (846343, 3, 2 * 3 ^ 3 * 7 * 2239)]

theorem pilot_prime_868663 : Nat.Prime 868663 := prime_cert%
  [small {2; 3; 7; 383},
   pock (48259, 2, 2 * 3 ^ 2 * 7 * 383),
   pock (868663, 6, 2 * 3 ^ 2 * 48259)]

theorem pilot_prime_891223 : Nat.Prime 891223 := prime_cert%
  [small {2; 3; 2063},
   pock (148537, 10, 2 ^ 3 * 3 ^ 2 * 2063),
   pock (891223, 3, 2 * 3 * 148537)]

theorem pilot_prime_913687 : Nat.Prime 913687 := prime_cert%
  [small {2; 3; 197; 773},
   pock (913687, 3, 2 * 3 * 197 * 773)]

theorem pilot_prime_936151 : Nat.Prime 936151 := prime_cert%
  [small {2; 3; 5; 79},
   pock (936151, 6, 2 * 3 * 5 ^ 2 * 79 ^ 2)]

theorem pilot_prime_958519 : Nat.Prime 958519 := prime_cert%
  [small {2; 3; 11; 47; 103},
   pock (958519, 3, 2 * 3 ^ 2 * 11 * 47 * 103)]

theorem pilot_prime_980887 : Nat.Prime 980887 := prime_cert%
  [small {2; 3; 5; 61; 67},
   pock (163481, 3, 2 ^ 3 * 5 * 61 * 67),
   pock (980887, 3, 2 * 3 * 163481)]

theorem pilot_prime_1003351 : Nat.Prime 1003351 := prime_cert%
  [small {2; 3; 5; 11; 19},
   pock (6689, 3, 2 ^ 5 * 11 * 19),
   pock (1003351, 13, 2 * 3 * 5 ^ 2 * 6689)]

theorem pilot_prime_1025911 : Nat.Prime 1025911 := prime_cert%
  [small {2; 3; 5; 41; 139},
   pock (11399, 11, 2 * 41 * 139),
   pock (1025911, 6, 2 * 3 ^ 2 * 5 * 11399)]

theorem pilot_prime_1048423 : Nat.Prime 1048423 := prime_cert%
  [small {2; 3; 67; 163},
   pock (174737, 3, 2 ^ 4 * 67 * 163),
   pock (1048423, 5, 2 * 3 * 174737)]

theorem pilot_prime_1069927 : Nat.Prime 1069927 := prime_cert%
  [small {2; 3; 11; 13; 29; 43},
   pock (1069927, 3, 2 * 3 * 11 * 13 * 29 * 43)]

theorem pilot_prime_1092391 : Nat.Prime 1092391 := prime_cert%
  [small {2; 3; 5; 13; 2801},
   pock (1092391, 12, 2 * 3 * 5 * 13 * 2801)]

theorem pilot_prime_1114807 : Nat.Prime 1114807 := prime_cert%
  [small {2; 3; 7; 11; 19; 127},
   pock (1114807, 5, 2 * 3 * 7 * 11 * 19 * 127)]

theorem pilot_prime_1137271 : Nat.Prime 1137271 := prime_cert%
  [small {2; 3; 5; 167; 227},
   pock (1137271, 6, 2 * 3 * 5 * 167 * 227)]

theorem pilot_prime_1159447 : Nat.Prime 1159447 := prime_cert%
  [small {2; 3; 173; 1117},
   pock (1159447, 3, 2 * 3 * 173 * 1117)]

theorem pilot_prime_1182007 : Nat.Prime 1182007 := prime_cert%
  [small {2; 3; 7; 53; 59},
   pock (1182007, 3, 2 * 3 ^ 3 * 7 * 53 * 59)]

theorem pilot_prime_1204519 : Nat.Prime 1204519 := prime_cert%
  [small {2; 3; 7; 17; 241},
   pock (1204519, 6, 2 * 3 * 7 ^ 2 * 17 * 241)]

theorem pilot_prime_1226983 : Nat.Prime 1226983 := prime_cert%
  [small {2; 3; 19; 47; 229},
   pock (1226983, 3, 2 * 3 * 19 * 47 * 229)]

theorem pilot_prime_1249159 : Nat.Prime 1249159 := prime_cert%
  [small {2; 3; 61; 853},
   pock (3413, 2, 2 ^ 2 * 853),
   pock (1249159, 3, 2 * 3 * 61 * 3413)]

theorem pilot_prime_1271671 : Nat.Prime 1271671 := prime_cert%
  [small {2; 3; 5; 19; 23; 97},
   pock (1271671, 6, 2 * 3 * 5 * 19 * 23 * 97)]

theorem pilot_prime_1294231 : Nat.Prime 1294231 := prime_cert%
  [small {2; 3; 5; 7; 13; 79},
   pock (6163, 3, 2 * 3 * 13 * 79),
   pock (1294231, 3, 2 * 3 * 5 * 7 * 6163)]

theorem pilot_prime_1316743 : Nat.Prime 1316743 := prime_cert%
  [small {2; 3; 7; 107; 293},
   pock (1316743, 5, 2 * 3 * 7 * 107 * 293)]

theorem pilot_prime_1339207 : Nat.Prime 1339207 := prime_cert%
  [small {2; 3; 11; 103; 197},
   pock (1339207, 5, 2 * 3 * 11 * 103 * 197)]

theorem pilot_prime_1361431 : Nat.Prime 1361431 := prime_cert%
  [small {2; 3; 5; 7; 2161},
   pock (1361431, 3, 2 * 3 ^ 2 * 5 * 7 * 2161)]

theorem pilot_prime_1383799 : Nat.Prime 1383799 := prime_cert%
  [small {2; 3; 13; 113; 157},
   pock (1383799, 3, 2 * 3 * 13 * 113 * 157)]

theorem pilot_prime_1406311 : Nat.Prime 1406311 := prime_cert%
  [small {2; 3; 5; 7; 31},
   pock (11719, 6, 2 * 3 ^ 3 * 7 * 31),
   pock (46877, 2, 2 ^ 2 * 11719),
   pock (1406311, 6, 2 * 3 * 5 * 46877)]

theorem pilot_prime_1428631 : Nat.Prime 1428631 := prime_cert%
  [small {2; 3; 5; 7; 19; 179},
   pock (6803, 2, 2 * 19 * 179),
   pock (1428631, 14, 2 * 3 * 5 * 7 * 6803)]

theorem pilot_prime_1451143 : Nat.Prime 1451143 := prime_cert%
  [small {2; 3; 7; 11; 349},
   pock (1451143, 5, 2 * 3 ^ 3 * 7 * 11 * 349)]

theorem pilot_prime_1473607 : Nat.Prime 1473607 := prime_cert%
  [small {2; 3; 29; 941},
   pock (1473607, 3, 2 * 3 ^ 3 * 29 * 941)]

theorem pilot_prime_1496167 : Nat.Prime 1496167 := prime_cert%
  [small {2; 3; 7; 727},
   pock (1496167, 3, 2 * 3 * 7 ^ 3 * 727)]

theorem pilot_prime_1518679 : Nat.Prime 1518679 := prime_cert%
  [small {2; 3; 7; 17; 709},
   pock (1518679, 7, 2 * 3 ^ 2 * 7 * 17 * 709)]

theorem pilot_prime_1541191 : Nat.Prime 1541191 := prime_cert%
  [small {2; 3; 5; 7; 41; 179},
   pock (1541191, 13, 2 * 3 * 5 * 7 * 41 * 179)]

theorem pilot_prime_1563703 : Nat.Prime 1563703 := prime_cert%
  [small {2; 3; 7; 31; 1201},
   pock (1563703, 3, 2 * 3 * 7 * 31 * 1201)]

theorem pilot_prime_1586023 : Nat.Prime 1586023 := prime_cert%
  [small {2; 3; 7; 29; 31},
   pock (8527, 5, 2 * 3 * 7 ^ 2 * 29),
   pock (1586023, 3, 2 * 3 * 31 * 8527)]

theorem pilot_prime_1608583 : Nat.Prime 1608583 := prime_cert%
  [small {2; 3; 127; 2111},
   pock (1608583, 3, 2 * 3 * 127 * 2111)]

theorem pilot_prime_1631143 : Nat.Prime 1631143 := prime_cert%
  [small {2; 3; 11; 1373},
   pock (90619, 3, 2 * 3 * 11 * 1373),
   pock (1631143, 5, 2 * 3 ^ 2 * 90619)]

theorem pilot_prime_1653511 : Nat.Prime 1653511 := prime_cert%
  [small {2; 3; 5; 1531},
   pock (55117, 5, 2 ^ 2 * 3 ^ 2 * 1531),
   pock (1653511, 3, 2 * 3 * 5 * 55117)]

theorem pilot_prime_1676071 : Nat.Prime 1676071 := prime_cert%
  [small {2; 3; 5; 11; 1693},
   pock (1676071, 17, 2 * 3 ^ 2 * 5 * 11 * 1693)]

theorem pilot_prime_1698247 : Nat.Prime 1698247 := prime_cert%
  [small {2; 3; 11; 953},
   pock (1698247, 5, 2 * 3 ^ 4 * 11 * 953)]

theorem pilot_prime_1720711 : Nat.Prime 1720711 := prime_cert%
  [small {2; 3; 5; 59},
   pock (6373, 2, 2 ^ 2 * 3 ^ 3 * 59),
   pock (1720711, 3, 2 * 3 ^ 3 * 5 * 6373)]

theorem pilot_prime_1743271 : Nat.Prime 1743271 := prime_cert%
  [small {2; 3; 5; 73; 199},
   pock (58109, 2, 2 ^ 2 * 73 * 199),
   pock (1743271, 6, 2 * 3 * 5 * 58109)]

theorem pilot_prime_1765831 : Nat.Prime 1765831 := prime_cert%
  [small {2; 3; 5; 11; 107},
   pock (5351, 11, 2 * 5 ^ 2 * 107),
   pock (1765831, 3, 2 * 3 * 5 * 11 * 5351)]

theorem pilot_prime_1788151 : Nat.Prime 1788151 := prime_cert%
  [small {2; 3; 5; 7; 13; 131},
   pock (1788151, 6, 2 * 3 * 5 ^ 2 * 7 * 13 * 131)]

theorem pilot_prime_1810423 : Nat.Prime 1810423 := prime_cert%
  [small {2; 3; 23; 1093},
   pock (4373, 2, 2 ^ 2 * 1093),
   pock (1810423, 3, 2 * 3 ^ 2 * 23 * 4373)]

theorem pilot_prime_1832983 : Nat.Prime 1832983 := prime_cert%
  [small {2; 3; 7; 101},
   pock (4243, 2, 2 * 3 * 7 * 101),
   pock (305497, 5, 2 ^ 3 * 3 ^ 2 * 4243),
   pock (1832983, 3, 2 * 3 * 305497)]

theorem pilot_prime_1855303 : Nat.Prime 1855303 := prime_cert%
  [small {2; 3; 373; 829},
   pock (1855303, 3, 2 * 3 * 373 * 829)]

theorem pilot_prime_1877671 : Nat.Prime 1877671 := prime_cert%
  [small {2; 3; 5; 31; 673},
   pock (1877671, 6, 2 * 3 ^ 2 * 5 * 31 * 673)]

theorem pilot_prime_1900231 : Nat.Prime 1900231 := prime_cert%
  [small {2; 3; 5; 97; 653},
   pock (1900231, 14, 2 * 3 * 5 * 97 * 653)]

theorem pilot_prime_1922551 : Nat.Prime 1922551 := prime_cert%
  [small {2; 3; 5; 7; 1831},
   pock (1922551, 3, 2 * 3 * 5 ^ 2 * 7 * 1831)]

theorem pilot_prime_1944823 : Nat.Prime 1944823 := prime_cert%
  [small {2; 3; 11; 79; 373},
   pock (1944823, 3, 2 * 3 * 11 * 79 * 373)]

theorem pilot_prime_1967239 : Nat.Prime 1967239 := prime_cert%
  [small {2; 3; 7; 13; 1201},
   pock (1967239, 7, 2 * 3 ^ 2 * 7 * 13 * 1201)]

theorem pilot_prime_1988887 : Nat.Prime 1988887 := prime_cert%
  [small {2; 3; 211; 1571},
   pock (1988887, 5, 2 * 3 * 211 * 1571)]

theorem pilot_prime_2011111 : Nat.Prime 2011111 := prime_cert%
  [small {2; 3; 5; 43; 1559},
   pock (2011111, 7, 2 * 3 * 5 * 43 * 1559)]

theorem pilot_prime_2033527 : Nat.Prime 2033527 := prime_cert%
  [small {2; 3; 11; 2801},
   pock (2033527, 13, 2 * 3 * 11 ^ 2 * 2801)]

theorem pilot_prime_2055847 : Nat.Prime 2055847 := prime_cert%
  [small {2; 3; 11; 13; 599},
   pock (26357, 2, 2 ^ 2 * 11 * 599),
   pock (2055847, 10, 2 * 3 * 13 * 26357)]

theorem pilot_prime_2078311 : Nat.Prime 2078311 := prime_cert%
  [small {2; 3; 5; 13; 73},
   pock (2078311, 3, 2 * 3 * 5 * 13 * 73 ^ 2)]

theorem pilot_prime_2100727 : Nat.Prime 2100727 := prime_cert%
  [small {2; 3; 53; 367},
   pock (116707, 2, 2 * 3 * 53 * 367),
   pock (2100727, 3, 2 * 3 ^ 2 * 116707)]

theorem pilot_prime_2123239 : Nat.Prime 2123239 := prime_cert%
  [small {2; 3; 13; 163; 167},
   pock (2123239, 12, 2 * 3 * 13 * 163 * 167)]

theorem pilot_prime_2144743 : Nat.Prime 2144743 := prime_cert%
  [small {2; 3; 5; 7; 23; 37},
   pock (9661, 2, 2 ^ 2 * 3 * 5 * 7 * 23),
   pock (2144743, 3, 2 * 3 * 37 * 9661)]

theorem pilot_prime_2167111 : Nat.Prime 2167111 := prime_cert%
  [small {2; 3; 5; 11; 199},
   pock (2167111, 3, 2 * 3 ^ 2 * 5 * 11 ^ 2 * 199)]

theorem pilot_prime_2189287 : Nat.Prime 2189287 := prime_cert%
  [small {2; 3; 11; 691},
   pock (11057, 3, 2 ^ 4 * 691),
   pock (2189287, 5, 2 * 3 ^ 2 * 11 * 11057)]

theorem pilot_prime_2211367 : Nat.Prime 2211367 := prime_cert%
  [small {2; 3; 29; 71; 179},
   pock (2211367, 7, 2 * 3 * 29 * 71 * 179)]

theorem pilot_prime_2233927 : Nat.Prime 2233927 := prime_cert%
  [small {2; 3; 41; 1009},
   pock (2233927, 3, 2 * 3 ^ 3 * 41 * 1009)]

theorem pilot_prime_2256343 : Nat.Prime 2256343 := prime_cert%
  [small {2; 3; 11; 17; 2011},
   pock (2256343, 3, 2 * 3 * 11 * 17 * 2011)]

theorem pilot_prime_2278807 : Nat.Prime 2278807 := prime_cert%
  [small {2; 3; 149; 2549},
   pock (2278807, 3, 2 * 3 * 149 * 2549)]

theorem pilot_prime_2301319 : Nat.Prime 2301319 := prime_cert%
  [small {2; 3; 19; 2243},
   pock (2301319, 3, 2 * 3 ^ 3 * 19 * 2243)]

theorem pilot_prime_2323831 : Nat.Prime 2323831 := prime_cert%
  [small {2; 3; 5; 71; 1091},
   pock (2323831, 3, 2 * 3 * 5 * 71 * 1091)]

theorem pilot_prime_2346343 : Nat.Prime 2346343 := prime_cert%
  [small {2; 3; 509},
   pock (4073, 3, 2 ^ 3 * 509),
   pock (8147, 2, 2 * 4073),
   pock (391057, 11, 2 ^ 4 * 3 * 8147),
   pock (2346343, 3, 2 * 3 * 391057)]

theorem pilot_prime_2368759 : Nat.Prime 2368759 := prime_cert%
  [small {2; 3; 7; 1151},
   pock (2368759, 3, 2 * 3 * 7 ^ 3 * 1151)]

theorem pilot_prime_2391127 : Nat.Prime 2391127 := prime_cert%
  [small {2; 3; 23; 61; 71},
   pock (8663, 5, 2 * 61 * 71),
   pock (17327, 5, 2 * 8663),
   pock (2391127, 5, 2 * 3 * 23 * 17327)]

theorem pilot_prime_2413639 : Nat.Prime 2413639 := prime_cert%
  [small {2; 3; 47; 317},
   pock (2413639, 3, 2 * 3 ^ 4 * 47 * 317)]

theorem pilot_prime_2435911 : Nat.Prime 2435911 := prime_cert%
  [small {2; 3; 5; 53; 383},
   pock (81197, 2, 2 ^ 2 * 53 * 383),
   pock (2435911, 3, 2 * 3 * 5 * 81197)]

theorem pilot_prime_2458327 : Nat.Prime 2458327 := prime_cert%
  [small {2; 3; 13; 101},
   pock (7879, 3, 2 * 3 * 13 * 101),
   pock (31517, 2, 2 ^ 2 * 7879),
   pock (2458327, 3, 2 * 3 * 13 * 31517)]

theorem pilot_prime_2480743 : Nat.Prime 2480743 := prime_cert%
  [small {2; 3; 11; 17; 67},
   pock (2480743, 6, 2 * 3 ^ 2 * 11 ^ 2 * 17 * 67)]

theorem pilot_prime_2502583 : Nat.Prime 2502583 := prime_cert%
  [small {2; 3; 1931},
   pock (417097, 5, 2 ^ 3 * 3 ^ 3 * 1931),
   pock (2502583, 3, 2 * 3 * 417097)]

theorem pilot_prime_2524807 : Nat.Prime 2524807 := prime_cert%
  [small {2; 3; 17; 37; 223},
   pock (2524807, 3, 2 * 3 ^ 2 * 17 * 37 * 223)]

theorem pilot_prime_2547271 : Nat.Prime 2547271 := prime_cert%
  [small {2; 3; 5; 11; 31; 83},
   pock (2547271, 3, 2 * 3 ^ 2 * 5 * 11 * 31 * 83)]

theorem pilot_prime_2569543 : Nat.Prime 2569543 := prime_cert%
  [small {2; 3; 241; 1777},
   pock (2569543, 3, 2 * 3 * 241 * 1777)]

theorem pilot_prime_2592103 : Nat.Prime 2592103 := prime_cert%
  [small {2; 3; 41; 257},
   pock (2592103, 5, 2 * 3 * 41 ^ 2 * 257)]

theorem pilot_prime_2614567 : Nat.Prime 2614567 := prime_cert%
  [small {2; 3; 17; 89},
   pock (25633, 5, 2 ^ 5 * 3 ^ 2 * 89),
   pock (2614567, 3, 2 * 3 * 17 * 25633)]

theorem pilot_prime_2636983 : Nat.Prime 2636983 := prime_cert%
  [small {2; 3; 47; 1039},
   pock (2636983, 10, 2 * 3 ^ 3 * 47 * 1039)]

theorem pilot_prime_2659399 : Nat.Prime 2659399 := prime_cert%
  [small {2; 3; 7; 23; 2753},
   pock (2659399, 3, 2 * 3 * 7 * 23 * 2753)]

theorem pilot_prime_2681863 : Nat.Prime 2681863 := prime_cert%
  [small {2; 3; 29; 107},
   pock (3853, 2, 2 ^ 2 * 3 ^ 2 * 107),
   pock (15413, 2, 2 ^ 2 * 3853),
   pock (2681863, 5, 2 * 3 * 29 * 15413)]

theorem pilot_prime_2703607 : Nat.Prime 2703607 := prime_cert%
  [small {2; 3; 5; 751},
   pock (450601, 13, 2 ^ 3 * 3 * 5 ^ 2 * 751),
   pock (2703607, 6, 2 * 3 * 450601)]

theorem c1_0_0 : Offers 100000 48000 56000 (1:Fin 8) 1619889 1747889 := single 100000 48000 56000 150151 (1:Fin 8) pilot_prime_150151 (by decide) (by decide) (by decide)
theorem c1_1_1 : Offers 100000 48000 56000 (1:Fin 8) 1747457 1875457 := single 100000 48000 56000 172663 (1:Fin 8) pilot_prime_172663 (by decide) (by decide) (by decide)
theorem c1_0_1 : Offers 100000 48000 56000 (1:Fin 8) 1619889 1875457 := join c1_0_0 c1_1_1 (by decide) (by decide) (by decide)
theorem c1_2_2 : Offers 100000 48000 56000 (1:Fin 8) 1874753 2002753 := single 100000 48000 56000 195127 (1:Fin 8) pilot_prime_195127 (by decide) (by decide) (by decide)
theorem c1_3_3 : Offers 100000 48000 56000 (1:Fin 8) 2002593 2130593 := single 100000 48000 56000 217687 (1:Fin 8) pilot_prime_217687 (by decide) (by decide) (by decide)
theorem c1_2_3 : Offers 100000 48000 56000 (1:Fin 8) 1874753 2130593 := join c1_2_2 c1_3_3 (by decide) (by decide) (by decide)
theorem c1_0_3 : Offers 100000 48000 56000 (1:Fin 8) 1619889 2130593 := join c1_0_1 c1_2_3 (by decide) (by decide) (by decide)
theorem c1_4_4 : Offers 100000 48000 56000 (1:Fin 8) 2129889 2257889 := single 100000 48000 56000 240151 (1:Fin 8) pilot_prime_240151 (by decide) (by decide) (by decide)
theorem c1_5_5 : Offers 100000 48000 56000 (1:Fin 8) 2256913 2384913 := single 100000 48000 56000 262567 (1:Fin 8) pilot_prime_262567 (by decide) (by decide) (by decide)
theorem c1_4_5 : Offers 100000 48000 56000 (1:Fin 8) 2129889 2384913 := join c1_4_4 c1_5_5 (by decide) (by decide) (by decide)
theorem c1_6_6 : Offers 100000 48000 56000 (1:Fin 8) 2384481 2512481 := single 100000 48000 56000 285079 (1:Fin 8) pilot_prime_285079 (by decide) (by decide) (by decide)
theorem c1_7_7 : Offers 100000 48000 56000 (1:Fin 8) 2512321 2640321 := single 100000 48000 56000 307639 (1:Fin 8) pilot_prime_307639 (by decide) (by decide) (by decide)
theorem c1_6_7 : Offers 100000 48000 56000 (1:Fin 8) 2384481 2640321 := join c1_6_6 c1_7_7 (by decide) (by decide) (by decide)
theorem c1_4_7 : Offers 100000 48000 56000 (1:Fin 8) 2129889 2640321 := join c1_4_5 c1_6_7 (by decide) (by decide) (by decide)
theorem c1_0_7 : Offers 100000 48000 56000 (1:Fin 8) 1619889 2640321 := join c1_0_3 c1_4_7 (by decide) (by decide) (by decide)
theorem c1_8_8 : Offers 100000 48000 56000 (1:Fin 8) 2640161 2768161 := single 100000 48000 56000 330199 (1:Fin 8) pilot_prime_330199 (by decide) (by decide) (by decide)
theorem c1_9_9 : Offers 100000 48000 56000 (1:Fin 8) 2767729 2895729 := single 100000 48000 56000 352711 (1:Fin 8) pilot_prime_352711 (by decide) (by decide) (by decide)
theorem c1_8_9 : Offers 100000 48000 56000 (1:Fin 8) 2640161 2895729 := join c1_8_8 c1_9_9 (by decide) (by decide) (by decide)
theorem c1_10_10 : Offers 100000 48000 56000 (1:Fin 8) 2895297 3023297 := single 100000 48000 56000 375223 (1:Fin 8) pilot_prime_375223 (by decide) (by decide) (by decide)
theorem c1_11_11 : Offers 100000 48000 56000 (1:Fin 8) 3022593 3150593 := single 100000 48000 56000 397687 (1:Fin 8) pilot_prime_397687 (by decide) (by decide) (by decide)
theorem c1_10_11 : Offers 100000 48000 56000 (1:Fin 8) 2895297 3150593 := join c1_10_10 c1_11_11 (by decide) (by decide) (by decide)
theorem c1_8_11 : Offers 100000 48000 56000 (1:Fin 8) 2640161 3150593 := join c1_8_9 c1_10_11 (by decide) (by decide) (by decide)
theorem c1_12_12 : Offers 100000 48000 56000 (1:Fin 8) 3149617 3277617 := single 100000 48000 56000 420103 (1:Fin 8) pilot_prime_420103 (by decide) (by decide) (by decide)
theorem c1_13_13 : Offers 100000 48000 56000 (1:Fin 8) 3275553 3403553 := single 100000 48000 56000 442327 (1:Fin 8) pilot_prime_442327 (by decide) (by decide) (by decide)
theorem c1_12_13 : Offers 100000 48000 56000 (1:Fin 8) 3149617 3403553 := join c1_12_12 c1_13_13 (by decide) (by decide) (by decide)
theorem c1_14_14 : Offers 100000 48000 56000 (1:Fin 8) 3402033 3530033 := single 100000 48000 56000 464647 (1:Fin 8) pilot_prime_464647 (by decide) (by decide) (by decide)
theorem c1_12_14 : Offers 100000 48000 56000 (1:Fin 8) 3149617 3530033 := join c1_12_13 c1_14_14 (by decide) (by decide) (by decide)
theorem c1_8_14 : Offers 100000 48000 56000 (1:Fin 8) 2640161 3530033 := join c1_8_11 c1_12_14 (by decide) (by decide) (by decide)
theorem c1_0_14 : Offers 100000 48000 56000 (1:Fin 8) 1619889 3530033 := join c1_0_7 c1_8_14 (by decide) (by decide) (by decide)
theorem c1_15_15 : Offers 100000 48000 56000 (1:Fin 8) 3529329 3657329 := single 100000 48000 56000 487111 (1:Fin 8) pilot_prime_487111 (by decide) (by decide) (by decide)
theorem c1_16_16 : Offers 100000 48000 56000 (1:Fin 8) 3656897 3784897 := single 100000 48000 56000 509623 (1:Fin 8) pilot_prime_509623 (by decide) (by decide) (by decide)
theorem c1_15_16 : Offers 100000 48000 56000 (1:Fin 8) 3529329 3784897 := join c1_15_15 c1_16_16 (by decide) (by decide) (by decide)
theorem c1_17_17 : Offers 100000 48000 56000 (1:Fin 8) 3784737 3912737 := single 100000 48000 56000 532183 (1:Fin 8) pilot_prime_532183 (by decide) (by decide) (by decide)
theorem c1_18_18 : Offers 100000 48000 56000 (1:Fin 8) 3911217 4039217 := single 100000 48000 56000 554503 (1:Fin 8) pilot_prime_554503 (by decide) (by decide) (by decide)
theorem c1_17_18 : Offers 100000 48000 56000 (1:Fin 8) 3784737 4039217 := join c1_17_17 c1_18_18 (by decide) (by decide) (by decide)
theorem c1_15_18 : Offers 100000 48000 56000 (1:Fin 8) 3529329 4039217 := join c1_15_16 c1_17_18 (by decide) (by decide) (by decide)
theorem c1_19_19 : Offers 100000 48000 56000 (1:Fin 8) 4039057 4167057 := single 100000 48000 56000 577063 (1:Fin 8) pilot_prime_577063 (by decide) (by decide) (by decide)
theorem c1_20_20 : Offers 100000 48000 56000 (1:Fin 8) 4166897 4294897 := single 100000 48000 56000 599623 (1:Fin 8) pilot_prime_599623 (by decide) (by decide) (by decide)
theorem c1_19_20 : Offers 100000 48000 56000 (1:Fin 8) 4039057 4294897 := join c1_19_19 c1_20_20 (by decide) (by decide) (by decide)
theorem c1_21_21 : Offers 100000 48000 56000 (1:Fin 8) 4292561 4420561 := single 100000 48000 56000 621799 (1:Fin 8) pilot_prime_621799 (by decide) (by decide) (by decide)
theorem c1_19_21 : Offers 100000 48000 56000 (1:Fin 8) 4039057 4420561 := join c1_19_20 c1_21_21 (by decide) (by decide) (by decide)
theorem c1_15_21 : Offers 100000 48000 56000 (1:Fin 8) 3529329 4420561 := join c1_15_18 c1_19_21 (by decide) (by decide) (by decide)
theorem c1_22_22 : Offers 100000 48000 56000 (1:Fin 8) 4420401 4548401 := single 100000 48000 56000 644359 (1:Fin 8) pilot_prime_644359 (by decide) (by decide) (by decide)
theorem c1_23_23 : Offers 100000 48000 56000 (1:Fin 8) 4547969 4675969 := single 100000 48000 56000 666871 (1:Fin 8) pilot_prime_666871 (by decide) (by decide) (by decide)
theorem c1_22_23 : Offers 100000 48000 56000 (1:Fin 8) 4420401 4675969 := join c1_22_22 c1_23_23 (by decide) (by decide) (by decide)
theorem c1_24_24 : Offers 100000 48000 56000 (1:Fin 8) 4675809 4803809 := single 100000 48000 56000 689431 (1:Fin 8) pilot_prime_689431 (by decide) (by decide) (by decide)
theorem c1_25_25 : Offers 100000 48000 56000 (1:Fin 8) 4802833 4930833 := single 100000 48000 56000 711847 (1:Fin 8) pilot_prime_711847 (by decide) (by decide) (by decide)
theorem c1_24_25 : Offers 100000 48000 56000 (1:Fin 8) 4675809 4930833 := join c1_24_24 c1_25_25 (by decide) (by decide) (by decide)
theorem c1_22_25 : Offers 100000 48000 56000 (1:Fin 8) 4420401 4930833 := join c1_22_23 c1_24_25 (by decide) (by decide) (by decide)
theorem c1_26_26 : Offers 100000 48000 56000 (1:Fin 8) 4929857 5057857 := single 100000 48000 56000 734263 (1:Fin 8) pilot_prime_734263 (by decide) (by decide) (by decide)
theorem c1_27_27 : Offers 100000 48000 56000 (1:Fin 8) 5057153 5185153 := single 100000 48000 56000 756727 (1:Fin 8) pilot_prime_756727 (by decide) (by decide) (by decide)
theorem c1_26_27 : Offers 100000 48000 56000 (1:Fin 8) 4929857 5185153 := join c1_26_26 c1_27_27 (by decide) (by decide) (by decide)
theorem c1_28_28 : Offers 100000 48000 56000 (1:Fin 8) 5184721 5312721 := single 100000 48000 56000 779239 (1:Fin 8) pilot_prime_779239 (by decide) (by decide) (by decide)
theorem c1_26_28 : Offers 100000 48000 56000 (1:Fin 8) 4929857 5312721 := join c1_26_27 c1_28_28 (by decide) (by decide) (by decide)
theorem c1_22_28 : Offers 100000 48000 56000 (1:Fin 8) 4420401 5312721 := join c1_22_25 c1_26_28 (by decide) (by decide) (by decide)
theorem c1_15_28 : Offers 100000 48000 56000 (1:Fin 8) 3529329 5312721 := join c1_15_21 c1_22_28 (by decide) (by decide) (by decide)
theorem c1_0_28 : Offers 100000 48000 56000 (1:Fin 8) 1619889 5312721 := join c1_0_14 c1_15_28 (by decide) (by decide) (by decide)
theorem c1_29_29 : Offers 100000 48000 56000 (1:Fin 8) 5311473 5439473 := single 100000 48000 56000 801607 (1:Fin 8) pilot_prime_801607 (by decide) (by decide) (by decide)
theorem c1_30_30 : Offers 100000 48000 56000 (1:Fin 8) 5437409 5565409 := single 100000 48000 56000 823831 (1:Fin 8) pilot_prime_823831 (by decide) (by decide) (by decide)
theorem c1_29_30 : Offers 100000 48000 56000 (1:Fin 8) 5311473 5565409 := join c1_29_29 c1_30_30 (by decide) (by decide) (by decide)
theorem c1_31_31 : Offers 100000 48000 56000 (1:Fin 8) 5564977 5692977 := single 100000 48000 56000 846343 (1:Fin 8) pilot_prime_846343 (by decide) (by decide) (by decide)
theorem c1_32_32 : Offers 100000 48000 56000 (1:Fin 8) 5691457 5819457 := single 100000 48000 56000 868663 (1:Fin 8) pilot_prime_868663 (by decide) (by decide) (by decide)
theorem c1_31_32 : Offers 100000 48000 56000 (1:Fin 8) 5564977 5819457 := join c1_31_31 c1_32_32 (by decide) (by decide) (by decide)
theorem c1_29_32 : Offers 100000 48000 56000 (1:Fin 8) 5311473 5819457 := join c1_29_30 c1_31_32 (by decide) (by decide) (by decide)
theorem c1_33_33 : Offers 100000 48000 56000 (1:Fin 8) 5819297 5947297 := single 100000 48000 56000 891223 (1:Fin 8) pilot_prime_891223 (by decide) (by decide) (by decide)
theorem c1_34_34 : Offers 100000 48000 56000 (1:Fin 8) 5946593 6074593 := single 100000 48000 56000 913687 (1:Fin 8) pilot_prime_913687 (by decide) (by decide) (by decide)
theorem c1_33_34 : Offers 100000 48000 56000 (1:Fin 8) 5819297 6074593 := join c1_33_33 c1_34_34 (by decide) (by decide) (by decide)
theorem c1_35_35 : Offers 100000 48000 56000 (1:Fin 8) 6073889 6201889 := single 100000 48000 56000 936151 (1:Fin 8) pilot_prime_936151 (by decide) (by decide) (by decide)
theorem c1_36_36 : Offers 100000 48000 56000 (1:Fin 8) 6200641 6328641 := single 100000 48000 56000 958519 (1:Fin 8) pilot_prime_958519 (by decide) (by decide) (by decide)
theorem c1_35_36 : Offers 100000 48000 56000 (1:Fin 8) 6073889 6328641 := join c1_35_35 c1_36_36 (by decide) (by decide) (by decide)
theorem c1_33_36 : Offers 100000 48000 56000 (1:Fin 8) 5819297 6328641 := join c1_33_34 c1_35_36 (by decide) (by decide) (by decide)
theorem c1_29_36 : Offers 100000 48000 56000 (1:Fin 8) 5311473 6328641 := join c1_29_32 c1_33_36 (by decide) (by decide) (by decide)
theorem c1_37_37 : Offers 100000 48000 56000 (1:Fin 8) 6327393 6455393 := single 100000 48000 56000 980887 (1:Fin 8) pilot_prime_980887 (by decide) (by decide) (by decide)
theorem c1_38_38 : Offers 100000 48000 56000 (1:Fin 8) 6454689 6582689 := single 100000 48000 56000 1003351 (1:Fin 8) pilot_prime_1003351 (by decide) (by decide) (by decide)
theorem c1_37_38 : Offers 100000 48000 56000 (1:Fin 8) 6327393 6582689 := join c1_37_37 c1_38_38 (by decide) (by decide) (by decide)
theorem c1_39_39 : Offers 100000 48000 56000 (1:Fin 8) 6582529 6710529 := single 100000 48000 56000 1025911 (1:Fin 8) pilot_prime_1025911 (by decide) (by decide) (by decide)
theorem c1_40_40 : Offers 100000 48000 56000 (1:Fin 8) 6710097 6838097 := single 100000 48000 56000 1048423 (1:Fin 8) pilot_prime_1048423 (by decide) (by decide) (by decide)
theorem c1_39_40 : Offers 100000 48000 56000 (1:Fin 8) 6582529 6838097 := join c1_39_39 c1_40_40 (by decide) (by decide) (by decide)
theorem c1_37_40 : Offers 100000 48000 56000 (1:Fin 8) 6327393 6838097 := join c1_37_38 c1_39_40 (by decide) (by decide) (by decide)
theorem c1_41_41 : Offers 100000 48000 56000 (1:Fin 8) 6831953 6959953 := single 100000 48000 56000 1069927 (1:Fin 8) pilot_prime_1069927 (by decide) (by decide) (by decide)
theorem c1_42_42 : Offers 100000 48000 56000 (1:Fin 8) 6959249 7087249 := single 100000 48000 56000 1092391 (1:Fin 8) pilot_prime_1092391 (by decide) (by decide) (by decide)
theorem c1_41_42 : Offers 100000 48000 56000 (1:Fin 8) 6831953 7087249 := join c1_41_41 c1_42_42 (by decide) (by decide) (by decide)
theorem c1_43_43 : Offers 100000 48000 56000 (1:Fin 8) 7086273 7214273 := single 100000 48000 56000 1114807 (1:Fin 8) pilot_prime_1114807 (by decide) (by decide) (by decide)
theorem c1_41_43 : Offers 100000 48000 56000 (1:Fin 8) 6831953 7214273 := join c1_41_42 c1_43_43 (by decide) (by decide) (by decide)
theorem c1_37_43 : Offers 100000 48000 56000 (1:Fin 8) 6327393 7214273 := join c1_37_40 c1_41_43 (by decide) (by decide) (by decide)
theorem c1_29_43 : Offers 100000 48000 56000 (1:Fin 8) 5311473 7214273 := join c1_29_36 c1_37_43 (by decide) (by decide) (by decide)
theorem c1_44_44 : Offers 100000 48000 56000 (1:Fin 8) 7213569 7341569 := single 100000 48000 56000 1137271 (1:Fin 8) pilot_prime_1137271 (by decide) (by decide) (by decide)
theorem c1_45_45 : Offers 100000 48000 56000 (1:Fin 8) 7339233 7467233 := single 100000 48000 56000 1159447 (1:Fin 8) pilot_prime_1159447 (by decide) (by decide) (by decide)
theorem c1_44_45 : Offers 100000 48000 56000 (1:Fin 8) 7213569 7467233 := join c1_44_44 c1_45_45 (by decide) (by decide) (by decide)
theorem c1_46_46 : Offers 100000 48000 56000 (1:Fin 8) 7467073 7595073 := single 100000 48000 56000 1182007 (1:Fin 8) pilot_prime_1182007 (by decide) (by decide) (by decide)
theorem c1_47_47 : Offers 100000 48000 56000 (1:Fin 8) 7594641 7722641 := single 100000 48000 56000 1204519 (1:Fin 8) pilot_prime_1204519 (by decide) (by decide) (by decide)
theorem c1_46_47 : Offers 100000 48000 56000 (1:Fin 8) 7467073 7722641 := join c1_46_46 c1_47_47 (by decide) (by decide) (by decide)
theorem c1_44_47 : Offers 100000 48000 56000 (1:Fin 8) 7213569 7722641 := join c1_44_45 c1_46_47 (by decide) (by decide) (by decide)
theorem c1_48_48 : Offers 100000 48000 56000 (1:Fin 8) 7721937 7849937 := single 100000 48000 56000 1226983 (1:Fin 8) pilot_prime_1226983 (by decide) (by decide) (by decide)
theorem c1_49_49 : Offers 100000 48000 56000 (1:Fin 8) 7847601 7975601 := single 100000 48000 56000 1249159 (1:Fin 8) pilot_prime_1249159 (by decide) (by decide) (by decide)
theorem c1_48_49 : Offers 100000 48000 56000 (1:Fin 8) 7721937 7975601 := join c1_48_48 c1_49_49 (by decide) (by decide) (by decide)
theorem c1_50_50 : Offers 100000 48000 56000 (1:Fin 8) 7975169 8103169 := single 100000 48000 56000 1271671 (1:Fin 8) pilot_prime_1271671 (by decide) (by decide) (by decide)
theorem c1_48_50 : Offers 100000 48000 56000 (1:Fin 8) 7721937 8103169 := join c1_48_49 c1_50_50 (by decide) (by decide) (by decide)
theorem c1_44_50 : Offers 100000 48000 56000 (1:Fin 8) 7213569 8103169 := join c1_44_47 c1_48_50 (by decide) (by decide) (by decide)
theorem c1_51_51 : Offers 100000 48000 56000 (1:Fin 8) 8103009 8231009 := single 100000 48000 56000 1294231 (1:Fin 8) pilot_prime_1294231 (by decide) (by decide) (by decide)
theorem c1_52_52 : Offers 100000 48000 56000 (1:Fin 8) 8230577 8358577 := single 100000 48000 56000 1316743 (1:Fin 8) pilot_prime_1316743 (by decide) (by decide) (by decide)
theorem c1_51_52 : Offers 100000 48000 56000 (1:Fin 8) 8103009 8358577 := join c1_51_51 c1_52_52 (by decide) (by decide) (by decide)
theorem c1_53_53 : Offers 100000 48000 56000 (1:Fin 8) 8357873 8485873 := single 100000 48000 56000 1339207 (1:Fin 8) pilot_prime_1339207 (by decide) (by decide) (by decide)
theorem c1_54_54 : Offers 100000 48000 56000 (1:Fin 8) 8483809 8611809 := single 100000 48000 56000 1361431 (1:Fin 8) pilot_prime_1361431 (by decide) (by decide) (by decide)
theorem c1_53_54 : Offers 100000 48000 56000 (1:Fin 8) 8357873 8611809 := join c1_53_53 c1_54_54 (by decide) (by decide) (by decide)
theorem c1_51_54 : Offers 100000 48000 56000 (1:Fin 8) 8103009 8611809 := join c1_51_52 c1_53_54 (by decide) (by decide) (by decide)
theorem c1_55_55 : Offers 100000 48000 56000 (1:Fin 8) 8610561 8738561 := single 100000 48000 56000 1383799 (1:Fin 8) pilot_prime_1383799 (by decide) (by decide) (by decide)
theorem c1_56_56 : Offers 100000 48000 56000 (1:Fin 8) 8738129 8866129 := single 100000 48000 56000 1406311 (1:Fin 8) pilot_prime_1406311 (by decide) (by decide) (by decide)
theorem c1_55_56 : Offers 100000 48000 56000 (1:Fin 8) 8610561 8866129 := join c1_55_55 c1_56_56 (by decide) (by decide) (by decide)
theorem c1_57_57 : Offers 100000 48000 56000 (1:Fin 8) 8864609 8992609 := single 100000 48000 56000 1428631 (1:Fin 8) pilot_prime_1428631 (by decide) (by decide) (by decide)
theorem c1_55_57 : Offers 100000 48000 56000 (1:Fin 8) 8610561 8992609 := join c1_55_56 c1_57_57 (by decide) (by decide) (by decide)
theorem c1_51_57 : Offers 100000 48000 56000 (1:Fin 8) 8103009 8992609 := join c1_51_54 c1_55_57 (by decide) (by decide) (by decide)
theorem c1_44_57 : Offers 100000 48000 56000 (1:Fin 8) 7213569 8992609 := join c1_44_50 c1_51_57 (by decide) (by decide) (by decide)
theorem c1_29_57 : Offers 100000 48000 56000 (1:Fin 8) 5311473 8992609 := join c1_29_43 c1_44_57 (by decide) (by decide) (by decide)
theorem c1_0_57 : Offers 100000 48000 56000 (1:Fin 8) 1619889 8992609 := join c1_0_28 c1_29_57 (by decide) (by decide) (by decide)
theorem c1_58_58 : Offers 100000 48000 56000 (1:Fin 8) 8992177 9120177 := single 100000 48000 56000 1451143 (1:Fin 8) pilot_prime_1451143 (by decide) (by decide) (by decide)
theorem c1_59_59 : Offers 100000 48000 56000 (1:Fin 8) 9119473 9247473 := single 100000 48000 56000 1473607 (1:Fin 8) pilot_prime_1473607 (by decide) (by decide) (by decide)
theorem c1_58_59 : Offers 100000 48000 56000 (1:Fin 8) 8992177 9247473 := join c1_58_58 c1_59_59 (by decide) (by decide) (by decide)
theorem c1_60_60 : Offers 100000 48000 56000 (1:Fin 8) 9247313 9375313 := single 100000 48000 56000 1496167 (1:Fin 8) pilot_prime_1496167 (by decide) (by decide) (by decide)
theorem c1_61_61 : Offers 100000 48000 56000 (1:Fin 8) 9374881 9502881 := single 100000 48000 56000 1518679 (1:Fin 8) pilot_prime_1518679 (by decide) (by decide) (by decide)
theorem c1_60_61 : Offers 100000 48000 56000 (1:Fin 8) 9247313 9502881 := join c1_60_60 c1_61_61 (by decide) (by decide) (by decide)
theorem c1_58_61 : Offers 100000 48000 56000 (1:Fin 8) 8992177 9502881 := join c1_58_59 c1_60_61 (by decide) (by decide) (by decide)
theorem c1_62_62 : Offers 100000 48000 56000 (1:Fin 8) 9502449 9630449 := single 100000 48000 56000 1541191 (1:Fin 8) pilot_prime_1541191 (by decide) (by decide) (by decide)
theorem c1_63_63 : Offers 100000 48000 56000 (1:Fin 8) 9630017 9758017 := single 100000 48000 56000 1563703 (1:Fin 8) pilot_prime_1563703 (by decide) (by decide) (by decide)
theorem c1_62_63 : Offers 100000 48000 56000 (1:Fin 8) 9502449 9758017 := join c1_62_62 c1_63_63 (by decide) (by decide) (by decide)
theorem c1_64_64 : Offers 100000 48000 56000 (1:Fin 8) 9756497 9884497 := single 100000 48000 56000 1586023 (1:Fin 8) pilot_prime_1586023 (by decide) (by decide) (by decide)
theorem c1_65_65 : Offers 100000 48000 56000 (1:Fin 8) 9884337 10012337 := single 100000 48000 56000 1608583 (1:Fin 8) pilot_prime_1608583 (by decide) (by decide) (by decide)
theorem c1_64_65 : Offers 100000 48000 56000 (1:Fin 8) 9756497 10012337 := join c1_64_64 c1_65_65 (by decide) (by decide) (by decide)
theorem c1_62_65 : Offers 100000 48000 56000 (1:Fin 8) 9502449 10012337 := join c1_62_63 c1_64_65 (by decide) (by decide) (by decide)
theorem c1_58_65 : Offers 100000 48000 56000 (1:Fin 8) 8992177 10012337 := join c1_58_61 c1_62_65 (by decide) (by decide) (by decide)
theorem c1_66_66 : Offers 100000 48000 56000 (1:Fin 8) 10012177 10140177 := single 100000 48000 56000 1631143 (1:Fin 8) pilot_prime_1631143 (by decide) (by decide) (by decide)
theorem c1_67_67 : Offers 100000 48000 56000 (1:Fin 8) 10138929 10266929 := single 100000 48000 56000 1653511 (1:Fin 8) pilot_prime_1653511 (by decide) (by decide) (by decide)
theorem c1_66_67 : Offers 100000 48000 56000 (1:Fin 8) 10012177 10266929 := join c1_66_66 c1_67_67 (by decide) (by decide) (by decide)
theorem c1_68_68 : Offers 100000 48000 56000 (1:Fin 8) 10266769 10394769 := single 100000 48000 56000 1676071 (1:Fin 8) pilot_prime_1676071 (by decide) (by decide) (by decide)
theorem c1_69_69 : Offers 100000 48000 56000 (1:Fin 8) 10392433 10520433 := single 100000 48000 56000 1698247 (1:Fin 8) pilot_prime_1698247 (by decide) (by decide) (by decide)
theorem c1_68_69 : Offers 100000 48000 56000 (1:Fin 8) 10266769 10520433 := join c1_68_68 c1_69_69 (by decide) (by decide) (by decide)
theorem c1_66_69 : Offers 100000 48000 56000 (1:Fin 8) 10012177 10520433 := join c1_66_67 c1_68_69 (by decide) (by decide) (by decide)
theorem c1_70_70 : Offers 100000 48000 56000 (1:Fin 8) 10519729 10647729 := single 100000 48000 56000 1720711 (1:Fin 8) pilot_prime_1720711 (by decide) (by decide) (by decide)
theorem c1_71_71 : Offers 100000 48000 56000 (1:Fin 8) 10647569 10775569 := single 100000 48000 56000 1743271 (1:Fin 8) pilot_prime_1743271 (by decide) (by decide) (by decide)
theorem c1_70_71 : Offers 100000 48000 56000 (1:Fin 8) 10519729 10775569 := join c1_70_70 c1_71_71 (by decide) (by decide) (by decide)
theorem c1_72_72 : Offers 100000 48000 56000 (1:Fin 8) 10775409 10903409 := single 100000 48000 56000 1765831 (1:Fin 8) pilot_prime_1765831 (by decide) (by decide) (by decide)
theorem c1_70_72 : Offers 100000 48000 56000 (1:Fin 8) 10519729 10903409 := join c1_70_71 c1_72_72 (by decide) (by decide) (by decide)
theorem c1_66_72 : Offers 100000 48000 56000 (1:Fin 8) 10012177 10903409 := join c1_66_69 c1_70_72 (by decide) (by decide) (by decide)
theorem c1_58_72 : Offers 100000 48000 56000 (1:Fin 8) 8992177 10903409 := join c1_58_65 c1_66_72 (by decide) (by decide) (by decide)
theorem c1_73_73 : Offers 100000 48000 56000 (1:Fin 8) 10901889 11029889 := single 100000 48000 56000 1788151 (1:Fin 8) pilot_prime_1788151 (by decide) (by decide) (by decide)
theorem c1_74_74 : Offers 100000 48000 56000 (1:Fin 8) 11028097 11156097 := single 100000 48000 56000 1810423 (1:Fin 8) pilot_prime_1810423 (by decide) (by decide) (by decide)
theorem c1_73_74 : Offers 100000 48000 56000 (1:Fin 8) 10901889 11156097 := join c1_73_73 c1_74_74 (by decide) (by decide) (by decide)
theorem c1_75_75 : Offers 100000 48000 56000 (1:Fin 8) 11155937 11283937 := single 100000 48000 56000 1832983 (1:Fin 8) pilot_prime_1832983 (by decide) (by decide) (by decide)
theorem c1_76_76 : Offers 100000 48000 56000 (1:Fin 8) 11282417 11410417 := single 100000 48000 56000 1855303 (1:Fin 8) pilot_prime_1855303 (by decide) (by decide) (by decide)
theorem c1_75_76 : Offers 100000 48000 56000 (1:Fin 8) 11155937 11410417 := join c1_75_75 c1_76_76 (by decide) (by decide) (by decide)
theorem c1_73_76 : Offers 100000 48000 56000 (1:Fin 8) 10901889 11410417 := join c1_73_74 c1_75_76 (by decide) (by decide) (by decide)
theorem c1_77_77 : Offers 100000 48000 56000 (1:Fin 8) 11409169 11537169 := single 100000 48000 56000 1877671 (1:Fin 8) pilot_prime_1877671 (by decide) (by decide) (by decide)
theorem c1_78_78 : Offers 100000 48000 56000 (1:Fin 8) 11537009 11665009 := single 100000 48000 56000 1900231 (1:Fin 8) pilot_prime_1900231 (by decide) (by decide) (by decide)
theorem c1_77_78 : Offers 100000 48000 56000 (1:Fin 8) 11409169 11665009 := join c1_77_77 c1_78_78 (by decide) (by decide) (by decide)
theorem c1_79_79 : Offers 100000 48000 56000 (1:Fin 8) 11663489 11791489 := single 100000 48000 56000 1922551 (1:Fin 8) pilot_prime_1922551 (by decide) (by decide) (by decide)
theorem c1_77_79 : Offers 100000 48000 56000 (1:Fin 8) 11409169 11791489 := join c1_77_78 c1_79_79 (by decide) (by decide) (by decide)
theorem c1_73_79 : Offers 100000 48000 56000 (1:Fin 8) 10901889 11791489 := join c1_73_76 c1_77_79 (by decide) (by decide) (by decide)
theorem c1_80_80 : Offers 100000 48000 56000 (1:Fin 8) 11789697 11917697 := single 100000 48000 56000 1944823 (1:Fin 8) pilot_prime_1944823 (by decide) (by decide) (by decide)
theorem c1_81_81 : Offers 100000 48000 56000 (1:Fin 8) 11916721 12044721 := single 100000 48000 56000 1967239 (1:Fin 8) pilot_prime_1967239 (by decide) (by decide) (by decide)
theorem c1_80_81 : Offers 100000 48000 56000 (1:Fin 8) 11789697 12044721 := join c1_80_80 c1_81_81 (by decide) (by decide) (by decide)
theorem c1_82_82 : Offers 100000 48000 56000 (1:Fin 8) 12039393 12167393 := single 100000 48000 56000 1988887 (1:Fin 8) pilot_prime_1988887 (by decide) (by decide) (by decide)
theorem c1_83_83 : Offers 100000 48000 56000 (1:Fin 8) 12165329 12293329 := single 100000 48000 56000 2011111 (1:Fin 8) pilot_prime_2011111 (by decide) (by decide) (by decide)
theorem c1_82_83 : Offers 100000 48000 56000 (1:Fin 8) 12039393 12293329 := join c1_82_82 c1_83_83 (by decide) (by decide) (by decide)
theorem c1_80_83 : Offers 100000 48000 56000 (1:Fin 8) 11789697 12293329 := join c1_80_81 c1_82_83 (by decide) (by decide) (by decide)
theorem c1_84_84 : Offers 100000 48000 56000 (1:Fin 8) 12292353 12420353 := single 100000 48000 56000 2033527 (1:Fin 8) pilot_prime_2033527 (by decide) (by decide) (by decide)
theorem c1_85_85 : Offers 100000 48000 56000 (1:Fin 8) 12418833 12546833 := single 100000 48000 56000 2055847 (1:Fin 8) pilot_prime_2055847 (by decide) (by decide) (by decide)
theorem c1_84_85 : Offers 100000 48000 56000 (1:Fin 8) 12292353 12546833 := join c1_84_84 c1_85_85 (by decide) (by decide) (by decide)
theorem c1_86_86 : Offers 100000 48000 56000 (1:Fin 8) 12546129 12674129 := single 100000 48000 56000 2078311 (1:Fin 8) pilot_prime_2078311 (by decide) (by decide) (by decide)
theorem c1_84_86 : Offers 100000 48000 56000 (1:Fin 8) 12292353 12674129 := join c1_84_85 c1_86_86 (by decide) (by decide) (by decide)
theorem c1_80_86 : Offers 100000 48000 56000 (1:Fin 8) 11789697 12674129 := join c1_80_83 c1_84_86 (by decide) (by decide) (by decide)
theorem c1_73_86 : Offers 100000 48000 56000 (1:Fin 8) 10901889 12674129 := join c1_73_79 c1_80_86 (by decide) (by decide) (by decide)
theorem c1_58_86 : Offers 100000 48000 56000 (1:Fin 8) 8992177 12674129 := join c1_58_72 c1_73_86 (by decide) (by decide) (by decide)
theorem c1_87_87 : Offers 100000 48000 56000 (1:Fin 8) 12673153 12801153 := single 100000 48000 56000 2100727 (1:Fin 8) pilot_prime_2100727 (by decide) (by decide) (by decide)
theorem c1_88_88 : Offers 100000 48000 56000 (1:Fin 8) 12800721 12928721 := single 100000 48000 56000 2123239 (1:Fin 8) pilot_prime_2123239 (by decide) (by decide) (by decide)
theorem c1_87_88 : Offers 100000 48000 56000 (1:Fin 8) 12673153 12928721 := join c1_87_87 c1_88_88 (by decide) (by decide) (by decide)
theorem c1_89_89 : Offers 100000 48000 56000 (1:Fin 8) 12922577 13050577 := single 100000 48000 56000 2144743 (1:Fin 8) pilot_prime_2144743 (by decide) (by decide) (by decide)
theorem c1_90_90 : Offers 100000 48000 56000 (1:Fin 8) 13049329 13177329 := single 100000 48000 56000 2167111 (1:Fin 8) pilot_prime_2167111 (by decide) (by decide) (by decide)
theorem c1_89_90 : Offers 100000 48000 56000 (1:Fin 8) 12922577 13177329 := join c1_89_89 c1_90_90 (by decide) (by decide) (by decide)
theorem c1_87_90 : Offers 100000 48000 56000 (1:Fin 8) 12673153 13177329 := join c1_87_88 c1_89_90 (by decide) (by decide) (by decide)
theorem c1_91_91 : Offers 100000 48000 56000 (1:Fin 8) 13174993 13302993 := single 100000 48000 56000 2189287 (1:Fin 8) pilot_prime_2189287 (by decide) (by decide) (by decide)
theorem c1_92_92 : Offers 100000 48000 56000 (1:Fin 8) 13300113 13428113 := single 100000 48000 56000 2211367 (1:Fin 8) pilot_prime_2211367 (by decide) (by decide) (by decide)
theorem c1_91_92 : Offers 100000 48000 56000 (1:Fin 8) 13174993 13428113 := join c1_91_91 c1_92_92 (by decide) (by decide) (by decide)
theorem c1_93_93 : Offers 100000 48000 56000 (1:Fin 8) 13427953 13555953 := single 100000 48000 56000 2233927 (1:Fin 8) pilot_prime_2233927 (by decide) (by decide) (by decide)
theorem c1_91_93 : Offers 100000 48000 56000 (1:Fin 8) 13174993 13555953 := join c1_91_92 c1_93_93 (by decide) (by decide) (by decide)
theorem c1_87_93 : Offers 100000 48000 56000 (1:Fin 8) 12673153 13555953 := join c1_87_90 c1_91_93 (by decide) (by decide) (by decide)
theorem c1_94_94 : Offers 100000 48000 56000 (1:Fin 8) 13554977 13682977 := single 100000 48000 56000 2256343 (1:Fin 8) pilot_prime_2256343 (by decide) (by decide) (by decide)
theorem c1_95_95 : Offers 100000 48000 56000 (1:Fin 8) 13682273 13810273 := single 100000 48000 56000 2278807 (1:Fin 8) pilot_prime_2278807 (by decide) (by decide) (by decide)
theorem c1_94_95 : Offers 100000 48000 56000 (1:Fin 8) 13554977 13810273 := join c1_94_94 c1_95_95 (by decide) (by decide) (by decide)
theorem c1_96_96 : Offers 100000 48000 56000 (1:Fin 8) 13809841 13937841 := single 100000 48000 56000 2301319 (1:Fin 8) pilot_prime_2301319 (by decide) (by decide) (by decide)
theorem c1_97_97 : Offers 100000 48000 56000 (1:Fin 8) 13937409 14065409 := single 100000 48000 56000 2323831 (1:Fin 8) pilot_prime_2323831 (by decide) (by decide) (by decide)
theorem c1_96_97 : Offers 100000 48000 56000 (1:Fin 8) 13809841 14065409 := join c1_96_96 c1_97_97 (by decide) (by decide) (by decide)
theorem c1_94_97 : Offers 100000 48000 56000 (1:Fin 8) 13554977 14065409 := join c1_94_95 c1_96_97 (by decide) (by decide) (by decide)
theorem c1_98_98 : Offers 100000 48000 56000 (1:Fin 8) 14064977 14192977 := single 100000 48000 56000 2346343 (1:Fin 8) pilot_prime_2346343 (by decide) (by decide) (by decide)
theorem c1_99_99 : Offers 100000 48000 56000 (1:Fin 8) 14192001 14320001 := single 100000 48000 56000 2368759 (1:Fin 8) pilot_prime_2368759 (by decide) (by decide) (by decide)
theorem c1_98_99 : Offers 100000 48000 56000 (1:Fin 8) 14064977 14320001 := join c1_98_98 c1_99_99 (by decide) (by decide) (by decide)
theorem c1_100_100 : Offers 100000 48000 56000 (1:Fin 8) 14318753 14446753 := single 100000 48000 56000 2391127 (1:Fin 8) pilot_prime_2391127 (by decide) (by decide) (by decide)
theorem c1_98_100 : Offers 100000 48000 56000 (1:Fin 8) 14064977 14446753 := join c1_98_99 c1_100_100 (by decide) (by decide) (by decide)
theorem c1_94_100 : Offers 100000 48000 56000 (1:Fin 8) 13554977 14446753 := join c1_94_97 c1_98_100 (by decide) (by decide) (by decide)
theorem c1_87_100 : Offers 100000 48000 56000 (1:Fin 8) 12673153 14446753 := join c1_87_93 c1_94_100 (by decide) (by decide) (by decide)
theorem c1_101_101 : Offers 100000 48000 56000 (1:Fin 8) 14446321 14574321 := single 100000 48000 56000 2413639 (1:Fin 8) pilot_prime_2413639 (by decide) (by decide) (by decide)
theorem c1_102_102 : Offers 100000 48000 56000 (1:Fin 8) 14572529 14700529 := single 100000 48000 56000 2435911 (1:Fin 8) pilot_prime_2435911 (by decide) (by decide) (by decide)
theorem c1_101_102 : Offers 100000 48000 56000 (1:Fin 8) 14446321 14700529 := join c1_101_101 c1_102_102 (by decide) (by decide) (by decide)
theorem c1_103_103 : Offers 100000 48000 56000 (1:Fin 8) 14699553 14827553 := single 100000 48000 56000 2458327 (1:Fin 8) pilot_prime_2458327 (by decide) (by decide) (by decide)
theorem c1_104_104 : Offers 100000 48000 56000 (1:Fin 8) 14826577 14954577 := single 100000 48000 56000 2480743 (1:Fin 8) pilot_prime_2480743 (by decide) (by decide) (by decide)
theorem c1_103_104 : Offers 100000 48000 56000 (1:Fin 8) 14699553 14954577 := join c1_103_103 c1_104_104 (by decide) (by decide) (by decide)
theorem c1_101_104 : Offers 100000 48000 56000 (1:Fin 8) 14446321 14954577 := join c1_101_102 c1_103_104 (by decide) (by decide) (by decide)
theorem c1_105_105 : Offers 100000 48000 56000 (1:Fin 8) 14950337 15078337 := single 100000 48000 56000 2502583 (1:Fin 8) pilot_prime_2502583 (by decide) (by decide) (by decide)
theorem c1_106_106 : Offers 100000 48000 56000 (1:Fin 8) 15076273 15204273 := single 100000 48000 56000 2524807 (1:Fin 8) pilot_prime_2524807 (by decide) (by decide) (by decide)
theorem c1_105_106 : Offers 100000 48000 56000 (1:Fin 8) 14950337 15204273 := join c1_105_105 c1_106_106 (by decide) (by decide) (by decide)
theorem c1_107_107 : Offers 100000 48000 56000 (1:Fin 8) 15203569 15331569 := single 100000 48000 56000 2547271 (1:Fin 8) pilot_prime_2547271 (by decide) (by decide) (by decide)
theorem c1_105_107 : Offers 100000 48000 56000 (1:Fin 8) 14950337 15331569 := join c1_105_106 c1_107_107 (by decide) (by decide) (by decide)
theorem c1_101_107 : Offers 100000 48000 56000 (1:Fin 8) 14446321 15331569 := join c1_101_104 c1_105_107 (by decide) (by decide) (by decide)
theorem c1_108_108 : Offers 100000 48000 56000 (1:Fin 8) 15329777 15457777 := single 100000 48000 56000 2569543 (1:Fin 8) pilot_prime_2569543 (by decide) (by decide) (by decide)
theorem c1_109_109 : Offers 100000 48000 56000 (1:Fin 8) 15457617 15585617 := single 100000 48000 56000 2592103 (1:Fin 8) pilot_prime_2592103 (by decide) (by decide) (by decide)
theorem c1_108_109 : Offers 100000 48000 56000 (1:Fin 8) 15329777 15585617 := join c1_108_108 c1_109_109 (by decide) (by decide) (by decide)
theorem c1_110_110 : Offers 100000 48000 56000 (1:Fin 8) 15584913 15712913 := single 100000 48000 56000 2614567 (1:Fin 8) pilot_prime_2614567 (by decide) (by decide) (by decide)
theorem c1_111_111 : Offers 100000 48000 56000 (1:Fin 8) 15711937 15839937 := single 100000 48000 56000 2636983 (1:Fin 8) pilot_prime_2636983 (by decide) (by decide) (by decide)
theorem c1_110_111 : Offers 100000 48000 56000 (1:Fin 8) 15584913 15839937 := join c1_110_110 c1_111_111 (by decide) (by decide) (by decide)
theorem c1_108_111 : Offers 100000 48000 56000 (1:Fin 8) 15329777 15839937 := join c1_108_109 c1_110_111 (by decide) (by decide) (by decide)
theorem c1_112_112 : Offers 100000 48000 56000 (1:Fin 8) 15838961 15966961 := single 100000 48000 56000 2659399 (1:Fin 8) pilot_prime_2659399 (by decide) (by decide) (by decide)
theorem c1_113_113 : Offers 100000 48000 56000 (1:Fin 8) 15966257 16094257 := single 100000 48000 56000 2681863 (1:Fin 8) pilot_prime_2681863 (by decide) (by decide) (by decide)
theorem c1_112_113 : Offers 100000 48000 56000 (1:Fin 8) 15838961 16094257 := join c1_112_112 c1_113_113 (by decide) (by decide) (by decide)
theorem c1_114_114 : Offers 100000 48000 56000 (1:Fin 8) 16089473 16217473 := single 100000 48000 56000 2703607 (1:Fin 8) pilot_prime_2703607 (by decide) (by decide) (by decide)
theorem c1_112_114 : Offers 100000 48000 56000 (1:Fin 8) 15838961 16217473 := join c1_112_113 c1_114_114 (by decide) (by decide) (by decide)
theorem c1_108_114 : Offers 100000 48000 56000 (1:Fin 8) 15329777 16217473 := join c1_108_111 c1_112_114 (by decide) (by decide) (by decide)
theorem c1_101_114 : Offers 100000 48000 56000 (1:Fin 8) 14446321 16217473 := join c1_101_107 c1_108_114 (by decide) (by decide) (by decide)
theorem c1_87_114 : Offers 100000 48000 56000 (1:Fin 8) 12673153 16217473 := join c1_87_100 c1_101_114 (by decide) (by decide) (by decide)
theorem c1_58_114 : Offers 100000 48000 56000 (1:Fin 8) 8992177 16217473 := join c1_58_86 c1_87_114 (by decide) (by decide) (by decide)
theorem c1_0_114 : Offers 100000 48000 56000 (1:Fin 8) 1619889 16217473 := join c1_0_57 c1_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150061 : Nat.Prime 150061 := prime_cert%
  [small {2; 3; 5; 41; 61},
   pock (150061, 6, 2 ^ 2 * 3 * 5 * 41 * 61)]

theorem pilot_prime_172573 : Nat.Prime 172573 := prime_cert%
  [small {2; 3; 73; 197},
   pock (172573, 5, 2 ^ 2 * 3 * 73 * 197)]

theorem pilot_prime_194989 : Nat.Prime 194989 := prime_cert%
  [small {2; 3; 677},
   pock (16249, 17, 2 ^ 3 * 3 * 677),
   pock (194989, 2, 2 ^ 2 * 3 * 16249)]

theorem pilot_prime_217309 : Nat.Prime 217309 := prime_cert%
  [small {2; 3; 7; 13; 199},
   pock (217309, 14, 2 ^ 2 * 3 * 7 * 13 * 199)]

theorem pilot_prime_239389 : Nat.Prime 239389 := prime_cert%
  [small {2; 3; 277},
   pock (4987, 2, 2 * 3 ^ 2 * 277),
   pock (19949, 2, 2 ^ 2 * 4987),
   pock (239389, 2, 2 ^ 2 * 3 * 19949)]

theorem pilot_prime_261757 : Nat.Prime 261757 := prime_cert%
  [small {2; 3; 11; 661},
   pock (261757, 5, 2 ^ 2 * 3 ^ 2 * 11 * 661)]

theorem pilot_prime_284269 : Nat.Prime 284269 := prime_cert%
  [small {2; 3; 7; 47},
   pock (23689, 11, 2 ^ 3 * 3 ^ 2 * 7 * 47),
   pock (284269, 2, 2 ^ 2 * 3 * 23689)]

theorem pilot_prime_306829 : Nat.Prime 306829 := prime_cert%
  [small {2; 3; 947},
   pock (306829, 10, 2 ^ 2 * 3 ^ 4 * 947)]

theorem pilot_prime_329293 : Nat.Prime 329293 := prime_cert%
  [small {2; 3; 127},
   pock (3049, 11, 2 ^ 3 * 3 * 127),
   pock (329293, 5, 2 ^ 2 * 3 ^ 3 * 3049)]

theorem pilot_prime_351661 : Nat.Prime 351661 := prime_cert%
  [small {2; 3; 5; 293},
   pock (5861, 3, 2 ^ 2 * 5 * 293),
   pock (351661, 2, 2 ^ 2 * 3 * 5 * 5861)]

theorem pilot_prime_374173 : Nat.Prime 374173 := prime_cert%
  [small {2; 3; 5; 1559},
   pock (31181, 2, 2 ^ 2 * 5 * 1559),
   pock (374173, 2, 2 ^ 2 * 3 * 31181)]

theorem pilot_prime_396733 : Nat.Prime 396733 := prime_cert%
  [small {2; 3; 7; 787},
   pock (4723, 2, 2 * 3 * 787),
   pock (396733, 2, 2 ^ 2 * 3 * 7 * 4723)]

theorem pilot_prime_419053 : Nat.Prime 419053 := prime_cert%
  [small {2; 3; 47; 743},
   pock (419053, 2, 2 ^ 2 * 3 * 47 * 743)]

theorem pilot_prime_441613 : Nat.Prime 441613 := prime_cert%
  [small {2; 3; 29; 47},
   pock (441613, 2, 2 ^ 2 * 3 ^ 4 * 29 * 47)]

theorem pilot_prime_464173 : Nat.Prime 464173 := prime_cert%
  [small {2; 3; 47; 823},
   pock (464173, 5, 2 ^ 2 * 3 * 47 * 823)]

theorem pilot_prime_486637 : Nat.Prime 486637 := prime_cert%
  [small {2; 3; 107; 379},
   pock (486637, 2, 2 ^ 2 * 3 * 107 * 379)]

theorem pilot_prime_509149 : Nat.Prime 509149 := prime_cert%
  [small {2; 3; 2357},
   pock (14143, 3, 2 * 3 * 2357),
   pock (509149, 2, 2 ^ 2 * 3 ^ 2 * 14143)]

theorem pilot_prime_531613 : Nat.Prime 531613 := prime_cert%
  [small {2; 3; 23; 107},
   pock (14767, 3, 2 * 3 * 23 * 107),
   pock (531613, 2, 2 ^ 2 * 3 ^ 2 * 14767)]

theorem pilot_prime_554077 : Nat.Prime 554077 := prime_cert%
  [small {2; 3; 5; 19},
   pock (15391, 12, 2 * 3 ^ 4 * 5 * 19),
   pock (554077, 2, 2 ^ 2 * 3 ^ 2 * 15391)]

theorem pilot_prime_576637 : Nat.Prime 576637 := prime_cert%
  [small {2; 3; 29; 1657},
   pock (576637, 5, 2 ^ 2 * 3 * 29 * 1657)]

theorem pilot_prime_599149 : Nat.Prime 599149 := prime_cert%
  [small {2; 3; 11; 17; 89},
   pock (599149, 2, 2 ^ 2 * 3 ^ 2 * 11 * 17 * 89)]

theorem pilot_prime_621133 : Nat.Prime 621133 := prime_cert%
  [small {2; 3; 191; 271},
   pock (621133, 5, 2 ^ 2 * 3 * 191 * 271)]

theorem pilot_prime_643693 : Nat.Prime 643693 := prime_cert%
  [small {2; 3; 7; 79; 97},
   pock (643693, 5, 2 ^ 2 * 3 * 7 * 79 * 97)]

theorem pilot_prime_666109 : Nat.Prime 666109 := prime_cert%
  [small {2; 3; 11; 29},
   pock (18503, 5, 2 * 11 * 29 ^ 2),
   pock (666109, 2, 2 ^ 2 * 3 ^ 2 * 18503)]

theorem pilot_prime_688669 : Nat.Prime 688669 := prime_cert%
  [small {2; 3; 797},
   pock (14347, 3, 2 * 3 ^ 2 * 797),
   pock (57389, 2, 2 ^ 2 * 14347),
   pock (688669, 6, 2 ^ 2 * 3 * 57389)]

theorem pilot_prime_711181 : Nat.Prime 711181 := prime_cert%
  [small {2; 3; 5; 439},
   pock (711181, 2, 2 ^ 2 * 3 ^ 4 * 5 * 439)]

theorem pilot_prime_733741 : Nat.Prime 733741 := prime_cert%
  [small {2; 3; 5; 7; 1747},
   pock (733741, 2, 2 ^ 2 * 3 * 5 * 7 * 1747)]

theorem pilot_prime_756253 : Nat.Prime 756253 := prime_cert%
  [small {2; 3; 5; 7},
   pock (3001, 14, 2 ^ 3 * 3 * 5 ^ 3),
   pock (756253, 6, 2 ^ 2 * 3 ^ 2 * 7 * 3001)]

theorem pilot_prime_778717 : Nat.Prime 778717 := prime_cert%
  [small {2; 3; 97; 223},
   pock (778717, 2, 2 ^ 2 * 3 ^ 2 * 97 * 223)]

theorem pilot_prime_801277 : Nat.Prime 801277 := prime_cert%
  [small {2; 3; 7; 19; 251},
   pock (9539, 2, 2 * 19 * 251),
   pock (801277, 2, 2 ^ 2 * 3 * 7 * 9539)]

theorem pilot_prime_823789 : Nat.Prime 823789 := prime_cert%
  [small {2; 3; 7; 467},
   pock (823789, 10, 2 ^ 2 * 3 ^ 2 * 7 ^ 2 * 467)]

theorem pilot_prime_846061 : Nat.Prime 846061 := prime_cert%
  [small {2; 3; 5; 59; 239},
   pock (846061, 2, 2 ^ 2 * 3 * 5 * 59 * 239)]

theorem pilot_prime_868381 : Nat.Prime 868381 := prime_cert%
  [small {2; 3; 5; 41; 353},
   pock (868381, 2, 2 ^ 2 * 3 * 5 * 41 * 353)]

theorem pilot_prime_890941 : Nat.Prime 890941 := prime_cert%
  [small {2; 3; 5; 31; 479},
   pock (890941, 6, 2 ^ 2 * 3 * 5 * 31 * 479)]

theorem pilot_prime_913309 : Nat.Prime 913309 := prime_cert%
  [small {2; 3; 11; 17; 37},
   pock (913309, 22, 2 ^ 2 * 3 * 11 ^ 2 * 17 * 37)]

theorem pilot_prime_935677 : Nat.Prime 935677 := prime_cert%
  [small {2; 3; 7; 47; 79},
   pock (935677, 2, 2 ^ 2 * 3 ^ 2 * 7 * 47 * 79)]

theorem pilot_prime_958141 : Nat.Prime 958141 := prime_cert%
  [small {2; 3; 5; 887},
   pock (5323, 5, 2 * 3 * 887),
   pock (958141, 2, 2 ^ 2 * 3 ^ 2 * 5 * 5323)]

theorem pilot_prime_980557 : Nat.Prime 980557 := prime_cert%
  [small {2; 3; 41; 1993},
   pock (980557, 2, 2 ^ 2 * 3 * 41 * 1993)]

theorem pilot_prime_1002973 : Nat.Prime 1002973 := prime_cert%
  [small {2; 3; 19; 53; 83},
   pock (1002973, 5, 2 ^ 2 * 3 * 19 * 53 * 83)]

theorem pilot_prime_1025197 : Nat.Prime 1025197 := prime_cert%
  [small {2; 3; 37; 2309},
   pock (1025197, 6, 2 ^ 2 * 3 * 37 * 2309)]

theorem pilot_prime_1047469 : Nat.Prime 1047469 := prime_cert%
  [small {2; 3; 41; 2129},
   pock (1047469, 2, 2 ^ 2 * 3 * 41 * 2129)]

theorem pilot_prime_1069933 : Nat.Prime 1069933 := prime_cert%
  [small {2; 3; 163; 547},
   pock (1069933, 2, 2 ^ 2 * 3 * 163 * 547)]

theorem pilot_prime_1092493 : Nat.Prime 1092493 := prime_cert%
  [small {2; 3; 79},
   pock (3793, 5, 2 ^ 4 * 3 * 79),
   pock (15173, 2, 2 ^ 2 * 3793),
   pock (30347, 2, 2 * 15173),
   pock (1092493, 5, 2 ^ 2 * 3 ^ 2 * 30347)]

theorem pilot_prime_1114909 : Nat.Prime 1114909 := prime_cert%
  [small {2; 3; 53; 1753},
   pock (1114909, 2, 2 ^ 2 * 3 * 53 * 1753)]

theorem pilot_prime_1137229 : Nat.Prime 1137229 := prime_cert%
  [small {2; 3; 97; 977},
   pock (1137229, 2, 2 ^ 2 * 3 * 97 * 977)]

theorem pilot_prime_1159789 : Nat.Prime 1159789 := prime_cert%
  [small {2; 3; 7; 13; 59},
   pock (13807, 5, 2 * 3 ^ 2 * 13 * 59),
   pock (1159789, 6, 2 ^ 2 * 3 * 7 * 13807)]

theorem pilot_prime_1182253 : Nat.Prime 1182253 := prime_cert%
  [small {2; 3; 83; 1187},
   pock (1182253, 5, 2 ^ 2 * 3 * 83 * 1187)]

theorem pilot_prime_1204813 : Nat.Prime 1204813 := prime_cert%
  [small {2; 3; 7; 683},
   pock (1204813, 5, 2 ^ 2 * 3 ^ 2 * 7 ^ 2 * 683)]

theorem pilot_prime_1227277 : Nat.Prime 1227277 := prime_cert%
  [small {2; 3; 73; 467},
   pock (1227277, 5, 2 ^ 2 * 3 ^ 2 * 73 * 467)]

theorem pilot_prime_1249837 : Nat.Prime 1249837 := prime_cert%
  [small {2; 3; 7; 43; 173},
   pock (14879, 7, 2 * 43 * 173),
   pock (1249837, 2, 2 ^ 2 * 3 * 7 * 14879)]

theorem pilot_prime_1272253 : Nat.Prime 1272253 := prime_cert%
  [small {2; 3; 97; 1093},
   pock (1272253, 2, 2 ^ 2 * 3 * 97 * 1093)]

theorem pilot_prime_1294621 : Nat.Prime 1294621 := prime_cert%
  [small {2; 3; 5; 29; 31},
   pock (21577, 5, 2 ^ 3 * 3 * 29 * 31),
   pock (1294621, 2, 2 ^ 2 * 3 * 5 * 21577)]

theorem pilot_prime_1316989 : Nat.Prime 1316989 := prime_cert%
  [small {2; 3; 7; 13; 67},
   pock (36583, 7, 2 * 3 * 7 * 13 * 67),
   pock (1316989, 2, 2 ^ 2 * 3 ^ 2 * 36583)]

theorem pilot_prime_1339357 : Nat.Prime 1339357 := prime_cert%
  [small {2; 3; 239; 467},
   pock (1339357, 2, 2 ^ 2 * 3 * 239 * 467)]

theorem pilot_prime_1361677 : Nat.Prime 1361677 := prime_cert%
  [small {2; 3; 53; 2141},
   pock (1361677, 2, 2 ^ 2 * 3 * 53 * 2141)]

theorem pilot_prime_1384237 : Nat.Prime 1384237 := prime_cert%
  [small {2; 3; 7; 1831},
   pock (1384237, 2, 2 ^ 2 * 3 ^ 3 * 7 * 1831)]

theorem pilot_prime_1406701 : Nat.Prime 1406701 := prime_cert%
  [small {2; 3; 5; 521},
   pock (1406701, 2, 2 ^ 2 * 3 ^ 3 * 5 ^ 2 * 521)]

theorem pilot_prime_1429261 : Nat.Prime 1429261 := prime_cert%
  [small {2; 3; 5; 7; 41; 83},
   pock (1429261, 6, 2 ^ 2 * 3 * 5 * 7 * 41 * 83)]

theorem pilot_prime_1451677 : Nat.Prime 1451677 := prime_cert%
  [small {2; 3; 19; 1061},
   pock (6367, 3, 2 * 3 * 1061),
   pock (1451677, 5, 2 ^ 2 * 3 * 19 * 6367)]

theorem pilot_prime_1474141 : Nat.Prime 1474141 := prime_cert%
  [small {2; 3; 5; 79; 311},
   pock (1474141, 2, 2 ^ 2 * 3 * 5 * 79 * 311)]

theorem pilot_prime_1495597 : Nat.Prime 1495597 := prime_cert%
  [small {2; 3; 577},
   pock (124633, 5, 2 ^ 3 * 3 ^ 3 * 577),
   pock (1495597, 2, 2 ^ 2 * 3 * 124633)]

theorem pilot_prime_1518109 : Nat.Prime 1518109 := prime_cert%
  [small {2; 3; 73; 1733},
   pock (1518109, 2, 2 ^ 2 * 3 * 73 * 1733)]

theorem pilot_prime_1540621 : Nat.Prime 1540621 := prime_cert%
  [small {2; 3; 5; 317},
   pock (1540621, 2, 2 ^ 2 * 3 ^ 5 * 5 * 317)]

theorem pilot_prime_1562653 : Nat.Prime 1562653 := prime_cert%
  [small {2; 3; 7; 13; 53},
   pock (1562653, 14, 2 ^ 2 * 3 ^ 4 * 7 * 13 * 53)]

theorem pilot_prime_1585021 : Nat.Prime 1585021 := prime_cert%
  [small {2; 3; 5; 13; 127},
   pock (26417, 3, 2 ^ 4 * 13 * 127),
   pock (1585021, 6, 2 ^ 2 * 3 * 5 * 26417)]

theorem pilot_prime_1607293 : Nat.Prime 1607293 := prime_cert%
  [small {2; 3; 7; 1063},
   pock (44647, 5, 2 * 3 * 7 * 1063),
   pock (1607293, 5, 2 ^ 2 * 3 ^ 2 * 44647)]

theorem pilot_prime_1629853 : Nat.Prime 1629853 := prime_cert%
  [small {2; 3; 7; 89; 109},
   pock (19403, 2, 2 * 89 * 109),
   pock (1629853, 2, 2 ^ 2 * 3 * 7 * 19403)]

theorem pilot_prime_1652317 : Nat.Prime 1652317 := prime_cert%
  [small {2; 3; 19; 1811},
   pock (3623, 5, 2 * 1811),
   pock (7247, 5, 2 * 3623),
   pock (1652317, 2, 2 ^ 2 * 3 * 19 * 7247)]

theorem pilot_prime_1674733 : Nat.Prime 1674733 := prime_cert%
  [small {2; 3; 67; 2083},
   pock (1674733, 13, 2 ^ 2 * 3 * 67 * 2083)]

theorem pilot_prime_1697197 : Nat.Prime 1697197 := prime_cert%
  [small {2; 3; 23; 29; 53},
   pock (4877, 2, 2 ^ 2 * 23 * 53),
   pock (1697197, 2, 2 ^ 2 * 3 * 29 * 4877)]

theorem pilot_prime_1719517 : Nat.Prime 1719517 := prime_cert%
  [small {2; 3; 7; 17; 43},
   pock (8429, 2, 2 ^ 2 * 7 ^ 2 * 43),
   pock (1719517, 6, 2 ^ 2 * 3 * 17 * 8429)]

theorem pilot_prime_1742077 : Nat.Prime 1742077 := prime_cert%
  [small {2; 3; 7; 31; 223},
   pock (1742077, 5, 2 ^ 2 * 3 ^ 2 * 7 * 31 * 223)]

theorem pilot_prime_1764589 : Nat.Prime 1764589 := prime_cert%
  [small {2; 3; 5; 7},
   pock (3001, 14, 2 ^ 3 * 3 * 5 ^ 3),
   pock (1764589, 2, 2 ^ 2 * 3 * 7 ^ 2 * 3001)]

theorem pilot_prime_1787101 : Nat.Prime 1787101 := prime_cert%
  [small {2; 3; 5; 7; 23; 37},
   pock (1787101, 11, 2 ^ 2 * 3 * 5 ^ 2 * 7 * 23 * 37)]

theorem pilot_prime_1809517 : Nat.Prime 1809517 := prime_cert%
  [small {2; 3; 101; 1493},
   pock (1809517, 2, 2 ^ 2 * 3 * 101 * 1493)]

theorem pilot_prime_1832029 : Nat.Prime 1832029 := prime_cert%
  [small {2; 3; 11; 257},
   pock (13879, 6, 2 * 3 ^ 3 * 257),
   pock (1832029, 2, 2 ^ 2 * 3 * 11 * 13879)]

theorem pilot_prime_1854157 : Nat.Prime 1854157 := prime_cert%
  [small {2; 3; 17; 61; 149},
   pock (1854157, 6, 2 ^ 2 * 3 * 17 * 61 * 149)]

theorem pilot_prime_1876717 : Nat.Prime 1876717 := prime_cert%
  [small {2; 3; 181},
   pock (17377, 7, 2 ^ 5 * 3 * 181),
   pock (1876717, 6, 2 ^ 2 * 3 ^ 3 * 17377)]

theorem pilot_prime_1898893 : Nat.Prime 1898893 := prime_cert%
  [small {2; 3; 59; 149},
   pock (52747, 3, 2 * 3 * 59 * 149),
   pock (1898893, 5, 2 ^ 2 * 3 ^ 2 * 52747)]

theorem pilot_prime_1921069 : Nat.Prime 1921069 := prime_cert%
  [small {2; 3; 17; 43; 73},
   pock (1921069, 2, 2 ^ 2 * 3 ^ 2 * 17 * 43 * 73)]

theorem pilot_prime_1943629 : Nat.Prime 1943629 := prime_cert%
  [small {2; 3; 53; 191},
   pock (161969, 3, 2 ^ 4 * 53 * 191),
   pock (1943629, 10, 2 ^ 2 * 3 * 161969)]

theorem pilot_prime_1966189 : Nat.Prime 1966189 := prime_cert%
  [small {2; 3; 7; 89; 263},
   pock (1966189, 2, 2 ^ 2 * 3 * 7 * 89 * 263)]

theorem pilot_prime_1988653 : Nat.Prime 1988653 := prime_cert%
  [small {2; 3; 5; 1381},
   pock (165721, 14, 2 ^ 3 * 3 * 5 * 1381),
   pock (1988653, 5, 2 ^ 2 * 3 * 165721)]

theorem pilot_prime_2011069 : Nat.Prime 2011069 := prime_cert%
  [small {2; 3; 2069},
   pock (2011069, 2, 2 ^ 2 * 3 ^ 5 * 2069)]

theorem pilot_prime_2033533 : Nat.Prime 2033533 := prime_cert%
  [small {2; 3; 19; 991},
   pock (2033533, 5, 2 ^ 2 * 3 ^ 3 * 19 * 991)]

theorem pilot_prime_2055853 : Nat.Prime 2055853 := prime_cert%
  [small {2; 3; 7; 2039},
   pock (4079, 11, 2 * 2039),
   pock (57107, 2, 2 * 7 * 4079),
   pock (2055853, 2, 2 ^ 2 * 3 ^ 2 * 57107)]

theorem pilot_prime_2078317 : Nat.Prime 2078317 := prime_cert%
  [small {2; 3; 5; 23; 251},
   pock (57731, 2, 2 * 5 * 23 * 251),
   pock (2078317, 2, 2 ^ 2 * 3 ^ 2 * 57731)]

theorem pilot_prime_2100781 : Nat.Prime 2100781 := prime_cert%
  [small {2; 3; 5; 11; 1061},
   pock (2100781, 14, 2 ^ 2 * 3 ^ 2 * 5 * 11 * 1061)]

theorem pilot_prime_2123053 : Nat.Prime 2123053 := prime_cert%
  [small {2; 3; 5; 11; 67},
   pock (4423, 3, 2 * 3 * 11 * 67),
   pock (176921, 6, 2 ^ 3 * 5 * 4423),
   pock (2123053, 2, 2 ^ 2 * 3 * 176921)]

theorem pilot_prime_2145469 : Nat.Prime 2145469 := prime_cert%
  [small {2; 3; 13; 17; 809},
   pock (2145469, 2, 2 ^ 2 * 3 * 13 * 17 * 809)]

theorem pilot_prime_2168029 : Nat.Prime 2168029 := prime_cert%
  [small {2; 3; 13; 193},
   pock (10037, 2, 2 ^ 2 * 13 * 193),
   pock (60223, 3, 2 * 3 * 10037),
   pock (2168029, 2, 2 ^ 2 * 3 ^ 2 * 60223)]

theorem pilot_prime_2190541 : Nat.Prime 2190541 := prime_cert%
  [small {2; 3; 5; 7; 11; 79},
   pock (3319, 6, 2 * 3 * 7 * 79),
   pock (2190541, 2, 2 ^ 2 * 3 * 5 * 11 * 3319)]

theorem pilot_prime_2213053 : Nat.Prime 2213053 := prime_cert%
  [small {2; 3; 223; 827},
   pock (2213053, 5, 2 ^ 2 * 3 * 223 * 827)]

theorem pilot_prime_2235469 : Nat.Prime 2235469 := prime_cert%
  [small {2; 3; 311; 599},
   pock (2235469, 7, 2 ^ 2 * 3 * 311 * 599)]

theorem pilot_prime_2258029 : Nat.Prime 2258029 := prime_cert%
  [small {2; 3; 11; 2851},
   pock (62723, 2, 2 * 11 * 2851),
   pock (2258029, 6, 2 ^ 2 * 3 ^ 2 * 62723)]

theorem pilot_prime_2280253 : Nat.Prime 2280253 := prime_cert%
  [small {2; 3; 13; 47; 311},
   pock (2280253, 7, 2 ^ 2 * 3 * 13 * 47 * 311)]

theorem pilot_prime_2302717 : Nat.Prime 2302717 := prime_cert%
  [small {2; 3; 13; 29; 509},
   pock (2302717, 2, 2 ^ 2 * 3 * 13 * 29 * 509)]

theorem pilot_prime_2325181 : Nat.Prime 2325181 := prime_cert%
  [small {2; 3; 5; 11; 13; 271},
   pock (2325181, 6, 2 ^ 2 * 3 * 5 * 11 * 13 * 271)]

theorem pilot_prime_2347693 : Nat.Prime 2347693 := prime_cert%
  [small {2; 3; 5; 31; 631},
   pock (6311, 7, 2 * 5 * 631),
   pock (2347693, 2, 2 ^ 2 * 3 * 31 * 6311)]

theorem pilot_prime_2370253 : Nat.Prime 2370253 := prime_cert%
  [small {2; 3; 5; 823},
   pock (197521, 23, 2 ^ 4 * 3 * 5 * 823),
   pock (2370253, 5, 2 ^ 2 * 3 * 197521)]

theorem pilot_prime_2392717 : Nat.Prime 2392717 := prime_cert%
  [small {2; 3; 17; 37; 317},
   pock (2392717, 5, 2 ^ 2 * 3 * 17 * 37 * 317)]

theorem pilot_prime_2414989 : Nat.Prime 2414989 := prime_cert%
  [small {2; 3; 59; 379},
   pock (2414989, 2, 2 ^ 2 * 3 ^ 3 * 59 * 379)]

theorem pilot_prime_2437213 : Nat.Prime 2437213 := prime_cert%
  [small {2; 3; 83; 2447},
   pock (2437213, 2, 2 ^ 2 * 3 * 83 * 2447)]

theorem pilot_prime_2459773 : Nat.Prime 2459773 := prime_cert%
  [small {2; 3; 7; 43; 227},
   pock (2459773, 2, 2 ^ 2 * 3 ^ 2 * 7 * 43 * 227)]

theorem pilot_prime_2482237 : Nat.Prime 2482237 := prime_cert%
  [small {2; 3; 19; 191},
   pock (2482237, 5, 2 ^ 2 * 3 ^ 2 * 19 ^ 2 * 191)]

theorem pilot_prime_2504413 : Nat.Prime 2504413 := prime_cert%
  [small {2; 3; 11; 17; 31},
   pock (23189, 2, 2 ^ 2 * 11 * 17 * 31),
   pock (2504413, 2, 2 ^ 2 * 3 ^ 3 * 23189)]

theorem pilot_prime_2526781 : Nat.Prime 2526781 := prime_cert%
  [small {2; 3; 5; 23; 1831},
   pock (2526781, 30, 2 ^ 2 * 3 * 5 * 23 * 1831)]

theorem pilot_prime_2549293 : Nat.Prime 2549293 := prime_cert%
  [small {2; 3; 109; 1949},
   pock (2549293, 2, 2 ^ 2 * 3 * 109 * 1949)]

theorem pilot_prime_2571757 : Nat.Prime 2571757 := prime_cert%
  [small {2; 3; 11; 17; 191},
   pock (19483, 2, 2 * 3 * 17 * 191),
   pock (2571757, 2, 2 ^ 2 * 3 * 11 * 19483)]

theorem pilot_prime_2594077 : Nat.Prime 2594077 := prime_cert%
  [small {2; 3; 11; 17},
   pock (216173, 2, 2 ^ 2 * 11 * 17 ^ 3),
   pock (2594077, 2, 2 ^ 2 * 3 * 216173)]

theorem pilot_prime_2616637 : Nat.Prime 2616637 := prime_cert%
  [small {2; 3; 11; 43; 461},
   pock (2616637, 14, 2 ^ 2 * 3 * 11 * 43 * 461)]

theorem pilot_prime_2639149 : Nat.Prime 2639149 := prime_cert%
  [small {2; 3; 17; 761},
   pock (2639149, 6, 2 ^ 2 * 3 * 17 ^ 2 * 761)]

theorem pilot_prime_2661661 : Nat.Prime 2661661 := prime_cert%
  [small {2; 3; 5; 31; 53},
   pock (2661661, 2, 2 ^ 2 * 3 ^ 4 * 5 * 31 * 53)]

theorem pilot_prime_2683981 : Nat.Prime 2683981 := prime_cert%
  [small {2; 3; 5; 13; 31; 37},
   pock (2683981, 7, 2 ^ 2 * 3 ^ 2 * 5 * 13 * 31 * 37)]

theorem pilot_prime_2706061 : Nat.Prime 2706061 := prime_cert%
  [small {2; 3; 5; 7; 17; 379},
   pock (2706061, 13, 2 ^ 2 * 3 * 5 * 7 * 17 * 379)]

theorem c2_0_0 : Offers 100000 48000 56000 (2:Fin 8) 1619379 1747379 := single 100000 48000 56000 150061 (2:Fin 8) pilot_prime_150061 (by decide) (by decide) (by decide)
theorem c2_1_1 : Offers 100000 48000 56000 (2:Fin 8) 1746947 1874947 := single 100000 48000 56000 172573 (2:Fin 8) pilot_prime_172573 (by decide) (by decide) (by decide)
theorem c2_0_1 : Offers 100000 48000 56000 (2:Fin 8) 1619379 1874947 := join c2_0_0 c2_1_1 (by decide) (by decide) (by decide)
theorem c2_2_2 : Offers 100000 48000 56000 (2:Fin 8) 1873971 2001971 := single 100000 48000 56000 194989 (2:Fin 8) pilot_prime_194989 (by decide) (by decide) (by decide)
theorem c2_3_3 : Offers 100000 48000 56000 (2:Fin 8) 2000451 2128451 := single 100000 48000 56000 217309 (2:Fin 8) pilot_prime_217309 (by decide) (by decide) (by decide)
theorem c2_2_3 : Offers 100000 48000 56000 (2:Fin 8) 1873971 2128451 := join c2_2_2 c2_3_3 (by decide) (by decide) (by decide)
theorem c2_0_3 : Offers 100000 48000 56000 (2:Fin 8) 1619379 2128451 := join c2_0_1 c2_2_3 (by decide) (by decide) (by decide)
theorem c2_4_4 : Offers 100000 48000 56000 (2:Fin 8) 2125571 2253571 := single 100000 48000 56000 239389 (2:Fin 8) pilot_prime_239389 (by decide) (by decide) (by decide)
theorem c2_5_5 : Offers 100000 48000 56000 (2:Fin 8) 2252323 2380323 := single 100000 48000 56000 261757 (2:Fin 8) pilot_prime_261757 (by decide) (by decide) (by decide)
theorem c2_4_5 : Offers 100000 48000 56000 (2:Fin 8) 2125571 2380323 := join c2_4_4 c2_5_5 (by decide) (by decide) (by decide)
theorem c2_6_6 : Offers 100000 48000 56000 (2:Fin 8) 2379891 2507891 := single 100000 48000 56000 284269 (2:Fin 8) pilot_prime_284269 (by decide) (by decide) (by decide)
theorem c2_7_7 : Offers 100000 48000 56000 (2:Fin 8) 2507731 2635731 := single 100000 48000 56000 306829 (2:Fin 8) pilot_prime_306829 (by decide) (by decide) (by decide)
theorem c2_6_7 : Offers 100000 48000 56000 (2:Fin 8) 2379891 2635731 := join c2_6_6 c2_7_7 (by decide) (by decide) (by decide)
theorem c2_4_7 : Offers 100000 48000 56000 (2:Fin 8) 2125571 2635731 := join c2_4_5 c2_6_7 (by decide) (by decide) (by decide)
theorem c2_0_7 : Offers 100000 48000 56000 (2:Fin 8) 1619379 2635731 := join c2_0_3 c2_4_7 (by decide) (by decide) (by decide)
theorem c2_8_8 : Offers 100000 48000 56000 (2:Fin 8) 2635027 2763027 := single 100000 48000 56000 329293 (2:Fin 8) pilot_prime_329293 (by decide) (by decide) (by decide)
theorem c2_9_9 : Offers 100000 48000 56000 (2:Fin 8) 2761779 2889779 := single 100000 48000 56000 351661 (2:Fin 8) pilot_prime_351661 (by decide) (by decide) (by decide)
theorem c2_8_9 : Offers 100000 48000 56000 (2:Fin 8) 2635027 2889779 := join c2_8_8 c2_9_9 (by decide) (by decide) (by decide)
theorem c2_10_10 : Offers 100000 48000 56000 (2:Fin 8) 2889347 3017347 := single 100000 48000 56000 374173 (2:Fin 8) pilot_prime_374173 (by decide) (by decide) (by decide)
theorem c2_11_11 : Offers 100000 48000 56000 (2:Fin 8) 3017187 3145187 := single 100000 48000 56000 396733 (2:Fin 8) pilot_prime_396733 (by decide) (by decide) (by decide)
theorem c2_10_11 : Offers 100000 48000 56000 (2:Fin 8) 2889347 3145187 := join c2_10_10 c2_11_11 (by decide) (by decide) (by decide)
theorem c2_8_11 : Offers 100000 48000 56000 (2:Fin 8) 2635027 3145187 := join c2_8_9 c2_10_11 (by decide) (by decide) (by decide)
theorem c2_12_12 : Offers 100000 48000 56000 (2:Fin 8) 3143667 3271667 := single 100000 48000 56000 419053 (2:Fin 8) pilot_prime_419053 (by decide) (by decide) (by decide)
theorem c2_13_13 : Offers 100000 48000 56000 (2:Fin 8) 3271507 3399507 := single 100000 48000 56000 441613 (2:Fin 8) pilot_prime_441613 (by decide) (by decide) (by decide)
theorem c2_12_13 : Offers 100000 48000 56000 (2:Fin 8) 3143667 3399507 := join c2_12_12 c2_13_13 (by decide) (by decide) (by decide)
theorem c2_14_14 : Offers 100000 48000 56000 (2:Fin 8) 3399347 3527347 := single 100000 48000 56000 464173 (2:Fin 8) pilot_prime_464173 (by decide) (by decide) (by decide)
theorem c2_12_14 : Offers 100000 48000 56000 (2:Fin 8) 3143667 3527347 := join c2_12_13 c2_14_14 (by decide) (by decide) (by decide)
theorem c2_8_14 : Offers 100000 48000 56000 (2:Fin 8) 2635027 3527347 := join c2_8_11 c2_12_14 (by decide) (by decide) (by decide)
theorem c2_0_14 : Offers 100000 48000 56000 (2:Fin 8) 1619379 3527347 := join c2_0_7 c2_8_14 (by decide) (by decide) (by decide)
theorem c2_15_15 : Offers 100000 48000 56000 (2:Fin 8) 3526643 3654643 := single 100000 48000 56000 486637 (2:Fin 8) pilot_prime_486637 (by decide) (by decide) (by decide)
theorem c2_16_16 : Offers 100000 48000 56000 (2:Fin 8) 3654211 3782211 := single 100000 48000 56000 509149 (2:Fin 8) pilot_prime_509149 (by decide) (by decide) (by decide)
theorem c2_15_16 : Offers 100000 48000 56000 (2:Fin 8) 3526643 3782211 := join c2_15_15 c2_16_16 (by decide) (by decide) (by decide)
theorem c2_17_17 : Offers 100000 48000 56000 (2:Fin 8) 3781507 3909507 := single 100000 48000 56000 531613 (2:Fin 8) pilot_prime_531613 (by decide) (by decide) (by decide)
theorem c2_18_18 : Offers 100000 48000 56000 (2:Fin 8) 3908803 4036803 := single 100000 48000 56000 554077 (2:Fin 8) pilot_prime_554077 (by decide) (by decide) (by decide)
theorem c2_17_18 : Offers 100000 48000 56000 (2:Fin 8) 3781507 4036803 := join c2_17_17 c2_18_18 (by decide) (by decide) (by decide)
theorem c2_15_18 : Offers 100000 48000 56000 (2:Fin 8) 3526643 4036803 := join c2_15_16 c2_17_18 (by decide) (by decide) (by decide)
theorem c2_19_19 : Offers 100000 48000 56000 (2:Fin 8) 4036643 4164643 := single 100000 48000 56000 576637 (2:Fin 8) pilot_prime_576637 (by decide) (by decide) (by decide)
theorem c2_20_20 : Offers 100000 48000 56000 (2:Fin 8) 4164211 4292211 := single 100000 48000 56000 599149 (2:Fin 8) pilot_prime_599149 (by decide) (by decide) (by decide)
theorem c2_19_20 : Offers 100000 48000 56000 (2:Fin 8) 4036643 4292211 := join c2_19_19 c2_20_20 (by decide) (by decide) (by decide)
theorem c2_21_21 : Offers 100000 48000 56000 (2:Fin 8) 4288787 4416787 := single 100000 48000 56000 621133 (2:Fin 8) pilot_prime_621133 (by decide) (by decide) (by decide)
theorem c2_19_21 : Offers 100000 48000 56000 (2:Fin 8) 4036643 4416787 := join c2_19_20 c2_21_21 (by decide) (by decide) (by decide)
theorem c2_15_21 : Offers 100000 48000 56000 (2:Fin 8) 3526643 4416787 := join c2_15_18 c2_19_21 (by decide) (by decide) (by decide)
theorem c2_22_22 : Offers 100000 48000 56000 (2:Fin 8) 4416627 4544627 := single 100000 48000 56000 643693 (2:Fin 8) pilot_prime_643693 (by decide) (by decide) (by decide)
theorem c2_23_23 : Offers 100000 48000 56000 (2:Fin 8) 4543651 4671651 := single 100000 48000 56000 666109 (2:Fin 8) pilot_prime_666109 (by decide) (by decide) (by decide)
theorem c2_22_23 : Offers 100000 48000 56000 (2:Fin 8) 4416627 4671651 := join c2_22_22 c2_23_23 (by decide) (by decide) (by decide)
theorem c2_24_24 : Offers 100000 48000 56000 (2:Fin 8) 4671491 4799491 := single 100000 48000 56000 688669 (2:Fin 8) pilot_prime_688669 (by decide) (by decide) (by decide)
theorem c2_25_25 : Offers 100000 48000 56000 (2:Fin 8) 4799059 4927059 := single 100000 48000 56000 711181 (2:Fin 8) pilot_prime_711181 (by decide) (by decide) (by decide)
theorem c2_24_25 : Offers 100000 48000 56000 (2:Fin 8) 4671491 4927059 := join c2_24_24 c2_25_25 (by decide) (by decide) (by decide)
theorem c2_22_25 : Offers 100000 48000 56000 (2:Fin 8) 4416627 4927059 := join c2_22_23 c2_24_25 (by decide) (by decide) (by decide)
theorem c2_26_26 : Offers 100000 48000 56000 (2:Fin 8) 4926899 5054899 := single 100000 48000 56000 733741 (2:Fin 8) pilot_prime_733741 (by decide) (by decide) (by decide)
theorem c2_27_27 : Offers 100000 48000 56000 (2:Fin 8) 5054467 5182467 := single 100000 48000 56000 756253 (2:Fin 8) pilot_prime_756253 (by decide) (by decide) (by decide)
theorem c2_26_27 : Offers 100000 48000 56000 (2:Fin 8) 4926899 5182467 := join c2_26_26 c2_27_27 (by decide) (by decide) (by decide)
theorem c2_28_28 : Offers 100000 48000 56000 (2:Fin 8) 5181763 5309763 := single 100000 48000 56000 778717 (2:Fin 8) pilot_prime_778717 (by decide) (by decide) (by decide)
theorem c2_26_28 : Offers 100000 48000 56000 (2:Fin 8) 4926899 5309763 := join c2_26_27 c2_28_28 (by decide) (by decide) (by decide)
theorem c2_22_28 : Offers 100000 48000 56000 (2:Fin 8) 4416627 5309763 := join c2_22_25 c2_26_28 (by decide) (by decide) (by decide)
theorem c2_15_28 : Offers 100000 48000 56000 (2:Fin 8) 3526643 5309763 := join c2_15_21 c2_22_28 (by decide) (by decide) (by decide)
theorem c2_0_28 : Offers 100000 48000 56000 (2:Fin 8) 1619379 5309763 := join c2_0_14 c2_15_28 (by decide) (by decide) (by decide)
theorem c2_29_29 : Offers 100000 48000 56000 (2:Fin 8) 5309603 5437603 := single 100000 48000 56000 801277 (2:Fin 8) pilot_prime_801277 (by decide) (by decide) (by decide)
theorem c2_30_30 : Offers 100000 48000 56000 (2:Fin 8) 5437171 5565171 := single 100000 48000 56000 823789 (2:Fin 8) pilot_prime_823789 (by decide) (by decide) (by decide)
theorem c2_29_30 : Offers 100000 48000 56000 (2:Fin 8) 5309603 5565171 := join c2_29_29 c2_30_30 (by decide) (by decide) (by decide)
theorem c2_31_31 : Offers 100000 48000 56000 (2:Fin 8) 5563379 5691379 := single 100000 48000 56000 846061 (2:Fin 8) pilot_prime_846061 (by decide) (by decide) (by decide)
theorem c2_32_32 : Offers 100000 48000 56000 (2:Fin 8) 5689859 5817859 := single 100000 48000 56000 868381 (2:Fin 8) pilot_prime_868381 (by decide) (by decide) (by decide)
theorem c2_31_32 : Offers 100000 48000 56000 (2:Fin 8) 5563379 5817859 := join c2_31_31 c2_32_32 (by decide) (by decide) (by decide)
theorem c2_29_32 : Offers 100000 48000 56000 (2:Fin 8) 5309603 5817859 := join c2_29_30 c2_31_32 (by decide) (by decide) (by decide)
theorem c2_33_33 : Offers 100000 48000 56000 (2:Fin 8) 5817699 5945699 := single 100000 48000 56000 890941 (2:Fin 8) pilot_prime_890941 (by decide) (by decide) (by decide)
theorem c2_34_34 : Offers 100000 48000 56000 (2:Fin 8) 5944451 6072451 := single 100000 48000 56000 913309 (2:Fin 8) pilot_prime_913309 (by decide) (by decide) (by decide)
theorem c2_33_34 : Offers 100000 48000 56000 (2:Fin 8) 5817699 6072451 := join c2_33_33 c2_34_34 (by decide) (by decide) (by decide)
theorem c2_35_35 : Offers 100000 48000 56000 (2:Fin 8) 6071203 6199203 := single 100000 48000 56000 935677 (2:Fin 8) pilot_prime_935677 (by decide) (by decide) (by decide)
theorem c2_36_36 : Offers 100000 48000 56000 (2:Fin 8) 6198499 6326499 := single 100000 48000 56000 958141 (2:Fin 8) pilot_prime_958141 (by decide) (by decide) (by decide)
theorem c2_35_36 : Offers 100000 48000 56000 (2:Fin 8) 6071203 6326499 := join c2_35_35 c2_36_36 (by decide) (by decide) (by decide)
theorem c2_33_36 : Offers 100000 48000 56000 (2:Fin 8) 5817699 6326499 := join c2_33_34 c2_35_36 (by decide) (by decide) (by decide)
theorem c2_29_36 : Offers 100000 48000 56000 (2:Fin 8) 5309603 6326499 := join c2_29_32 c2_33_36 (by decide) (by decide) (by decide)
theorem c2_37_37 : Offers 100000 48000 56000 (2:Fin 8) 6325523 6453523 := single 100000 48000 56000 980557 (2:Fin 8) pilot_prime_980557 (by decide) (by decide) (by decide)
theorem c2_38_38 : Offers 100000 48000 56000 (2:Fin 8) 6452547 6580547 := single 100000 48000 56000 1002973 (2:Fin 8) pilot_prime_1002973 (by decide) (by decide) (by decide)
theorem c2_37_38 : Offers 100000 48000 56000 (2:Fin 8) 6325523 6580547 := join c2_37_37 c2_38_38 (by decide) (by decide) (by decide)
theorem c2_39_39 : Offers 100000 48000 56000 (2:Fin 8) 6578483 6706483 := single 100000 48000 56000 1025197 (2:Fin 8) pilot_prime_1025197 (by decide) (by decide) (by decide)
theorem c2_40_40 : Offers 100000 48000 56000 (2:Fin 8) 6704691 6832691 := single 100000 48000 56000 1047469 (2:Fin 8) pilot_prime_1047469 (by decide) (by decide) (by decide)
theorem c2_39_40 : Offers 100000 48000 56000 (2:Fin 8) 6578483 6832691 := join c2_39_39 c2_40_40 (by decide) (by decide) (by decide)
theorem c2_37_40 : Offers 100000 48000 56000 (2:Fin 8) 6325523 6832691 := join c2_37_38 c2_39_40 (by decide) (by decide) (by decide)
theorem c2_41_41 : Offers 100000 48000 56000 (2:Fin 8) 6831987 6959987 := single 100000 48000 56000 1069933 (2:Fin 8) pilot_prime_1069933 (by decide) (by decide) (by decide)
theorem c2_42_42 : Offers 100000 48000 56000 (2:Fin 8) 6959827 7087827 := single 100000 48000 56000 1092493 (2:Fin 8) pilot_prime_1092493 (by decide) (by decide) (by decide)
theorem c2_41_42 : Offers 100000 48000 56000 (2:Fin 8) 6831987 7087827 := join c2_41_41 c2_42_42 (by decide) (by decide) (by decide)
theorem c2_43_43 : Offers 100000 48000 56000 (2:Fin 8) 7086851 7214851 := single 100000 48000 56000 1114909 (2:Fin 8) pilot_prime_1114909 (by decide) (by decide) (by decide)
theorem c2_41_43 : Offers 100000 48000 56000 (2:Fin 8) 6831987 7214851 := join c2_41_42 c2_43_43 (by decide) (by decide) (by decide)
theorem c2_37_43 : Offers 100000 48000 56000 (2:Fin 8) 6325523 7214851 := join c2_37_40 c2_41_43 (by decide) (by decide) (by decide)
theorem c2_29_43 : Offers 100000 48000 56000 (2:Fin 8) 5309603 7214851 := join c2_29_36 c2_37_43 (by decide) (by decide) (by decide)
theorem c2_44_44 : Offers 100000 48000 56000 (2:Fin 8) 7213331 7341331 := single 100000 48000 56000 1137229 (2:Fin 8) pilot_prime_1137229 (by decide) (by decide) (by decide)
theorem c2_45_45 : Offers 100000 48000 56000 (2:Fin 8) 7341171 7469171 := single 100000 48000 56000 1159789 (2:Fin 8) pilot_prime_1159789 (by decide) (by decide) (by decide)
theorem c2_44_45 : Offers 100000 48000 56000 (2:Fin 8) 7213331 7469171 := join c2_44_44 c2_45_45 (by decide) (by decide) (by decide)
theorem c2_46_46 : Offers 100000 48000 56000 (2:Fin 8) 7468467 7596467 := single 100000 48000 56000 1182253 (2:Fin 8) pilot_prime_1182253 (by decide) (by decide) (by decide)
theorem c2_47_47 : Offers 100000 48000 56000 (2:Fin 8) 7596307 7724307 := single 100000 48000 56000 1204813 (2:Fin 8) pilot_prime_1204813 (by decide) (by decide) (by decide)
theorem c2_46_47 : Offers 100000 48000 56000 (2:Fin 8) 7468467 7724307 := join c2_46_46 c2_47_47 (by decide) (by decide) (by decide)
theorem c2_44_47 : Offers 100000 48000 56000 (2:Fin 8) 7213331 7724307 := join c2_44_45 c2_46_47 (by decide) (by decide) (by decide)
theorem c2_48_48 : Offers 100000 48000 56000 (2:Fin 8) 7723603 7851603 := single 100000 48000 56000 1227277 (2:Fin 8) pilot_prime_1227277 (by decide) (by decide) (by decide)
theorem c2_49_49 : Offers 100000 48000 56000 (2:Fin 8) 7851443 7979443 := single 100000 48000 56000 1249837 (2:Fin 8) pilot_prime_1249837 (by decide) (by decide) (by decide)
theorem c2_48_49 : Offers 100000 48000 56000 (2:Fin 8) 7723603 7979443 := join c2_48_48 c2_49_49 (by decide) (by decide) (by decide)
theorem c2_50_50 : Offers 100000 48000 56000 (2:Fin 8) 7978467 8106467 := single 100000 48000 56000 1272253 (2:Fin 8) pilot_prime_1272253 (by decide) (by decide) (by decide)
theorem c2_48_50 : Offers 100000 48000 56000 (2:Fin 8) 7723603 8106467 := join c2_48_49 c2_50_50 (by decide) (by decide) (by decide)
theorem c2_44_50 : Offers 100000 48000 56000 (2:Fin 8) 7213331 8106467 := join c2_44_47 c2_48_50 (by decide) (by decide) (by decide)
theorem c2_51_51 : Offers 100000 48000 56000 (2:Fin 8) 8105219 8233219 := single 100000 48000 56000 1294621 (2:Fin 8) pilot_prime_1294621 (by decide) (by decide) (by decide)
theorem c2_52_52 : Offers 100000 48000 56000 (2:Fin 8) 8231971 8359971 := single 100000 48000 56000 1316989 (2:Fin 8) pilot_prime_1316989 (by decide) (by decide) (by decide)
theorem c2_51_52 : Offers 100000 48000 56000 (2:Fin 8) 8105219 8359971 := join c2_51_51 c2_52_52 (by decide) (by decide) (by decide)
theorem c2_53_53 : Offers 100000 48000 56000 (2:Fin 8) 8358723 8486723 := single 100000 48000 56000 1339357 (2:Fin 8) pilot_prime_1339357 (by decide) (by decide) (by decide)
theorem c2_54_54 : Offers 100000 48000 56000 (2:Fin 8) 8485203 8613203 := single 100000 48000 56000 1361677 (2:Fin 8) pilot_prime_1361677 (by decide) (by decide) (by decide)
theorem c2_53_54 : Offers 100000 48000 56000 (2:Fin 8) 8358723 8613203 := join c2_53_53 c2_54_54 (by decide) (by decide) (by decide)
theorem c2_51_54 : Offers 100000 48000 56000 (2:Fin 8) 8105219 8613203 := join c2_51_52 c2_53_54 (by decide) (by decide) (by decide)
theorem c2_55_55 : Offers 100000 48000 56000 (2:Fin 8) 8613043 8741043 := single 100000 48000 56000 1384237 (2:Fin 8) pilot_prime_1384237 (by decide) (by decide) (by decide)
theorem c2_56_56 : Offers 100000 48000 56000 (2:Fin 8) 8740339 8868339 := single 100000 48000 56000 1406701 (2:Fin 8) pilot_prime_1406701 (by decide) (by decide) (by decide)
theorem c2_55_56 : Offers 100000 48000 56000 (2:Fin 8) 8613043 8868339 := join c2_55_55 c2_56_56 (by decide) (by decide) (by decide)
theorem c2_57_57 : Offers 100000 48000 56000 (2:Fin 8) 8868179 8996179 := single 100000 48000 56000 1429261 (2:Fin 8) pilot_prime_1429261 (by decide) (by decide) (by decide)
theorem c2_55_57 : Offers 100000 48000 56000 (2:Fin 8) 8613043 8996179 := join c2_55_56 c2_57_57 (by decide) (by decide) (by decide)
theorem c2_51_57 : Offers 100000 48000 56000 (2:Fin 8) 8105219 8996179 := join c2_51_54 c2_55_57 (by decide) (by decide) (by decide)
theorem c2_44_57 : Offers 100000 48000 56000 (2:Fin 8) 7213331 8996179 := join c2_44_50 c2_51_57 (by decide) (by decide) (by decide)
theorem c2_29_57 : Offers 100000 48000 56000 (2:Fin 8) 5309603 8996179 := join c2_29_43 c2_44_57 (by decide) (by decide) (by decide)
theorem c2_0_57 : Offers 100000 48000 56000 (2:Fin 8) 1619379 8996179 := join c2_0_28 c2_29_57 (by decide) (by decide) (by decide)
theorem c2_58_58 : Offers 100000 48000 56000 (2:Fin 8) 8995203 9123203 := single 100000 48000 56000 1451677 (2:Fin 8) pilot_prime_1451677 (by decide) (by decide) (by decide)
theorem c2_59_59 : Offers 100000 48000 56000 (2:Fin 8) 9122499 9250499 := single 100000 48000 56000 1474141 (2:Fin 8) pilot_prime_1474141 (by decide) (by decide) (by decide)
theorem c2_58_59 : Offers 100000 48000 56000 (2:Fin 8) 8995203 9250499 := join c2_58_58 c2_59_59 (by decide) (by decide) (by decide)
theorem c2_60_60 : Offers 100000 48000 56000 (2:Fin 8) 9244083 9372083 := single 100000 48000 56000 1495597 (2:Fin 8) pilot_prime_1495597 (by decide) (by decide) (by decide)
theorem c2_61_61 : Offers 100000 48000 56000 (2:Fin 8) 9371651 9499651 := single 100000 48000 56000 1518109 (2:Fin 8) pilot_prime_1518109 (by decide) (by decide) (by decide)
theorem c2_60_61 : Offers 100000 48000 56000 (2:Fin 8) 9244083 9499651 := join c2_60_60 c2_61_61 (by decide) (by decide) (by decide)
theorem c2_58_61 : Offers 100000 48000 56000 (2:Fin 8) 8995203 9499651 := join c2_58_59 c2_60_61 (by decide) (by decide) (by decide)
theorem c2_62_62 : Offers 100000 48000 56000 (2:Fin 8) 9499219 9627219 := single 100000 48000 56000 1540621 (2:Fin 8) pilot_prime_1540621 (by decide) (by decide) (by decide)
theorem c2_63_63 : Offers 100000 48000 56000 (2:Fin 8) 9624067 9752067 := single 100000 48000 56000 1562653 (2:Fin 8) pilot_prime_1562653 (by decide) (by decide) (by decide)
theorem c2_62_63 : Offers 100000 48000 56000 (2:Fin 8) 9499219 9752067 := join c2_62_62 c2_63_63 (by decide) (by decide) (by decide)
theorem c2_64_64 : Offers 100000 48000 56000 (2:Fin 8) 9750819 9878819 := single 100000 48000 56000 1585021 (2:Fin 8) pilot_prime_1585021 (by decide) (by decide) (by decide)
theorem c2_65_65 : Offers 100000 48000 56000 (2:Fin 8) 9877027 10005027 := single 100000 48000 56000 1607293 (2:Fin 8) pilot_prime_1607293 (by decide) (by decide) (by decide)
theorem c2_64_65 : Offers 100000 48000 56000 (2:Fin 8) 9750819 10005027 := join c2_64_64 c2_65_65 (by decide) (by decide) (by decide)
theorem c2_62_65 : Offers 100000 48000 56000 (2:Fin 8) 9499219 10005027 := join c2_62_63 c2_64_65 (by decide) (by decide) (by decide)
theorem c2_58_65 : Offers 100000 48000 56000 (2:Fin 8) 8995203 10005027 := join c2_58_61 c2_62_65 (by decide) (by decide) (by decide)
theorem c2_66_66 : Offers 100000 48000 56000 (2:Fin 8) 10004867 10132867 := single 100000 48000 56000 1629853 (2:Fin 8) pilot_prime_1629853 (by decide) (by decide) (by decide)
theorem c2_67_67 : Offers 100000 48000 56000 (2:Fin 8) 10132163 10260163 := single 100000 48000 56000 1652317 (2:Fin 8) pilot_prime_1652317 (by decide) (by decide) (by decide)
theorem c2_66_67 : Offers 100000 48000 56000 (2:Fin 8) 10004867 10260163 := join c2_66_66 c2_67_67 (by decide) (by decide) (by decide)
theorem c2_68_68 : Offers 100000 48000 56000 (2:Fin 8) 10259187 10387187 := single 100000 48000 56000 1674733 (2:Fin 8) pilot_prime_1674733 (by decide) (by decide) (by decide)
theorem c2_69_69 : Offers 100000 48000 56000 (2:Fin 8) 10386483 10514483 := single 100000 48000 56000 1697197 (2:Fin 8) pilot_prime_1697197 (by decide) (by decide) (by decide)
theorem c2_68_69 : Offers 100000 48000 56000 (2:Fin 8) 10259187 10514483 := join c2_68_68 c2_69_69 (by decide) (by decide) (by decide)
theorem c2_66_69 : Offers 100000 48000 56000 (2:Fin 8) 10004867 10514483 := join c2_66_67 c2_68_69 (by decide) (by decide) (by decide)
theorem c2_70_70 : Offers 100000 48000 56000 (2:Fin 8) 10512963 10640963 := single 100000 48000 56000 1719517 (2:Fin 8) pilot_prime_1719517 (by decide) (by decide) (by decide)
theorem c2_71_71 : Offers 100000 48000 56000 (2:Fin 8) 10640803 10768803 := single 100000 48000 56000 1742077 (2:Fin 8) pilot_prime_1742077 (by decide) (by decide) (by decide)
theorem c2_70_71 : Offers 100000 48000 56000 (2:Fin 8) 10512963 10768803 := join c2_70_70 c2_71_71 (by decide) (by decide) (by decide)
theorem c2_72_72 : Offers 100000 48000 56000 (2:Fin 8) 10768371 10896371 := single 100000 48000 56000 1764589 (2:Fin 8) pilot_prime_1764589 (by decide) (by decide) (by decide)
theorem c2_70_72 : Offers 100000 48000 56000 (2:Fin 8) 10512963 10896371 := join c2_70_71 c2_72_72 (by decide) (by decide) (by decide)
theorem c2_66_72 : Offers 100000 48000 56000 (2:Fin 8) 10004867 10896371 := join c2_66_69 c2_70_72 (by decide) (by decide) (by decide)
theorem c2_58_72 : Offers 100000 48000 56000 (2:Fin 8) 8995203 10896371 := join c2_58_65 c2_66_72 (by decide) (by decide) (by decide)
theorem c2_73_73 : Offers 100000 48000 56000 (2:Fin 8) 10895939 11023939 := single 100000 48000 56000 1787101 (2:Fin 8) pilot_prime_1787101 (by decide) (by decide) (by decide)
theorem c2_74_74 : Offers 100000 48000 56000 (2:Fin 8) 11022963 11150963 := single 100000 48000 56000 1809517 (2:Fin 8) pilot_prime_1809517 (by decide) (by decide) (by decide)
theorem c2_73_74 : Offers 100000 48000 56000 (2:Fin 8) 10895939 11150963 := join c2_73_73 c2_74_74 (by decide) (by decide) (by decide)
theorem c2_75_75 : Offers 100000 48000 56000 (2:Fin 8) 11150531 11278531 := single 100000 48000 56000 1832029 (2:Fin 8) pilot_prime_1832029 (by decide) (by decide) (by decide)
theorem c2_76_76 : Offers 100000 48000 56000 (2:Fin 8) 11275923 11403923 := single 100000 48000 56000 1854157 (2:Fin 8) pilot_prime_1854157 (by decide) (by decide) (by decide)
theorem c2_75_76 : Offers 100000 48000 56000 (2:Fin 8) 11150531 11403923 := join c2_75_75 c2_76_76 (by decide) (by decide) (by decide)
theorem c2_73_76 : Offers 100000 48000 56000 (2:Fin 8) 10895939 11403923 := join c2_73_74 c2_75_76 (by decide) (by decide) (by decide)
theorem c2_77_77 : Offers 100000 48000 56000 (2:Fin 8) 11403763 11531763 := single 100000 48000 56000 1876717 (2:Fin 8) pilot_prime_1876717 (by decide) (by decide) (by decide)
theorem c2_78_78 : Offers 100000 48000 56000 (2:Fin 8) 11529427 11657427 := single 100000 48000 56000 1898893 (2:Fin 8) pilot_prime_1898893 (by decide) (by decide) (by decide)
theorem c2_77_78 : Offers 100000 48000 56000 (2:Fin 8) 11403763 11657427 := join c2_77_77 c2_78_78 (by decide) (by decide) (by decide)
theorem c2_79_79 : Offers 100000 48000 56000 (2:Fin 8) 11655091 11783091 := single 100000 48000 56000 1921069 (2:Fin 8) pilot_prime_1921069 (by decide) (by decide) (by decide)
theorem c2_77_79 : Offers 100000 48000 56000 (2:Fin 8) 11403763 11783091 := join c2_77_78 c2_79_79 (by decide) (by decide) (by decide)
theorem c2_73_79 : Offers 100000 48000 56000 (2:Fin 8) 10895939 11783091 := join c2_73_76 c2_77_79 (by decide) (by decide) (by decide)
theorem c2_80_80 : Offers 100000 48000 56000 (2:Fin 8) 11782931 11910931 := single 100000 48000 56000 1943629 (2:Fin 8) pilot_prime_1943629 (by decide) (by decide) (by decide)
theorem c2_81_81 : Offers 100000 48000 56000 (2:Fin 8) 11910771 12038771 := single 100000 48000 56000 1966189 (2:Fin 8) pilot_prime_1966189 (by decide) (by decide) (by decide)
theorem c2_80_81 : Offers 100000 48000 56000 (2:Fin 8) 11782931 12038771 := join c2_80_80 c2_81_81 (by decide) (by decide) (by decide)
theorem c2_82_82 : Offers 100000 48000 56000 (2:Fin 8) 12038067 12166067 := single 100000 48000 56000 1988653 (2:Fin 8) pilot_prime_1988653 (by decide) (by decide) (by decide)
theorem c2_83_83 : Offers 100000 48000 56000 (2:Fin 8) 12165091 12293091 := single 100000 48000 56000 2011069 (2:Fin 8) pilot_prime_2011069 (by decide) (by decide) (by decide)
theorem c2_82_83 : Offers 100000 48000 56000 (2:Fin 8) 12038067 12293091 := join c2_82_82 c2_83_83 (by decide) (by decide) (by decide)
theorem c2_80_83 : Offers 100000 48000 56000 (2:Fin 8) 11782931 12293091 := join c2_80_81 c2_82_83 (by decide) (by decide) (by decide)
theorem c2_84_84 : Offers 100000 48000 56000 (2:Fin 8) 12292387 12420387 := single 100000 48000 56000 2033533 (2:Fin 8) pilot_prime_2033533 (by decide) (by decide) (by decide)
theorem c2_85_85 : Offers 100000 48000 56000 (2:Fin 8) 12418867 12546867 := single 100000 48000 56000 2055853 (2:Fin 8) pilot_prime_2055853 (by decide) (by decide) (by decide)
theorem c2_84_85 : Offers 100000 48000 56000 (2:Fin 8) 12292387 12546867 := join c2_84_84 c2_85_85 (by decide) (by decide) (by decide)
theorem c2_86_86 : Offers 100000 48000 56000 (2:Fin 8) 12546163 12674163 := single 100000 48000 56000 2078317 (2:Fin 8) pilot_prime_2078317 (by decide) (by decide) (by decide)
theorem c2_84_86 : Offers 100000 48000 56000 (2:Fin 8) 12292387 12674163 := join c2_84_85 c2_86_86 (by decide) (by decide) (by decide)
theorem c2_80_86 : Offers 100000 48000 56000 (2:Fin 8) 11782931 12674163 := join c2_80_83 c2_84_86 (by decide) (by decide) (by decide)
theorem c2_73_86 : Offers 100000 48000 56000 (2:Fin 8) 10895939 12674163 := join c2_73_79 c2_80_86 (by decide) (by decide) (by decide)
theorem c2_58_86 : Offers 100000 48000 56000 (2:Fin 8) 8995203 12674163 := join c2_58_72 c2_73_86 (by decide) (by decide) (by decide)
theorem c2_87_87 : Offers 100000 48000 56000 (2:Fin 8) 12673459 12801459 := single 100000 48000 56000 2100781 (2:Fin 8) pilot_prime_2100781 (by decide) (by decide) (by decide)
theorem c2_88_88 : Offers 100000 48000 56000 (2:Fin 8) 12799667 12927667 := single 100000 48000 56000 2123053 (2:Fin 8) pilot_prime_2123053 (by decide) (by decide) (by decide)
theorem c2_87_88 : Offers 100000 48000 56000 (2:Fin 8) 12673459 12927667 := join c2_87_87 c2_88_88 (by decide) (by decide) (by decide)
theorem c2_89_89 : Offers 100000 48000 56000 (2:Fin 8) 12926691 13054691 := single 100000 48000 56000 2145469 (2:Fin 8) pilot_prime_2145469 (by decide) (by decide) (by decide)
theorem c2_90_90 : Offers 100000 48000 56000 (2:Fin 8) 13054531 13182531 := single 100000 48000 56000 2168029 (2:Fin 8) pilot_prime_2168029 (by decide) (by decide) (by decide)
theorem c2_89_90 : Offers 100000 48000 56000 (2:Fin 8) 12926691 13182531 := join c2_89_89 c2_90_90 (by decide) (by decide) (by decide)
theorem c2_87_90 : Offers 100000 48000 56000 (2:Fin 8) 12673459 13182531 := join c2_87_88 c2_89_90 (by decide) (by decide) (by decide)
theorem c2_91_91 : Offers 100000 48000 56000 (2:Fin 8) 13182099 13310099 := single 100000 48000 56000 2190541 (2:Fin 8) pilot_prime_2190541 (by decide) (by decide) (by decide)
theorem c2_92_92 : Offers 100000 48000 56000 (2:Fin 8) 13309667 13437667 := single 100000 48000 56000 2213053 (2:Fin 8) pilot_prime_2213053 (by decide) (by decide) (by decide)
theorem c2_91_92 : Offers 100000 48000 56000 (2:Fin 8) 13182099 13437667 := join c2_91_91 c2_92_92 (by decide) (by decide) (by decide)
theorem c2_93_93 : Offers 100000 48000 56000 (2:Fin 8) 13436691 13564691 := single 100000 48000 56000 2235469 (2:Fin 8) pilot_prime_2235469 (by decide) (by decide) (by decide)
theorem c2_91_93 : Offers 100000 48000 56000 (2:Fin 8) 13182099 13564691 := join c2_91_92 c2_93_93 (by decide) (by decide) (by decide)
theorem c2_87_93 : Offers 100000 48000 56000 (2:Fin 8) 12673459 13564691 := join c2_87_90 c2_91_93 (by decide) (by decide) (by decide)
theorem c2_94_94 : Offers 100000 48000 56000 (2:Fin 8) 13564531 13692531 := single 100000 48000 56000 2258029 (2:Fin 8) pilot_prime_2258029 (by decide) (by decide) (by decide)
theorem c2_95_95 : Offers 100000 48000 56000 (2:Fin 8) 13690467 13818467 := single 100000 48000 56000 2280253 (2:Fin 8) pilot_prime_2280253 (by decide) (by decide) (by decide)
theorem c2_94_95 : Offers 100000 48000 56000 (2:Fin 8) 13564531 13818467 := join c2_94_94 c2_95_95 (by decide) (by decide) (by decide)
theorem c2_96_96 : Offers 100000 48000 56000 (2:Fin 8) 13817763 13945763 := single 100000 48000 56000 2302717 (2:Fin 8) pilot_prime_2302717 (by decide) (by decide) (by decide)
theorem c2_97_97 : Offers 100000 48000 56000 (2:Fin 8) 13945059 14073059 := single 100000 48000 56000 2325181 (2:Fin 8) pilot_prime_2325181 (by decide) (by decide) (by decide)
theorem c2_96_97 : Offers 100000 48000 56000 (2:Fin 8) 13817763 14073059 := join c2_96_96 c2_97_97 (by decide) (by decide) (by decide)
theorem c2_94_97 : Offers 100000 48000 56000 (2:Fin 8) 13564531 14073059 := join c2_94_95 c2_96_97 (by decide) (by decide) (by decide)
theorem c2_98_98 : Offers 100000 48000 56000 (2:Fin 8) 14072627 14200627 := single 100000 48000 56000 2347693 (2:Fin 8) pilot_prime_2347693 (by decide) (by decide) (by decide)
theorem c2_99_99 : Offers 100000 48000 56000 (2:Fin 8) 14200467 14328467 := single 100000 48000 56000 2370253 (2:Fin 8) pilot_prime_2370253 (by decide) (by decide) (by decide)
theorem c2_98_99 : Offers 100000 48000 56000 (2:Fin 8) 14072627 14328467 := join c2_98_98 c2_99_99 (by decide) (by decide) (by decide)
theorem c2_100_100 : Offers 100000 48000 56000 (2:Fin 8) 14327763 14455763 := single 100000 48000 56000 2392717 (2:Fin 8) pilot_prime_2392717 (by decide) (by decide) (by decide)
theorem c2_98_100 : Offers 100000 48000 56000 (2:Fin 8) 14072627 14455763 := join c2_98_99 c2_100_100 (by decide) (by decide) (by decide)
theorem c2_94_100 : Offers 100000 48000 56000 (2:Fin 8) 13564531 14455763 := join c2_94_97 c2_98_100 (by decide) (by decide) (by decide)
theorem c2_87_100 : Offers 100000 48000 56000 (2:Fin 8) 12673459 14455763 := join c2_87_93 c2_94_100 (by decide) (by decide) (by decide)
theorem c2_101_101 : Offers 100000 48000 56000 (2:Fin 8) 14453971 14581971 := single 100000 48000 56000 2414989 (2:Fin 8) pilot_prime_2414989 (by decide) (by decide) (by decide)
theorem c2_102_102 : Offers 100000 48000 56000 (2:Fin 8) 14579907 14707907 := single 100000 48000 56000 2437213 (2:Fin 8) pilot_prime_2437213 (by decide) (by decide) (by decide)
theorem c2_101_102 : Offers 100000 48000 56000 (2:Fin 8) 14453971 14707907 := join c2_101_101 c2_102_102 (by decide) (by decide) (by decide)
theorem c2_103_103 : Offers 100000 48000 56000 (2:Fin 8) 14707747 14835747 := single 100000 48000 56000 2459773 (2:Fin 8) pilot_prime_2459773 (by decide) (by decide) (by decide)
theorem c2_104_104 : Offers 100000 48000 56000 (2:Fin 8) 14835043 14963043 := single 100000 48000 56000 2482237 (2:Fin 8) pilot_prime_2482237 (by decide) (by decide) (by decide)
theorem c2_103_104 : Offers 100000 48000 56000 (2:Fin 8) 14707747 14963043 := join c2_103_103 c2_104_104 (by decide) (by decide) (by decide)
theorem c2_101_104 : Offers 100000 48000 56000 (2:Fin 8) 14453971 14963043 := join c2_101_102 c2_103_104 (by decide) (by decide) (by decide)
theorem c2_105_105 : Offers 100000 48000 56000 (2:Fin 8) 14960707 15088707 := single 100000 48000 56000 2504413 (2:Fin 8) pilot_prime_2504413 (by decide) (by decide) (by decide)
theorem c2_106_106 : Offers 100000 48000 56000 (2:Fin 8) 15087459 15215459 := single 100000 48000 56000 2526781 (2:Fin 8) pilot_prime_2526781 (by decide) (by decide) (by decide)
theorem c2_105_106 : Offers 100000 48000 56000 (2:Fin 8) 14960707 15215459 := join c2_105_105 c2_106_106 (by decide) (by decide) (by decide)
theorem c2_107_107 : Offers 100000 48000 56000 (2:Fin 8) 15215027 15343027 := single 100000 48000 56000 2549293 (2:Fin 8) pilot_prime_2549293 (by decide) (by decide) (by decide)
theorem c2_105_107 : Offers 100000 48000 56000 (2:Fin 8) 14960707 15343027 := join c2_105_106 c2_107_107 (by decide) (by decide) (by decide)
theorem c2_101_107 : Offers 100000 48000 56000 (2:Fin 8) 14453971 15343027 := join c2_101_104 c2_105_107 (by decide) (by decide) (by decide)
theorem c2_108_108 : Offers 100000 48000 56000 (2:Fin 8) 15342323 15470323 := single 100000 48000 56000 2571757 (2:Fin 8) pilot_prime_2571757 (by decide) (by decide) (by decide)
theorem c2_109_109 : Offers 100000 48000 56000 (2:Fin 8) 15468803 15596803 := single 100000 48000 56000 2594077 (2:Fin 8) pilot_prime_2594077 (by decide) (by decide) (by decide)
theorem c2_108_109 : Offers 100000 48000 56000 (2:Fin 8) 15342323 15596803 := join c2_108_108 c2_109_109 (by decide) (by decide) (by decide)
theorem c2_110_110 : Offers 100000 48000 56000 (2:Fin 8) 15596643 15724643 := single 100000 48000 56000 2616637 (2:Fin 8) pilot_prime_2616637 (by decide) (by decide) (by decide)
theorem c2_111_111 : Offers 100000 48000 56000 (2:Fin 8) 15724211 15852211 := single 100000 48000 56000 2639149 (2:Fin 8) pilot_prime_2639149 (by decide) (by decide) (by decide)
theorem c2_110_111 : Offers 100000 48000 56000 (2:Fin 8) 15596643 15852211 := join c2_110_110 c2_111_111 (by decide) (by decide) (by decide)
theorem c2_108_111 : Offers 100000 48000 56000 (2:Fin 8) 15342323 15852211 := join c2_108_109 c2_110_111 (by decide) (by decide) (by decide)
theorem c2_112_112 : Offers 100000 48000 56000 (2:Fin 8) 15851779 15979779 := single 100000 48000 56000 2661661 (2:Fin 8) pilot_prime_2661661 (by decide) (by decide) (by decide)
theorem c2_113_113 : Offers 100000 48000 56000 (2:Fin 8) 15978259 16106259 := single 100000 48000 56000 2683981 (2:Fin 8) pilot_prime_2683981 (by decide) (by decide) (by decide)
theorem c2_112_113 : Offers 100000 48000 56000 (2:Fin 8) 15851779 16106259 := join c2_112_112 c2_113_113 (by decide) (by decide) (by decide)
theorem c2_114_114 : Offers 100000 48000 56000 (2:Fin 8) 16103379 16231379 := single 100000 48000 56000 2706061 (2:Fin 8) pilot_prime_2706061 (by decide) (by decide) (by decide)
theorem c2_112_114 : Offers 100000 48000 56000 (2:Fin 8) 15851779 16231379 := join c2_112_113 c2_114_114 (by decide) (by decide) (by decide)
theorem c2_108_114 : Offers 100000 48000 56000 (2:Fin 8) 15342323 16231379 := join c2_108_111 c2_112_114 (by decide) (by decide) (by decide)
theorem c2_101_114 : Offers 100000 48000 56000 (2:Fin 8) 14453971 16231379 := join c2_101_107 c2_108_114 (by decide) (by decide) (by decide)
theorem c2_87_114 : Offers 100000 48000 56000 (2:Fin 8) 12673459 16231379 := join c2_87_100 c2_101_114 (by decide) (by decide) (by decide)
theorem c2_58_114 : Offers 100000 48000 56000 (2:Fin 8) 8995203 16231379 := join c2_58_86 c2_87_114 (by decide) (by decide) (by decide)
theorem c2_0_114 : Offers 100000 48000 56000 (2:Fin 8) 1619379 16231379 := join c2_0_57 c2_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150067 : Nat.Prime 150067 := prime_cert%
  [small {2; 3; 7; 397},
   pock (150067, 2, 2 * 3 ^ 3 * 7 * 397)]

theorem pilot_prime_172243 : Nat.Prime 172243 := prime_cert%
  [small {2; 3; 7; 1367},
   pock (172243, 2, 2 * 3 ^ 2 * 7 * 1367)]

theorem pilot_prime_194707 : Nat.Prime 194707 := prime_cert%
  [small {2; 3; 29; 373},
   pock (194707, 2, 2 * 3 ^ 2 * 29 * 373)]

theorem pilot_prime_217219 : Nat.Prime 217219 := prime_cert%
  [small {2; 3; 41; 883},
   pock (217219, 3, 2 * 3 * 41 * 883)]

theorem pilot_prime_239779 : Nat.Prime 239779 := prime_cert%
  [small {2; 3; 7; 11; 173},
   pock (239779, 2, 2 * 3 ^ 2 * 7 * 11 * 173)]

theorem pilot_prime_262147 : Nat.Prime 262147 := prime_cert%
  [small {2; 3; 5; 17; 257},
   pock (43691, 6, 2 * 5 * 17 * 257),
   pock (262147, 2, 2 * 3 * 43691)]

theorem pilot_prime_284707 : Nat.Prime 284707 := prime_cert%
  [small {2; 3; 659},
   pock (15817, 5, 2 ^ 3 * 3 * 659),
   pock (284707, 2, 2 * 3 ^ 2 * 15817)]

theorem pilot_prime_307267 : Nat.Prime 307267 := prime_cert%
  [small {2; 3; 83; 617},
   pock (307267, 2, 2 * 3 * 83 * 617)]

theorem pilot_prime_329779 : Nat.Prime 329779 := prime_cert%
  [small {2; 3; 31; 197},
   pock (329779, 2, 2 * 3 ^ 3 * 31 * 197)]

theorem pilot_prime_351859 : Nat.Prime 351859 := prime_cert%
  [small {2; 3; 13; 347},
   pock (351859, 7, 2 * 3 * 13 ^ 2 * 347)]

theorem pilot_prime_374083 : Nat.Prime 374083 := prime_cert%
  [small {2; 3; 5; 1039},
   pock (10391, 19, 2 * 5 * 1039),
   pock (62347, 3, 2 * 3 * 10391),
   pock (374083, 2, 2 * 3 * 62347)]

theorem pilot_prime_396547 : Nat.Prime 396547 := prime_cert%
  [small {2; 3; 29; 43; 53},
   pock (396547, 2, 2 * 3 * 29 * 43 * 53)]

theorem pilot_prime_419059 : Nat.Prime 419059 := prime_cert%
  [small {2; 3; 31; 751},
   pock (419059, 2, 2 * 3 ^ 2 * 31 * 751)]

theorem pilot_prime_441619 : Nat.Prime 441619 := prime_cert%
  [small {2; 3; 89; 827},
   pock (441619, 3, 2 * 3 * 89 * 827)]

theorem pilot_prime_464131 : Nat.Prime 464131 := prime_cert%
  [small {2; 3; 5; 191},
   pock (464131, 3, 2 * 3 ^ 5 * 5 * 191)]

theorem pilot_prime_486643 : Nat.Prime 486643 := prime_cert%
  [small {2; 3; 13; 17; 367},
   pock (486643, 2, 2 * 3 * 13 * 17 * 367)]

theorem pilot_prime_509203 : Nat.Prime 509203 := prime_cert%
  [small {2; 3; 13; 17},
   pock (28289, 6, 2 ^ 7 * 13 * 17),
   pock (509203, 2, 2 * 3 ^ 2 * 28289)]

theorem pilot_prime_531667 : Nat.Prime 531667 := prime_cert%
  [small {2; 3; 13; 71},
   pock (29537, 3, 2 ^ 5 * 13 * 71),
   pock (531667, 3, 2 * 3 ^ 2 * 29537)]

theorem pilot_prime_554179 : Nat.Prime 554179 := prime_cert%
  [small {2; 3; 5; 2309},
   pock (46181, 2, 2 ^ 2 * 5 * 2309),
   pock (92363, 2, 2 * 46181),
   pock (554179, 2, 2 * 3 * 92363)]

theorem pilot_prime_576739 : Nat.Prime 576739 := prime_cert%
  [small {2; 3; 179},
   pock (576739, 2, 2 * 3 ^ 2 * 179 ^ 2)]

theorem pilot_prime_599251 : Nat.Prime 599251 := prime_cert%
  [small {2; 3; 5; 17; 47},
   pock (599251, 3, 2 * 3 * 5 ^ 3 * 17 * 47)]

theorem pilot_prime_621619 : Nat.Prime 621619 := prime_cert%
  [small {2; 3; 313; 331},
   pock (621619, 3, 2 * 3 * 313 * 331)]

theorem pilot_prime_644131 : Nat.Prime 644131 := prime_cert%
  [small {2; 3; 5; 17; 421},
   pock (644131, 2, 2 * 3 ^ 2 * 5 * 17 * 421)]

theorem pilot_prime_666643 : Nat.Prime 666643 := prime_cert%
  [small {2; 3; 137; 811},
   pock (666643, 2, 2 * 3 * 137 * 811)]

theorem pilot_prime_689107 : Nat.Prime 689107 := prime_cert%
  [small {2; 3; 11; 53; 197},
   pock (689107, 2, 2 * 3 * 11 * 53 * 197)]

theorem pilot_prime_711523 : Nat.Prime 711523 := prime_cert%
  [small {2; 3; 7; 941},
   pock (5647, 3, 2 * 3 * 941),
   pock (711523, 2, 2 * 3 ^ 2 * 7 * 5647)]

theorem pilot_prime_733939 : Nat.Prime 733939 := prime_cert%
  [small {2; 3; 19; 29; 37},
   pock (122323, 3, 2 * 3 * 19 * 29 * 37),
   pock (733939, 3, 2 * 3 * 122323)]

theorem pilot_prime_756403 : Nat.Prime 756403 := prime_cert%
  [small {2; 3; 5; 11; 191},
   pock (21011, 2, 2 * 5 * 11 * 191),
   pock (126067, 3, 2 * 3 * 21011),
   pock (756403, 2, 2 * 3 * 126067)]

theorem pilot_prime_778963 : Nat.Prime 778963 := prime_cert%
  [small {2; 3; 7; 19; 61},
   pock (6833, 3, 2 ^ 4 * 7 * 61),
   pock (778963, 3, 2 * 3 * 19 * 6833)]

theorem pilot_prime_801379 : Nat.Prime 801379 := prime_cert%
  [small {2; 3; 211},
   pock (801379, 2, 2 * 3 ^ 2 * 211 ^ 2)]

theorem pilot_prime_823843 : Nat.Prime 823843 := prime_cert%
  [small {2; 3; 37; 1237},
   pock (823843, 2, 2 * 3 ^ 2 * 37 * 1237)]

theorem pilot_prime_846403 : Nat.Prime 846403 := prime_cert%
  [small {2; 3; 17; 461},
   pock (141067, 2, 2 * 3 ^ 2 * 17 * 461),
   pock (846403, 2, 2 * 3 * 141067)]

theorem pilot_prime_868867 : Nat.Prime 868867 := prime_cert%
  [small {2; 3; 179; 809},
   pock (868867, 5, 2 * 3 * 179 * 809)]

theorem pilot_prime_891427 : Nat.Prime 891427 := prime_cert%
  [small {2; 3; 101; 1471},
   pock (891427, 2, 2 * 3 * 101 * 1471)]

theorem pilot_prime_913027 : Nat.Prime 913027 := prime_cert%
  [small {2; 3; 7; 11; 13; 19},
   pock (8009, 3, 2 ^ 3 * 7 * 11 * 13),
   pock (913027, 3, 2 * 3 * 19 * 8009)]

theorem pilot_prime_935587 : Nat.Prime 935587 := prime_cert%
  [small {2; 3; 73; 89},
   pock (51977, 3, 2 ^ 3 * 73 * 89),
   pock (935587, 2, 2 * 3 ^ 2 * 51977)]

theorem pilot_prime_958051 : Nat.Prime 958051 := prime_cert%
  [small {2; 3; 5; 2129},
   pock (958051, 3, 2 * 3 ^ 2 * 5 ^ 2 * 2129)]

theorem pilot_prime_980179 : Nat.Prime 980179 := prime_cert%
  [small {2; 3; 19; 1433},
   pock (163363, 2, 2 * 3 * 19 * 1433),
   pock (980179, 2, 2 * 3 * 163363)]

theorem pilot_prime_1002739 : Nat.Prime 1002739 := prime_cert%
  [small {2; 3; 11; 211},
   pock (15193, 5, 2 ^ 3 * 3 ^ 2 * 211),
   pock (1002739, 2, 2 * 3 * 11 * 15193)]

theorem pilot_prime_1025203 : Nat.Prime 1025203 := prime_cert%
  [small {2; 3; 17; 19; 23},
   pock (1025203, 3, 2 * 3 * 17 * 19 * 23 ^ 2)]

theorem pilot_prime_1047763 : Nat.Prime 1047763 := prime_cert%
  [small {2; 3; 89; 109},
   pock (19403, 2, 2 * 89 * 109),
   pock (1047763, 3, 2 * 3 ^ 3 * 19403)]

theorem pilot_prime_1070323 : Nat.Prime 1070323 := prime_cert%
  [small {2; 3; 11; 2027},
   pock (16217, 3, 2 ^ 3 * 2027),
   pock (1070323, 2, 2 * 3 * 11 * 16217)]

theorem pilot_prime_1092643 : Nat.Prime 1092643 := prime_cert%
  [small {2; 3; 67; 151},
   pock (182107, 2, 2 * 3 ^ 2 * 67 * 151),
   pock (1092643, 3, 2 * 3 * 182107)]

theorem pilot_prime_1115011 : Nat.Prime 1115011 := prime_cert%
  [small {2; 3; 5; 13; 953},
   pock (1115011, 10, 2 * 3 ^ 2 * 5 * 13 * 953)]

theorem pilot_prime_1137427 : Nat.Prime 1137427 := prime_cert%
  [small {2; 3; 293; 647},
   pock (1137427, 2, 2 * 3 * 293 * 647)]

theorem pilot_prime_1159843 : Nat.Prime 1159843 := prime_cert%
  [small {2; 3; 17; 83; 137},
   pock (1159843, 3, 2 * 3 * 17 * 83 * 137)]

theorem pilot_prime_1182403 : Nat.Prime 1182403 := prime_cert%
  [small {2; 3; 13; 31; 163},
   pock (1182403, 2, 2 * 3 ^ 2 * 13 * 31 * 163)]

theorem pilot_prime_1204243 : Nat.Prime 1204243 := prime_cert%
  [small {2; 3; 13; 31; 83},
   pock (15439, 3, 2 * 3 * 31 * 83),
   pock (1204243, 5, 2 * 3 * 13 * 15439)]

theorem pilot_prime_1226803 : Nat.Prime 1226803 := prime_cert%
  [small {2; 3; 41; 277},
   pock (4987, 2, 2 * 3 ^ 2 * 277),
   pock (1226803, 2, 2 * 3 * 41 * 4987)]

theorem pilot_prime_1249363 : Nat.Prime 1249363 := prime_cert%
  [small {2; 3; 31; 2239},
   pock (1249363, 3, 2 * 3 ^ 2 * 31 * 2239)]

theorem pilot_prime_1271827 : Nat.Prime 1271827 := prime_cert%
  [small {2; 3; 23},
   pock (70657, 7, 2 ^ 10 * 3 * 23),
   pock (1271827, 3, 2 * 3 ^ 2 * 70657)]

theorem pilot_prime_1294339 : Nat.Prime 1294339 := prime_cert%
  [small {2; 3; 13; 17; 61},
   pock (8297, 3, 2 ^ 3 * 17 * 61),
   pock (215723, 5, 2 * 13 * 8297),
   pock (1294339, 2, 2 * 3 * 215723)]

theorem pilot_prime_1316899 : Nat.Prime 1316899 := prime_cert%
  [small {2; 3; 11; 739},
   pock (1316899, 2, 2 * 3 ^ 4 * 11 * 739)]

theorem pilot_prime_1339411 : Nat.Prime 1339411 := prime_cert%
  [small {2; 3; 5; 7; 1063},
   pock (44647, 5, 2 * 3 * 7 * 1063),
   pock (1339411, 2, 2 * 3 * 5 * 44647)]

theorem pilot_prime_1361827 : Nat.Prime 1361827 := prime_cert%
  [small {2; 3; 467},
   pock (25219, 2, 2 * 3 ^ 3 * 467),
   pock (1361827, 2, 2 * 3 ^ 3 * 25219)]

theorem pilot_prime_1384387 : Nat.Prime 1384387 := prime_cert%
  [small {2; 3; 179; 1289},
   pock (1384387, 2, 2 * 3 * 179 * 1289)]

theorem pilot_prime_1406947 : Nat.Prime 1406947 := prime_cert%
  [small {2; 3; 227; 1033},
   pock (1406947, 2, 2 * 3 * 227 * 1033)]

theorem pilot_prime_1429507 : Nat.Prime 1429507 := prime_cert%
  [small {2; 3; 13; 41; 149},
   pock (1429507, 7, 2 * 3 ^ 2 * 13 * 41 * 149)]

theorem pilot_prime_1451539 : Nat.Prime 1451539 := prime_cert%
  [small {2; 3; 5; 11; 733},
   pock (7331, 2, 2 * 5 * 733),
   pock (1451539, 10, 2 * 3 ^ 2 * 11 * 7331)]

theorem pilot_prime_1474003 : Nat.Prime 1474003 := prime_cert%
  [small {2; 3; 7; 17; 43},
   pock (4817, 3, 2 ^ 4 * 7 * 43),
   pock (1474003, 2, 2 * 3 ^ 2 * 17 * 4817)]

theorem pilot_prime_1496563 : Nat.Prime 1496563 := prime_cert%
  [small {2; 3; 31; 149},
   pock (249427, 2, 2 * 3 ^ 3 * 31 * 149),
   pock (1496563, 3, 2 * 3 * 249427)]

theorem pilot_prime_1519123 : Nat.Prime 1519123 := prime_cert%
  [small {2; 3; 7; 11; 137},
   pock (23017, 5, 2 ^ 3 * 3 * 7 * 137),
   pock (1519123, 3, 2 * 3 * 11 * 23017)]

theorem pilot_prime_1541539 : Nat.Prime 1541539 := prime_cert%
  [small {2; 3; 7; 2039},
   pock (28547, 2, 2 * 7 * 2039),
   pock (1541539, 2, 2 * 3 ^ 3 * 28547)]

theorem pilot_prime_1563811 : Nat.Prime 1563811 := prime_cert%
  [small {2; 3; 5; 67; 389},
   pock (52127, 5, 2 * 67 * 389),
   pock (1563811, 2, 2 * 3 * 5 * 52127)]

theorem pilot_prime_1586371 : Nat.Prime 1586371 := prime_cert%
  [small {2; 3; 5; 7; 1259},
   pock (52879, 3, 2 * 3 * 7 * 1259),
   pock (1586371, 2, 2 * 3 * 5 * 52879)]

theorem pilot_prime_1608883 : Nat.Prime 1608883 := prime_cert%
  [small {2; 3; 11; 19; 1283},
   pock (1608883, 3, 2 * 3 * 11 * 19 * 1283)]

theorem pilot_prime_1631299 : Nat.Prime 1631299 := prime_cert%
  [small {2; 3; 5; 23; 197},
   pock (11821, 2, 2 ^ 2 * 3 * 5 * 197),
   pock (1631299, 3, 2 * 3 * 23 * 11821)]

theorem pilot_prime_1653763 : Nat.Prime 1653763 := prime_cert%
  [small {2; 3; 11; 29},
   pock (25057, 5, 2 ^ 5 * 3 ^ 3 * 29),
   pock (1653763, 3, 2 * 3 * 11 * 25057)]

theorem pilot_prime_1676083 : Nat.Prime 1676083 := prime_cert%
  [small {2; 3; 409; 683},
   pock (1676083, 5, 2 * 3 * 409 * 683)]

theorem pilot_prime_1698643 : Nat.Prime 1698643 := prime_cert%
  [small {2; 3; 11; 23; 373},
   pock (1698643, 2, 2 * 3 ^ 2 * 11 * 23 * 373)]

theorem pilot_prime_1721011 : Nat.Prime 1721011 := prime_cert%
  [small {2; 3; 5; 59},
   pock (3187, 2, 2 * 3 ^ 3 * 59),
   pock (57367, 3, 2 * 3 ^ 2 * 3187),
   pock (1721011, 2, 2 * 3 * 5 * 57367)]

theorem pilot_prime_1743523 : Nat.Prime 1743523 := prime_cert%
  [small {2; 3; 11; 13; 127},
   pock (26417, 3, 2 ^ 4 * 13 * 127),
   pock (1743523, 2, 2 * 3 * 11 * 26417)]

theorem pilot_prime_1765987 : Nat.Prime 1765987 := prime_cert%
  [small {2; 3; 23; 67; 191},
   pock (1765987, 2, 2 * 3 * 23 * 67 * 191)]

theorem pilot_prime_1788547 : Nat.Prime 1788547 := prime_cert%
  [small {2; 3; 19; 29; 541},
   pock (1788547, 2, 2 * 3 * 19 * 29 * 541)]

theorem pilot_prime_1811107 : Nat.Prime 1811107 := prime_cert%
  [small {2; 3; 11; 127},
   pock (3049, 11, 2 ^ 3 * 3 * 127),
   pock (1811107, 5, 2 * 3 ^ 3 * 11 * 3049)]

theorem pilot_prime_1833571 : Nat.Prime 1833571 := prime_cert%
  [small {2; 3; 5; 7; 97},
   pock (6791, 7, 2 * 5 * 7 * 97),
   pock (1833571, 12, 2 * 3 ^ 3 * 5 * 6791)]

theorem pilot_prime_1856083 : Nat.Prime 1856083 := prime_cert%
  [small {2; 3; 11; 71},
   pock (4357, 2, 2 ^ 2 * 3 ^ 2 * 11 ^ 2),
   pock (1856083, 2, 2 * 3 * 71 * 4357)]

theorem pilot_prime_1878451 : Nat.Prime 1878451 := prime_cert%
  [small {2; 3; 5; 7; 1789},
   pock (1878451, 2, 2 * 3 * 5 ^ 2 * 7 * 1789)]

theorem pilot_prime_1900867 : Nat.Prime 1900867 := prime_cert%
  [small {2; 3; 11; 83; 347},
   pock (1900867, 2, 2 * 3 * 11 * 83 * 347)]

theorem pilot_prime_1923139 : Nat.Prime 1923139 := prime_cert%
  [small {2; 3; 7; 13; 587},
   pock (15263, 5, 2 * 13 * 587),
   pock (1923139, 2, 2 * 3 ^ 2 * 7 * 15263)]

theorem pilot_prime_1945651 : Nat.Prime 1945651 := prime_cert%
  [small {2; 3; 5; 7; 17; 109},
   pock (1945651, 7, 2 * 3 * 5 ^ 2 * 7 * 17 * 109)]

theorem pilot_prime_1968163 : Nat.Prime 1968163 := prime_cert%
  [small {2; 3; 5; 7; 11; 71},
   pock (46861, 6, 2 ^ 2 * 3 * 5 * 11 * 71),
   pock (1968163, 2, 2 * 3 * 7 * 46861)]

theorem pilot_prime_1990579 : Nat.Prime 1990579 := prime_cert%
  [small {2; 3; 5; 7; 23; 103},
   pock (3221, 10, 2 ^ 2 * 5 * 7 * 23),
   pock (1990579, 2, 2 * 3 * 103 * 3221)]

theorem pilot_prime_2013043 : Nat.Prime 2013043 := prime_cert%
  [small {2; 3; 227; 739},
   pock (335507, 2, 2 * 227 * 739),
   pock (2013043, 5, 2 * 3 * 335507)]

theorem pilot_prime_2035507 : Nat.Prime 2035507 := prime_cert%
  [small {2; 3; 5; 11; 257},
   pock (30841, 7, 2 ^ 3 * 3 * 5 * 257),
   pock (2035507, 2, 2 * 3 * 11 * 30841)]

theorem pilot_prime_2058019 : Nat.Prime 2058019 := prime_cert%
  [small {2; 3; 61; 937},
   pock (5623, 5, 2 * 3 * 937),
   pock (2058019, 2, 2 * 3 * 61 * 5623)]

theorem pilot_prime_2080531 : Nat.Prime 2080531 := prime_cert%
  [small {2; 3; 5; 107},
   pock (5779, 2, 2 * 3 ^ 3 * 107),
   pock (23117, 2, 2 ^ 2 * 5779),
   pock (2080531, 2, 2 * 3 ^ 2 * 5 * 23117)]

theorem pilot_prime_2102851 : Nat.Prime 2102851 := prime_cert%
  [small {2; 3; 5; 73},
   pock (4673, 3, 2 ^ 6 * 73),
   pock (2102851, 2, 2 * 3 ^ 2 * 5 ^ 2 * 4673)]

theorem pilot_prime_2125411 : Nat.Prime 2125411 := prime_cert%
  [small {2; 3; 5; 7; 29; 349},
   pock (2125411, 2, 2 * 3 * 5 * 7 * 29 * 349)]

theorem pilot_prime_2147923 : Nat.Prime 2147923 := prime_cert%
  [small {2; 3; 7; 947},
   pock (17047, 3, 2 * 3 ^ 2 * 947),
   pock (2147923, 3, 2 * 3 ^ 2 * 7 * 17047)]

theorem pilot_prime_2170387 : Nat.Prime 2170387 := prime_cert%
  [small {2; 3; 157},
   pock (120577, 5, 2 ^ 8 * 3 * 157),
   pock (2170387, 3, 2 * 3 ^ 2 * 120577)]

theorem pilot_prime_2192947 : Nat.Prime 2192947 := prime_cert%
  [small {2; 3; 7; 11; 113},
   pock (7459, 2, 2 * 3 * 11 * 113),
   pock (2192947, 2, 2 * 3 * 7 ^ 2 * 7459)]

theorem pilot_prime_2214691 : Nat.Prime 2214691 := prime_cert%
  [small {2; 3; 5; 7; 659},
   pock (5273, 3, 2 ^ 3 * 659),
   pock (73823, 5, 2 * 7 * 5273),
   pock (2214691, 2, 2 * 3 * 5 * 73823)]

theorem pilot_prime_2237107 : Nat.Prime 2237107 := prime_cert%
  [small {2; 3; 47; 661},
   pock (7933, 2, 2 ^ 2 * 3 * 661),
   pock (2237107, 2, 2 * 3 * 47 * 7933)]

theorem pilot_prime_2259571 : Nat.Prime 2259571 := prime_cert%
  [small {2; 3; 5; 109; 691},
   pock (2259571, 10, 2 * 3 * 5 * 109 * 691)]

theorem pilot_prime_2281987 : Nat.Prime 2281987 := prime_cert%
  [small {2; 3; 7; 503},
   pock (6037, 5, 2 ^ 2 * 3 * 503),
   pock (2281987, 2, 2 * 3 ^ 3 * 7 * 6037)]

theorem pilot_prime_2304451 : Nat.Prime 2304451 := prime_cert%
  [small {2; 3; 5; 569},
   pock (2304451, 2, 2 * 3 ^ 4 * 5 ^ 2 * 569)]

theorem pilot_prime_2326963 : Nat.Prime 2326963 := prime_cert%
  [small {2; 3; 11; 13; 113},
   pock (35257, 7, 2 ^ 3 * 3 * 13 * 113),
   pock (2326963, 2, 2 * 3 * 11 * 35257)]

theorem pilot_prime_2349091 : Nat.Prime 2349091 := prime_cert%
  [small {2; 3; 5; 43; 607},
   pock (2349091, 12, 2 * 3 ^ 2 * 5 * 43 * 607)]

theorem pilot_prime_2371651 : Nat.Prime 2371651 := prime_cert%
  [small {2; 3; 5; 97; 163},
   pock (2371651, 7, 2 * 3 * 5 ^ 2 * 97 * 163)]

theorem pilot_prime_2394163 : Nat.Prime 2394163 := prime_cert%
  [small {2; 3; 7; 23; 59},
   pock (5783, 7, 2 * 7 ^ 2 * 59),
   pock (2394163, 2, 2 * 3 ^ 2 * 23 * 5783)]

theorem pilot_prime_2416243 : Nat.Prime 2416243 := prime_cert%
  [small {2; 3; 23; 1459},
   pock (17509, 2, 2 ^ 2 * 3 * 1459),
   pock (2416243, 2, 2 * 3 * 23 * 17509)]

theorem pilot_prime_2438563 : Nat.Prime 2438563 := prime_cert%
  [small {2; 3; 5; 7; 2903},
   pock (58061, 3, 2 ^ 2 * 5 * 2903),
   pock (2438563, 2, 2 * 3 * 7 * 58061)]

theorem pilot_prime_2460883 : Nat.Prime 2460883 := prime_cert%
  [small {2; 3; 29; 2357},
   pock (14143, 3, 2 * 3 * 2357),
   pock (2460883, 2, 2 * 3 * 29 * 14143)]

theorem pilot_prime_2483059 : Nat.Prime 2483059 := prime_cert%
  [small {2; 3; 421; 983},
   pock (2483059, 3, 2 * 3 * 421 * 983)]

theorem pilot_prime_2505379 : Nat.Prime 2505379 := prime_cert%
  [small {2; 3; 19; 41; 67},
   pock (21977, 3, 2 ^ 3 * 41 * 67),
   pock (2505379, 3, 2 * 3 * 19 * 21977)]

theorem pilot_prime_2527939 : Nat.Prime 2527939 := prime_cert%
  [small {2; 3; 7; 1433},
   pock (20063, 5, 2 * 7 * 1433),
   pock (2527939, 2, 2 * 3 ^ 2 * 7 * 20063)]

theorem pilot_prime_2550403 : Nat.Prime 2550403 := prime_cert%
  [small {2; 3; 89; 199},
   pock (141689, 3, 2 ^ 3 * 89 * 199),
   pock (2550403, 2, 2 * 3 ^ 2 * 141689)]

theorem pilot_prime_2572483 : Nat.Prime 2572483 := prime_cert%
  [small {2; 3; 7; 11; 29},
   pock (38977, 5, 2 ^ 6 * 3 * 7 * 29),
   pock (2572483, 2, 2 * 3 * 11 * 38977)]

theorem pilot_prime_2594947 : Nat.Prime 2594947 := prime_cert%
  [small {2; 3; 5; 61; 709},
   pock (432491, 2, 2 * 5 * 61 * 709),
   pock (2594947, 3, 2 * 3 * 432491)]

theorem pilot_prime_2617411 : Nat.Prime 2617411 := prime_cert%
  [small {2; 3; 5; 43; 2029},
   pock (2617411, 14, 2 * 3 * 5 * 43 * 2029)]

theorem pilot_prime_2639971 : Nat.Prime 2639971 := prime_cert%
  [small {2; 3; 5; 13; 47},
   pock (7333, 6, 2 ^ 2 * 3 * 13 * 47),
   pock (29333, 2, 2 ^ 2 * 7333),
   pock (2639971, 2, 2 * 3 ^ 2 * 5 * 29333)]

theorem pilot_prime_2662339 : Nat.Prime 2662339 := prime_cert%
  [small {2; 3; 7; 13; 23; 53},
   pock (63389, 2, 2 ^ 2 * 13 * 23 * 53),
   pock (2662339, 2, 2 * 3 * 7 * 63389)]

theorem pilot_prime_2684707 : Nat.Prime 2684707 := prime_cert%
  [small {2; 3; 5; 19; 157},
   pock (447451, 2, 2 * 3 * 5 ^ 2 * 19 * 157),
   pock (2684707, 2, 2 * 3 * 447451)]

theorem pilot_prime_2706787 : Nat.Prime 2706787 := prime_cert%
  [small {2; 3; 37; 127},
   pock (18797, 3, 2 ^ 2 * 37 * 127),
   pock (150377, 3, 2 ^ 3 * 18797),
   pock (2706787, 3, 2 * 3 ^ 2 * 150377)]

theorem c3_0_0 : Offers 100000 48000 56000 (3:Fin 8) 1619413 1747413 := single 100000 48000 56000 150067 (3:Fin 8) pilot_prime_150067 (by decide) (by decide) (by decide)
theorem c3_1_1 : Offers 100000 48000 56000 (3:Fin 8) 1745077 1873077 := single 100000 48000 56000 172243 (3:Fin 8) pilot_prime_172243 (by decide) (by decide) (by decide)
theorem c3_0_1 : Offers 100000 48000 56000 (3:Fin 8) 1619413 1873077 := join c3_0_0 c3_1_1 (by decide) (by decide) (by decide)
theorem c3_2_2 : Offers 100000 48000 56000 (3:Fin 8) 1872373 2000373 := single 100000 48000 56000 194707 (3:Fin 8) pilot_prime_194707 (by decide) (by decide) (by decide)
theorem c3_3_3 : Offers 100000 48000 56000 (3:Fin 8) 1999941 2127941 := single 100000 48000 56000 217219 (3:Fin 8) pilot_prime_217219 (by decide) (by decide) (by decide)
theorem c3_2_3 : Offers 100000 48000 56000 (3:Fin 8) 1872373 2127941 := join c3_2_2 c3_3_3 (by decide) (by decide) (by decide)
theorem c3_0_3 : Offers 100000 48000 56000 (3:Fin 8) 1619413 2127941 := join c3_0_1 c3_2_3 (by decide) (by decide) (by decide)
theorem c3_4_4 : Offers 100000 48000 56000 (3:Fin 8) 2127781 2255781 := single 100000 48000 56000 239779 (3:Fin 8) pilot_prime_239779 (by decide) (by decide) (by decide)
theorem c3_5_5 : Offers 100000 48000 56000 (3:Fin 8) 2254533 2382533 := single 100000 48000 56000 262147 (3:Fin 8) pilot_prime_262147 (by decide) (by decide) (by decide)
theorem c3_4_5 : Offers 100000 48000 56000 (3:Fin 8) 2127781 2382533 := join c3_4_4 c3_5_5 (by decide) (by decide) (by decide)
theorem c3_6_6 : Offers 100000 48000 56000 (3:Fin 8) 2382373 2510373 := single 100000 48000 56000 284707 (3:Fin 8) pilot_prime_284707 (by decide) (by decide) (by decide)
theorem c3_7_7 : Offers 100000 48000 56000 (3:Fin 8) 2510213 2638213 := single 100000 48000 56000 307267 (3:Fin 8) pilot_prime_307267 (by decide) (by decide) (by decide)
theorem c3_6_7 : Offers 100000 48000 56000 (3:Fin 8) 2382373 2638213 := join c3_6_6 c3_7_7 (by decide) (by decide) (by decide)
theorem c3_4_7 : Offers 100000 48000 56000 (3:Fin 8) 2127781 2638213 := join c3_4_5 c3_6_7 (by decide) (by decide) (by decide)
theorem c3_0_7 : Offers 100000 48000 56000 (3:Fin 8) 1619413 2638213 := join c3_0_3 c3_4_7 (by decide) (by decide) (by decide)
theorem c3_8_8 : Offers 100000 48000 56000 (3:Fin 8) 2637781 2765781 := single 100000 48000 56000 329779 (3:Fin 8) pilot_prime_329779 (by decide) (by decide) (by decide)
theorem c3_9_9 : Offers 100000 48000 56000 (3:Fin 8) 2762901 2890901 := single 100000 48000 56000 351859 (3:Fin 8) pilot_prime_351859 (by decide) (by decide) (by decide)
theorem c3_8_9 : Offers 100000 48000 56000 (3:Fin 8) 2637781 2890901 := join c3_8_8 c3_9_9 (by decide) (by decide) (by decide)
theorem c3_10_10 : Offers 100000 48000 56000 (3:Fin 8) 2888837 3016837 := single 100000 48000 56000 374083 (3:Fin 8) pilot_prime_374083 (by decide) (by decide) (by decide)
theorem c3_11_11 : Offers 100000 48000 56000 (3:Fin 8) 3016133 3144133 := single 100000 48000 56000 396547 (3:Fin 8) pilot_prime_396547 (by decide) (by decide) (by decide)
theorem c3_10_11 : Offers 100000 48000 56000 (3:Fin 8) 2888837 3144133 := join c3_10_10 c3_11_11 (by decide) (by decide) (by decide)
theorem c3_8_11 : Offers 100000 48000 56000 (3:Fin 8) 2637781 3144133 := join c3_8_9 c3_10_11 (by decide) (by decide) (by decide)
theorem c3_12_12 : Offers 100000 48000 56000 (3:Fin 8) 3143701 3271701 := single 100000 48000 56000 419059 (3:Fin 8) pilot_prime_419059 (by decide) (by decide) (by decide)
theorem c3_13_13 : Offers 100000 48000 56000 (3:Fin 8) 3271541 3399541 := single 100000 48000 56000 441619 (3:Fin 8) pilot_prime_441619 (by decide) (by decide) (by decide)
theorem c3_12_13 : Offers 100000 48000 56000 (3:Fin 8) 3143701 3399541 := join c3_12_12 c3_13_13 (by decide) (by decide) (by decide)
theorem c3_14_14 : Offers 100000 48000 56000 (3:Fin 8) 3399109 3527109 := single 100000 48000 56000 464131 (3:Fin 8) pilot_prime_464131 (by decide) (by decide) (by decide)
theorem c3_12_14 : Offers 100000 48000 56000 (3:Fin 8) 3143701 3527109 := join c3_12_13 c3_14_14 (by decide) (by decide) (by decide)
theorem c3_8_14 : Offers 100000 48000 56000 (3:Fin 8) 2637781 3527109 := join c3_8_11 c3_12_14 (by decide) (by decide) (by decide)
theorem c3_0_14 : Offers 100000 48000 56000 (3:Fin 8) 1619413 3527109 := join c3_0_7 c3_8_14 (by decide) (by decide) (by decide)
theorem c3_15_15 : Offers 100000 48000 56000 (3:Fin 8) 3526677 3654677 := single 100000 48000 56000 486643 (3:Fin 8) pilot_prime_486643 (by decide) (by decide) (by decide)
theorem c3_16_16 : Offers 100000 48000 56000 (3:Fin 8) 3654517 3782517 := single 100000 48000 56000 509203 (3:Fin 8) pilot_prime_509203 (by decide) (by decide) (by decide)
theorem c3_15_16 : Offers 100000 48000 56000 (3:Fin 8) 3526677 3782517 := join c3_15_15 c3_16_16 (by decide) (by decide) (by decide)
theorem c3_17_17 : Offers 100000 48000 56000 (3:Fin 8) 3781813 3909813 := single 100000 48000 56000 531667 (3:Fin 8) pilot_prime_531667 (by decide) (by decide) (by decide)
theorem c3_18_18 : Offers 100000 48000 56000 (3:Fin 8) 3909381 4037381 := single 100000 48000 56000 554179 (3:Fin 8) pilot_prime_554179 (by decide) (by decide) (by decide)
theorem c3_17_18 : Offers 100000 48000 56000 (3:Fin 8) 3781813 4037381 := join c3_17_17 c3_18_18 (by decide) (by decide) (by decide)
theorem c3_15_18 : Offers 100000 48000 56000 (3:Fin 8) 3526677 4037381 := join c3_15_16 c3_17_18 (by decide) (by decide) (by decide)
theorem c3_19_19 : Offers 100000 48000 56000 (3:Fin 8) 4037221 4165221 := single 100000 48000 56000 576739 (3:Fin 8) pilot_prime_576739 (by decide) (by decide) (by decide)
theorem c3_20_20 : Offers 100000 48000 56000 (3:Fin 8) 4164789 4292789 := single 100000 48000 56000 599251 (3:Fin 8) pilot_prime_599251 (by decide) (by decide) (by decide)
theorem c3_19_20 : Offers 100000 48000 56000 (3:Fin 8) 4037221 4292789 := join c3_19_19 c3_20_20 (by decide) (by decide) (by decide)
theorem c3_21_21 : Offers 100000 48000 56000 (3:Fin 8) 4291541 4419541 := single 100000 48000 56000 621619 (3:Fin 8) pilot_prime_621619 (by decide) (by decide) (by decide)
theorem c3_19_21 : Offers 100000 48000 56000 (3:Fin 8) 4037221 4419541 := join c3_19_20 c3_21_21 (by decide) (by decide) (by decide)
theorem c3_15_21 : Offers 100000 48000 56000 (3:Fin 8) 3526677 4419541 := join c3_15_18 c3_19_21 (by decide) (by decide) (by decide)
theorem c3_22_22 : Offers 100000 48000 56000 (3:Fin 8) 4419109 4547109 := single 100000 48000 56000 644131 (3:Fin 8) pilot_prime_644131 (by decide) (by decide) (by decide)
theorem c3_23_23 : Offers 100000 48000 56000 (3:Fin 8) 4546677 4674677 := single 100000 48000 56000 666643 (3:Fin 8) pilot_prime_666643 (by decide) (by decide) (by decide)
theorem c3_22_23 : Offers 100000 48000 56000 (3:Fin 8) 4419109 4674677 := join c3_22_22 c3_23_23 (by decide) (by decide) (by decide)
theorem c3_24_24 : Offers 100000 48000 56000 (3:Fin 8) 4673973 4801973 := single 100000 48000 56000 689107 (3:Fin 8) pilot_prime_689107 (by decide) (by decide) (by decide)
theorem c3_25_25 : Offers 100000 48000 56000 (3:Fin 8) 4800997 4928997 := single 100000 48000 56000 711523 (3:Fin 8) pilot_prime_711523 (by decide) (by decide) (by decide)
theorem c3_24_25 : Offers 100000 48000 56000 (3:Fin 8) 4673973 4928997 := join c3_24_24 c3_25_25 (by decide) (by decide) (by decide)
theorem c3_22_25 : Offers 100000 48000 56000 (3:Fin 8) 4419109 4928997 := join c3_22_23 c3_24_25 (by decide) (by decide) (by decide)
theorem c3_26_26 : Offers 100000 48000 56000 (3:Fin 8) 4928021 5056021 := single 100000 48000 56000 733939 (3:Fin 8) pilot_prime_733939 (by decide) (by decide) (by decide)
theorem c3_27_27 : Offers 100000 48000 56000 (3:Fin 8) 5055317 5183317 := single 100000 48000 56000 756403 (3:Fin 8) pilot_prime_756403 (by decide) (by decide) (by decide)
theorem c3_26_27 : Offers 100000 48000 56000 (3:Fin 8) 4928021 5183317 := join c3_26_26 c3_27_27 (by decide) (by decide) (by decide)
theorem c3_28_28 : Offers 100000 48000 56000 (3:Fin 8) 5183157 5311157 := single 100000 48000 56000 778963 (3:Fin 8) pilot_prime_778963 (by decide) (by decide) (by decide)
theorem c3_26_28 : Offers 100000 48000 56000 (3:Fin 8) 4928021 5311157 := join c3_26_27 c3_28_28 (by decide) (by decide) (by decide)
theorem c3_22_28 : Offers 100000 48000 56000 (3:Fin 8) 4419109 5311157 := join c3_22_25 c3_26_28 (by decide) (by decide) (by decide)
theorem c3_15_28 : Offers 100000 48000 56000 (3:Fin 8) 3526677 5311157 := join c3_15_21 c3_22_28 (by decide) (by decide) (by decide)
theorem c3_0_28 : Offers 100000 48000 56000 (3:Fin 8) 1619413 5311157 := join c3_0_14 c3_15_28 (by decide) (by decide) (by decide)
theorem c3_29_29 : Offers 100000 48000 56000 (3:Fin 8) 5310181 5438181 := single 100000 48000 56000 801379 (3:Fin 8) pilot_prime_801379 (by decide) (by decide) (by decide)
theorem c3_30_30 : Offers 100000 48000 56000 (3:Fin 8) 5437477 5565477 := single 100000 48000 56000 823843 (3:Fin 8) pilot_prime_823843 (by decide) (by decide) (by decide)
theorem c3_29_30 : Offers 100000 48000 56000 (3:Fin 8) 5310181 5565477 := join c3_29_29 c3_30_30 (by decide) (by decide) (by decide)
theorem c3_31_31 : Offers 100000 48000 56000 (3:Fin 8) 5565317 5693317 := single 100000 48000 56000 846403 (3:Fin 8) pilot_prime_846403 (by decide) (by decide) (by decide)
theorem c3_32_32 : Offers 100000 48000 56000 (3:Fin 8) 5692613 5820613 := single 100000 48000 56000 868867 (3:Fin 8) pilot_prime_868867 (by decide) (by decide) (by decide)
theorem c3_31_32 : Offers 100000 48000 56000 (3:Fin 8) 5565317 5820613 := join c3_31_31 c3_32_32 (by decide) (by decide) (by decide)
theorem c3_29_32 : Offers 100000 48000 56000 (3:Fin 8) 5310181 5820613 := join c3_29_30 c3_31_32 (by decide) (by decide) (by decide)
theorem c3_33_33 : Offers 100000 48000 56000 (3:Fin 8) 5820453 5948453 := single 100000 48000 56000 891427 (3:Fin 8) pilot_prime_891427 (by decide) (by decide) (by decide)
theorem c3_34_34 : Offers 100000 48000 56000 (3:Fin 8) 5942853 6070853 := single 100000 48000 56000 913027 (3:Fin 8) pilot_prime_913027 (by decide) (by decide) (by decide)
theorem c3_33_34 : Offers 100000 48000 56000 (3:Fin 8) 5820453 6070853 := join c3_33_33 c3_34_34 (by decide) (by decide) (by decide)
theorem c3_35_35 : Offers 100000 48000 56000 (3:Fin 8) 6070693 6198693 := single 100000 48000 56000 935587 (3:Fin 8) pilot_prime_935587 (by decide) (by decide) (by decide)
theorem c3_36_36 : Offers 100000 48000 56000 (3:Fin 8) 6197989 6325989 := single 100000 48000 56000 958051 (3:Fin 8) pilot_prime_958051 (by decide) (by decide) (by decide)
theorem c3_35_36 : Offers 100000 48000 56000 (3:Fin 8) 6070693 6325989 := join c3_35_35 c3_36_36 (by decide) (by decide) (by decide)
theorem c3_33_36 : Offers 100000 48000 56000 (3:Fin 8) 5820453 6325989 := join c3_33_34 c3_35_36 (by decide) (by decide) (by decide)
theorem c3_29_36 : Offers 100000 48000 56000 (3:Fin 8) 5310181 6325989 := join c3_29_32 c3_33_36 (by decide) (by decide) (by decide)
theorem c3_37_37 : Offers 100000 48000 56000 (3:Fin 8) 6323381 6451381 := single 100000 48000 56000 980179 (3:Fin 8) pilot_prime_980179 (by decide) (by decide) (by decide)
theorem c3_38_38 : Offers 100000 48000 56000 (3:Fin 8) 6451221 6579221 := single 100000 48000 56000 1002739 (3:Fin 8) pilot_prime_1002739 (by decide) (by decide) (by decide)
theorem c3_37_38 : Offers 100000 48000 56000 (3:Fin 8) 6323381 6579221 := join c3_37_37 c3_38_38 (by decide) (by decide) (by decide)
theorem c3_39_39 : Offers 100000 48000 56000 (3:Fin 8) 6578517 6706517 := single 100000 48000 56000 1025203 (3:Fin 8) pilot_prime_1025203 (by decide) (by decide) (by decide)
theorem c3_40_40 : Offers 100000 48000 56000 (3:Fin 8) 6706357 6834357 := single 100000 48000 56000 1047763 (3:Fin 8) pilot_prime_1047763 (by decide) (by decide) (by decide)
theorem c3_39_40 : Offers 100000 48000 56000 (3:Fin 8) 6578517 6834357 := join c3_39_39 c3_40_40 (by decide) (by decide) (by decide)
theorem c3_37_40 : Offers 100000 48000 56000 (3:Fin 8) 6323381 6834357 := join c3_37_38 c3_39_40 (by decide) (by decide) (by decide)
theorem c3_41_41 : Offers 100000 48000 56000 (3:Fin 8) 6834197 6962197 := single 100000 48000 56000 1070323 (3:Fin 8) pilot_prime_1070323 (by decide) (by decide) (by decide)
theorem c3_42_42 : Offers 100000 48000 56000 (3:Fin 8) 6960677 7088677 := single 100000 48000 56000 1092643 (3:Fin 8) pilot_prime_1092643 (by decide) (by decide) (by decide)
theorem c3_41_42 : Offers 100000 48000 56000 (3:Fin 8) 6834197 7088677 := join c3_41_41 c3_42_42 (by decide) (by decide) (by decide)
theorem c3_43_43 : Offers 100000 48000 56000 (3:Fin 8) 7087429 7215429 := single 100000 48000 56000 1115011 (3:Fin 8) pilot_prime_1115011 (by decide) (by decide) (by decide)
theorem c3_41_43 : Offers 100000 48000 56000 (3:Fin 8) 6834197 7215429 := join c3_41_42 c3_43_43 (by decide) (by decide) (by decide)
theorem c3_37_43 : Offers 100000 48000 56000 (3:Fin 8) 6323381 7215429 := join c3_37_40 c3_41_43 (by decide) (by decide) (by decide)
theorem c3_29_43 : Offers 100000 48000 56000 (3:Fin 8) 5310181 7215429 := join c3_29_36 c3_37_43 (by decide) (by decide) (by decide)
theorem c3_44_44 : Offers 100000 48000 56000 (3:Fin 8) 7214453 7342453 := single 100000 48000 56000 1137427 (3:Fin 8) pilot_prime_1137427 (by decide) (by decide) (by decide)
theorem c3_45_45 : Offers 100000 48000 56000 (3:Fin 8) 7341477 7469477 := single 100000 48000 56000 1159843 (3:Fin 8) pilot_prime_1159843 (by decide) (by decide) (by decide)
theorem c3_44_45 : Offers 100000 48000 56000 (3:Fin 8) 7214453 7469477 := join c3_44_44 c3_45_45 (by decide) (by decide) (by decide)
theorem c3_46_46 : Offers 100000 48000 56000 (3:Fin 8) 7469317 7597317 := single 100000 48000 56000 1182403 (3:Fin 8) pilot_prime_1182403 (by decide) (by decide) (by decide)
theorem c3_47_47 : Offers 100000 48000 56000 (3:Fin 8) 7593077 7721077 := single 100000 48000 56000 1204243 (3:Fin 8) pilot_prime_1204243 (by decide) (by decide) (by decide)
theorem c3_46_47 : Offers 100000 48000 56000 (3:Fin 8) 7469317 7721077 := join c3_46_46 c3_47_47 (by decide) (by decide) (by decide)
theorem c3_44_47 : Offers 100000 48000 56000 (3:Fin 8) 7214453 7721077 := join c3_44_45 c3_46_47 (by decide) (by decide) (by decide)
theorem c3_48_48 : Offers 100000 48000 56000 (3:Fin 8) 7720917 7848917 := single 100000 48000 56000 1226803 (3:Fin 8) pilot_prime_1226803 (by decide) (by decide) (by decide)
theorem c3_49_49 : Offers 100000 48000 56000 (3:Fin 8) 7848757 7976757 := single 100000 48000 56000 1249363 (3:Fin 8) pilot_prime_1249363 (by decide) (by decide) (by decide)
theorem c3_48_49 : Offers 100000 48000 56000 (3:Fin 8) 7720917 7976757 := join c3_48_48 c3_49_49 (by decide) (by decide) (by decide)
theorem c3_50_50 : Offers 100000 48000 56000 (3:Fin 8) 7976053 8104053 := single 100000 48000 56000 1271827 (3:Fin 8) pilot_prime_1271827 (by decide) (by decide) (by decide)
theorem c3_48_50 : Offers 100000 48000 56000 (3:Fin 8) 7720917 8104053 := join c3_48_49 c3_50_50 (by decide) (by decide) (by decide)
theorem c3_44_50 : Offers 100000 48000 56000 (3:Fin 8) 7214453 8104053 := join c3_44_47 c3_48_50 (by decide) (by decide) (by decide)
theorem c3_51_51 : Offers 100000 48000 56000 (3:Fin 8) 8103621 8231621 := single 100000 48000 56000 1294339 (3:Fin 8) pilot_prime_1294339 (by decide) (by decide) (by decide)
theorem c3_52_52 : Offers 100000 48000 56000 (3:Fin 8) 8231461 8359461 := single 100000 48000 56000 1316899 (3:Fin 8) pilot_prime_1316899 (by decide) (by decide) (by decide)
theorem c3_51_52 : Offers 100000 48000 56000 (3:Fin 8) 8103621 8359461 := join c3_51_51 c3_52_52 (by decide) (by decide) (by decide)
theorem c3_53_53 : Offers 100000 48000 56000 (3:Fin 8) 8359029 8487029 := single 100000 48000 56000 1339411 (3:Fin 8) pilot_prime_1339411 (by decide) (by decide) (by decide)
theorem c3_54_54 : Offers 100000 48000 56000 (3:Fin 8) 8486053 8614053 := single 100000 48000 56000 1361827 (3:Fin 8) pilot_prime_1361827 (by decide) (by decide) (by decide)
theorem c3_53_54 : Offers 100000 48000 56000 (3:Fin 8) 8359029 8614053 := join c3_53_53 c3_54_54 (by decide) (by decide) (by decide)
theorem c3_51_54 : Offers 100000 48000 56000 (3:Fin 8) 8103621 8614053 := join c3_51_52 c3_53_54 (by decide) (by decide) (by decide)
theorem c3_55_55 : Offers 100000 48000 56000 (3:Fin 8) 8613893 8741893 := single 100000 48000 56000 1384387 (3:Fin 8) pilot_prime_1384387 (by decide) (by decide) (by decide)
theorem c3_56_56 : Offers 100000 48000 56000 (3:Fin 8) 8741733 8869733 := single 100000 48000 56000 1406947 (3:Fin 8) pilot_prime_1406947 (by decide) (by decide) (by decide)
theorem c3_55_56 : Offers 100000 48000 56000 (3:Fin 8) 8613893 8869733 := join c3_55_55 c3_56_56 (by decide) (by decide) (by decide)
theorem c3_57_57 : Offers 100000 48000 56000 (3:Fin 8) 8869573 8997573 := single 100000 48000 56000 1429507 (3:Fin 8) pilot_prime_1429507 (by decide) (by decide) (by decide)
theorem c3_55_57 : Offers 100000 48000 56000 (3:Fin 8) 8613893 8997573 := join c3_55_56 c3_57_57 (by decide) (by decide) (by decide)
theorem c3_51_57 : Offers 100000 48000 56000 (3:Fin 8) 8103621 8997573 := join c3_51_54 c3_55_57 (by decide) (by decide) (by decide)
theorem c3_44_57 : Offers 100000 48000 56000 (3:Fin 8) 7214453 8997573 := join c3_44_50 c3_51_57 (by decide) (by decide) (by decide)
theorem c3_29_57 : Offers 100000 48000 56000 (3:Fin 8) 5310181 8997573 := join c3_29_43 c3_44_57 (by decide) (by decide) (by decide)
theorem c3_0_57 : Offers 100000 48000 56000 (3:Fin 8) 1619413 8997573 := join c3_0_28 c3_29_57 (by decide) (by decide) (by decide)
theorem c3_58_58 : Offers 100000 48000 56000 (3:Fin 8) 8994421 9122421 := single 100000 48000 56000 1451539 (3:Fin 8) pilot_prime_1451539 (by decide) (by decide) (by decide)
theorem c3_59_59 : Offers 100000 48000 56000 (3:Fin 8) 9121717 9249717 := single 100000 48000 56000 1474003 (3:Fin 8) pilot_prime_1474003 (by decide) (by decide) (by decide)
theorem c3_58_59 : Offers 100000 48000 56000 (3:Fin 8) 8994421 9249717 := join c3_58_58 c3_59_59 (by decide) (by decide) (by decide)
theorem c3_60_60 : Offers 100000 48000 56000 (3:Fin 8) 9249557 9377557 := single 100000 48000 56000 1496563 (3:Fin 8) pilot_prime_1496563 (by decide) (by decide) (by decide)
theorem c3_61_61 : Offers 100000 48000 56000 (3:Fin 8) 9377397 9505397 := single 100000 48000 56000 1519123 (3:Fin 8) pilot_prime_1519123 (by decide) (by decide) (by decide)
theorem c3_60_61 : Offers 100000 48000 56000 (3:Fin 8) 9249557 9505397 := join c3_60_60 c3_61_61 (by decide) (by decide) (by decide)
theorem c3_58_61 : Offers 100000 48000 56000 (3:Fin 8) 8994421 9505397 := join c3_58_59 c3_60_61 (by decide) (by decide) (by decide)
theorem c3_62_62 : Offers 100000 48000 56000 (3:Fin 8) 9504421 9632421 := single 100000 48000 56000 1541539 (3:Fin 8) pilot_prime_1541539 (by decide) (by decide) (by decide)
theorem c3_63_63 : Offers 100000 48000 56000 (3:Fin 8) 9630629 9758629 := single 100000 48000 56000 1563811 (3:Fin 8) pilot_prime_1563811 (by decide) (by decide) (by decide)
theorem c3_62_63 : Offers 100000 48000 56000 (3:Fin 8) 9504421 9758629 := join c3_62_62 c3_63_63 (by decide) (by decide) (by decide)
theorem c3_64_64 : Offers 100000 48000 56000 (3:Fin 8) 9758469 9886469 := single 100000 48000 56000 1586371 (3:Fin 8) pilot_prime_1586371 (by decide) (by decide) (by decide)
theorem c3_65_65 : Offers 100000 48000 56000 (3:Fin 8) 9886037 10014037 := single 100000 48000 56000 1608883 (3:Fin 8) pilot_prime_1608883 (by decide) (by decide) (by decide)
theorem c3_64_65 : Offers 100000 48000 56000 (3:Fin 8) 9758469 10014037 := join c3_64_64 c3_65_65 (by decide) (by decide) (by decide)
theorem c3_62_65 : Offers 100000 48000 56000 (3:Fin 8) 9504421 10014037 := join c3_62_63 c3_64_65 (by decide) (by decide) (by decide)
theorem c3_58_65 : Offers 100000 48000 56000 (3:Fin 8) 8994421 10014037 := join c3_58_61 c3_62_65 (by decide) (by decide) (by decide)
theorem c3_66_66 : Offers 100000 48000 56000 (3:Fin 8) 10013061 10141061 := single 100000 48000 56000 1631299 (3:Fin 8) pilot_prime_1631299 (by decide) (by decide) (by decide)
theorem c3_67_67 : Offers 100000 48000 56000 (3:Fin 8) 10140357 10268357 := single 100000 48000 56000 1653763 (3:Fin 8) pilot_prime_1653763 (by decide) (by decide) (by decide)
theorem c3_66_67 : Offers 100000 48000 56000 (3:Fin 8) 10013061 10268357 := join c3_66_66 c3_67_67 (by decide) (by decide) (by decide)
theorem c3_68_68 : Offers 100000 48000 56000 (3:Fin 8) 10266837 10394837 := single 100000 48000 56000 1676083 (3:Fin 8) pilot_prime_1676083 (by decide) (by decide) (by decide)
theorem c3_69_69 : Offers 100000 48000 56000 (3:Fin 8) 10394677 10522677 := single 100000 48000 56000 1698643 (3:Fin 8) pilot_prime_1698643 (by decide) (by decide) (by decide)
theorem c3_68_69 : Offers 100000 48000 56000 (3:Fin 8) 10266837 10522677 := join c3_68_68 c3_69_69 (by decide) (by decide) (by decide)
theorem c3_66_69 : Offers 100000 48000 56000 (3:Fin 8) 10013061 10522677 := join c3_66_67 c3_68_69 (by decide) (by decide) (by decide)
theorem c3_70_70 : Offers 100000 48000 56000 (3:Fin 8) 10521429 10649429 := single 100000 48000 56000 1721011 (3:Fin 8) pilot_prime_1721011 (by decide) (by decide) (by decide)
theorem c3_71_71 : Offers 100000 48000 56000 (3:Fin 8) 10648997 10776997 := single 100000 48000 56000 1743523 (3:Fin 8) pilot_prime_1743523 (by decide) (by decide) (by decide)
theorem c3_70_71 : Offers 100000 48000 56000 (3:Fin 8) 10521429 10776997 := join c3_70_70 c3_71_71 (by decide) (by decide) (by decide)
theorem c3_72_72 : Offers 100000 48000 56000 (3:Fin 8) 10776293 10904293 := single 100000 48000 56000 1765987 (3:Fin 8) pilot_prime_1765987 (by decide) (by decide) (by decide)
theorem c3_70_72 : Offers 100000 48000 56000 (3:Fin 8) 10521429 10904293 := join c3_70_71 c3_72_72 (by decide) (by decide) (by decide)
theorem c3_66_72 : Offers 100000 48000 56000 (3:Fin 8) 10013061 10904293 := join c3_66_69 c3_70_72 (by decide) (by decide) (by decide)
theorem c3_58_72 : Offers 100000 48000 56000 (3:Fin 8) 8994421 10904293 := join c3_58_65 c3_66_72 (by decide) (by decide) (by decide)
theorem c3_73_73 : Offers 100000 48000 56000 (3:Fin 8) 10904133 11032133 := single 100000 48000 56000 1788547 (3:Fin 8) pilot_prime_1788547 (by decide) (by decide) (by decide)
theorem c3_74_74 : Offers 100000 48000 56000 (3:Fin 8) 11031973 11159973 := single 100000 48000 56000 1811107 (3:Fin 8) pilot_prime_1811107 (by decide) (by decide) (by decide)
theorem c3_73_74 : Offers 100000 48000 56000 (3:Fin 8) 10904133 11159973 := join c3_73_73 c3_74_74 (by decide) (by decide) (by decide)
theorem c3_75_75 : Offers 100000 48000 56000 (3:Fin 8) 11159269 11287269 := single 100000 48000 56000 1833571 (3:Fin 8) pilot_prime_1833571 (by decide) (by decide) (by decide)
theorem c3_76_76 : Offers 100000 48000 56000 (3:Fin 8) 11286837 11414837 := single 100000 48000 56000 1856083 (3:Fin 8) pilot_prime_1856083 (by decide) (by decide) (by decide)
theorem c3_75_76 : Offers 100000 48000 56000 (3:Fin 8) 11159269 11414837 := join c3_75_75 c3_76_76 (by decide) (by decide) (by decide)
theorem c3_73_76 : Offers 100000 48000 56000 (3:Fin 8) 10904133 11414837 := join c3_73_74 c3_75_76 (by decide) (by decide) (by decide)
theorem c3_77_77 : Offers 100000 48000 56000 (3:Fin 8) 11413589 11541589 := single 100000 48000 56000 1878451 (3:Fin 8) pilot_prime_1878451 (by decide) (by decide) (by decide)
theorem c3_78_78 : Offers 100000 48000 56000 (3:Fin 8) 11540613 11668613 := single 100000 48000 56000 1900867 (3:Fin 8) pilot_prime_1900867 (by decide) (by decide) (by decide)
theorem c3_77_78 : Offers 100000 48000 56000 (3:Fin 8) 11413589 11668613 := join c3_77_77 c3_78_78 (by decide) (by decide) (by decide)
theorem c3_79_79 : Offers 100000 48000 56000 (3:Fin 8) 11666821 11794821 := single 100000 48000 56000 1923139 (3:Fin 8) pilot_prime_1923139 (by decide) (by decide) (by decide)
theorem c3_77_79 : Offers 100000 48000 56000 (3:Fin 8) 11413589 11794821 := join c3_77_78 c3_79_79 (by decide) (by decide) (by decide)
theorem c3_73_79 : Offers 100000 48000 56000 (3:Fin 8) 10904133 11794821 := join c3_73_76 c3_77_79 (by decide) (by decide) (by decide)
theorem c3_80_80 : Offers 100000 48000 56000 (3:Fin 8) 11794389 11922389 := single 100000 48000 56000 1945651 (3:Fin 8) pilot_prime_1945651 (by decide) (by decide) (by decide)
theorem c3_81_81 : Offers 100000 48000 56000 (3:Fin 8) 11921957 12049957 := single 100000 48000 56000 1968163 (3:Fin 8) pilot_prime_1968163 (by decide) (by decide) (by decide)
theorem c3_80_81 : Offers 100000 48000 56000 (3:Fin 8) 11794389 12049957 := join c3_80_80 c3_81_81 (by decide) (by decide) (by decide)
theorem c3_82_82 : Offers 100000 48000 56000 (3:Fin 8) 12048981 12176981 := single 100000 48000 56000 1990579 (3:Fin 8) pilot_prime_1990579 (by decide) (by decide) (by decide)
theorem c3_83_83 : Offers 100000 48000 56000 (3:Fin 8) 12176277 12304277 := single 100000 48000 56000 2013043 (3:Fin 8) pilot_prime_2013043 (by decide) (by decide) (by decide)
theorem c3_82_83 : Offers 100000 48000 56000 (3:Fin 8) 12048981 12304277 := join c3_82_82 c3_83_83 (by decide) (by decide) (by decide)
theorem c3_80_83 : Offers 100000 48000 56000 (3:Fin 8) 11794389 12304277 := join c3_80_81 c3_82_83 (by decide) (by decide) (by decide)
theorem c3_84_84 : Offers 100000 48000 56000 (3:Fin 8) 12303573 12431573 := single 100000 48000 56000 2035507 (3:Fin 8) pilot_prime_2035507 (by decide) (by decide) (by decide)
theorem c3_85_85 : Offers 100000 48000 56000 (3:Fin 8) 12431141 12559141 := single 100000 48000 56000 2058019 (3:Fin 8) pilot_prime_2058019 (by decide) (by decide) (by decide)
theorem c3_84_85 : Offers 100000 48000 56000 (3:Fin 8) 12303573 12559141 := join c3_84_84 c3_85_85 (by decide) (by decide) (by decide)
theorem c3_86_86 : Offers 100000 48000 56000 (3:Fin 8) 12558709 12686709 := single 100000 48000 56000 2080531 (3:Fin 8) pilot_prime_2080531 (by decide) (by decide) (by decide)
theorem c3_84_86 : Offers 100000 48000 56000 (3:Fin 8) 12303573 12686709 := join c3_84_85 c3_86_86 (by decide) (by decide) (by decide)
theorem c3_80_86 : Offers 100000 48000 56000 (3:Fin 8) 11794389 12686709 := join c3_80_83 c3_84_86 (by decide) (by decide) (by decide)
theorem c3_73_86 : Offers 100000 48000 56000 (3:Fin 8) 10904133 12686709 := join c3_73_79 c3_80_86 (by decide) (by decide) (by decide)
theorem c3_58_86 : Offers 100000 48000 56000 (3:Fin 8) 8994421 12686709 := join c3_58_72 c3_73_86 (by decide) (by decide) (by decide)
theorem c3_87_87 : Offers 100000 48000 56000 (3:Fin 8) 12685189 12813189 := single 100000 48000 56000 2102851 (3:Fin 8) pilot_prime_2102851 (by decide) (by decide) (by decide)
theorem c3_88_88 : Offers 100000 48000 56000 (3:Fin 8) 12813029 12941029 := single 100000 48000 56000 2125411 (3:Fin 8) pilot_prime_2125411 (by decide) (by decide) (by decide)
theorem c3_87_88 : Offers 100000 48000 56000 (3:Fin 8) 12685189 12941029 := join c3_87_87 c3_88_88 (by decide) (by decide) (by decide)
theorem c3_89_89 : Offers 100000 48000 56000 (3:Fin 8) 12940597 13068597 := single 100000 48000 56000 2147923 (3:Fin 8) pilot_prime_2147923 (by decide) (by decide) (by decide)
theorem c3_90_90 : Offers 100000 48000 56000 (3:Fin 8) 13067893 13195893 := single 100000 48000 56000 2170387 (3:Fin 8) pilot_prime_2170387 (by decide) (by decide) (by decide)
theorem c3_89_90 : Offers 100000 48000 56000 (3:Fin 8) 12940597 13195893 := join c3_89_89 c3_90_90 (by decide) (by decide) (by decide)
theorem c3_87_90 : Offers 100000 48000 56000 (3:Fin 8) 12685189 13195893 := join c3_87_88 c3_89_90 (by decide) (by decide) (by decide)
theorem c3_91_91 : Offers 100000 48000 56000 (3:Fin 8) 13195733 13323733 := single 100000 48000 56000 2192947 (3:Fin 8) pilot_prime_2192947 (by decide) (by decide) (by decide)
theorem c3_92_92 : Offers 100000 48000 56000 (3:Fin 8) 13318949 13446949 := single 100000 48000 56000 2214691 (3:Fin 8) pilot_prime_2214691 (by decide) (by decide) (by decide)
theorem c3_91_92 : Offers 100000 48000 56000 (3:Fin 8) 13195733 13446949 := join c3_91_91 c3_92_92 (by decide) (by decide) (by decide)
theorem c3_93_93 : Offers 100000 48000 56000 (3:Fin 8) 13445973 13573973 := single 100000 48000 56000 2237107 (3:Fin 8) pilot_prime_2237107 (by decide) (by decide) (by decide)
theorem c3_91_93 : Offers 100000 48000 56000 (3:Fin 8) 13195733 13573973 := join c3_91_92 c3_93_93 (by decide) (by decide) (by decide)
theorem c3_87_93 : Offers 100000 48000 56000 (3:Fin 8) 12685189 13573973 := join c3_87_90 c3_91_93 (by decide) (by decide) (by decide)
theorem c3_94_94 : Offers 100000 48000 56000 (3:Fin 8) 13573269 13701269 := single 100000 48000 56000 2259571 (3:Fin 8) pilot_prime_2259571 (by decide) (by decide) (by decide)
theorem c3_95_95 : Offers 100000 48000 56000 (3:Fin 8) 13700293 13828293 := single 100000 48000 56000 2281987 (3:Fin 8) pilot_prime_2281987 (by decide) (by decide) (by decide)
theorem c3_94_95 : Offers 100000 48000 56000 (3:Fin 8) 13573269 13828293 := join c3_94_94 c3_95_95 (by decide) (by decide) (by decide)
theorem c3_96_96 : Offers 100000 48000 56000 (3:Fin 8) 13827589 13955589 := single 100000 48000 56000 2304451 (3:Fin 8) pilot_prime_2304451 (by decide) (by decide) (by decide)
theorem c3_97_97 : Offers 100000 48000 56000 (3:Fin 8) 13955157 14083157 := single 100000 48000 56000 2326963 (3:Fin 8) pilot_prime_2326963 (by decide) (by decide) (by decide)
theorem c3_96_97 : Offers 100000 48000 56000 (3:Fin 8) 13827589 14083157 := join c3_96_96 c3_97_97 (by decide) (by decide) (by decide)
theorem c3_94_97 : Offers 100000 48000 56000 (3:Fin 8) 13573269 14083157 := join c3_94_95 c3_96_97 (by decide) (by decide) (by decide)
theorem c3_98_98 : Offers 100000 48000 56000 (3:Fin 8) 14080549 14208549 := single 100000 48000 56000 2349091 (3:Fin 8) pilot_prime_2349091 (by decide) (by decide) (by decide)
theorem c3_99_99 : Offers 100000 48000 56000 (3:Fin 8) 14208389 14336389 := single 100000 48000 56000 2371651 (3:Fin 8) pilot_prime_2371651 (by decide) (by decide) (by decide)
theorem c3_98_99 : Offers 100000 48000 56000 (3:Fin 8) 14080549 14336389 := join c3_98_98 c3_99_99 (by decide) (by decide) (by decide)
theorem c3_100_100 : Offers 100000 48000 56000 (3:Fin 8) 14335957 14463957 := single 100000 48000 56000 2394163 (3:Fin 8) pilot_prime_2394163 (by decide) (by decide) (by decide)
theorem c3_98_100 : Offers 100000 48000 56000 (3:Fin 8) 14080549 14463957 := join c3_98_99 c3_100_100 (by decide) (by decide) (by decide)
theorem c3_94_100 : Offers 100000 48000 56000 (3:Fin 8) 13573269 14463957 := join c3_94_97 c3_98_100 (by decide) (by decide) (by decide)
theorem c3_87_100 : Offers 100000 48000 56000 (3:Fin 8) 12685189 14463957 := join c3_87_93 c3_94_100 (by decide) (by decide) (by decide)
theorem c3_101_101 : Offers 100000 48000 56000 (3:Fin 8) 14461077 14589077 := single 100000 48000 56000 2416243 (3:Fin 8) pilot_prime_2416243 (by decide) (by decide) (by decide)
theorem c3_102_102 : Offers 100000 48000 56000 (3:Fin 8) 14587557 14715557 := single 100000 48000 56000 2438563 (3:Fin 8) pilot_prime_2438563 (by decide) (by decide) (by decide)
theorem c3_101_102 : Offers 100000 48000 56000 (3:Fin 8) 14461077 14715557 := join c3_101_101 c3_102_102 (by decide) (by decide) (by decide)
theorem c3_103_103 : Offers 100000 48000 56000 (3:Fin 8) 14714037 14842037 := single 100000 48000 56000 2460883 (3:Fin 8) pilot_prime_2460883 (by decide) (by decide) (by decide)
theorem c3_104_104 : Offers 100000 48000 56000 (3:Fin 8) 14839701 14967701 := single 100000 48000 56000 2483059 (3:Fin 8) pilot_prime_2483059 (by decide) (by decide) (by decide)
theorem c3_103_104 : Offers 100000 48000 56000 (3:Fin 8) 14714037 14967701 := join c3_103_103 c3_104_104 (by decide) (by decide) (by decide)
theorem c3_101_104 : Offers 100000 48000 56000 (3:Fin 8) 14461077 14967701 := join c3_101_102 c3_103_104 (by decide) (by decide) (by decide)
theorem c3_105_105 : Offers 100000 48000 56000 (3:Fin 8) 14966181 15094181 := single 100000 48000 56000 2505379 (3:Fin 8) pilot_prime_2505379 (by decide) (by decide) (by decide)
theorem c3_106_106 : Offers 100000 48000 56000 (3:Fin 8) 15094021 15222021 := single 100000 48000 56000 2527939 (3:Fin 8) pilot_prime_2527939 (by decide) (by decide) (by decide)
theorem c3_105_106 : Offers 100000 48000 56000 (3:Fin 8) 14966181 15222021 := join c3_105_105 c3_106_106 (by decide) (by decide) (by decide)
theorem c3_107_107 : Offers 100000 48000 56000 (3:Fin 8) 15221317 15349317 := single 100000 48000 56000 2550403 (3:Fin 8) pilot_prime_2550403 (by decide) (by decide) (by decide)
theorem c3_105_107 : Offers 100000 48000 56000 (3:Fin 8) 14966181 15349317 := join c3_105_106 c3_107_107 (by decide) (by decide) (by decide)
theorem c3_101_107 : Offers 100000 48000 56000 (3:Fin 8) 14461077 15349317 := join c3_101_104 c3_105_107 (by decide) (by decide) (by decide)
theorem c3_108_108 : Offers 100000 48000 56000 (3:Fin 8) 15346437 15474437 := single 100000 48000 56000 2572483 (3:Fin 8) pilot_prime_2572483 (by decide) (by decide) (by decide)
theorem c3_109_109 : Offers 100000 48000 56000 (3:Fin 8) 15473733 15601733 := single 100000 48000 56000 2594947 (3:Fin 8) pilot_prime_2594947 (by decide) (by decide) (by decide)
theorem c3_108_109 : Offers 100000 48000 56000 (3:Fin 8) 15346437 15601733 := join c3_108_108 c3_109_109 (by decide) (by decide) (by decide)
theorem c3_110_110 : Offers 100000 48000 56000 (3:Fin 8) 15601029 15729029 := single 100000 48000 56000 2617411 (3:Fin 8) pilot_prime_2617411 (by decide) (by decide) (by decide)
theorem c3_111_111 : Offers 100000 48000 56000 (3:Fin 8) 15728869 15856869 := single 100000 48000 56000 2639971 (3:Fin 8) pilot_prime_2639971 (by decide) (by decide) (by decide)
theorem c3_110_111 : Offers 100000 48000 56000 (3:Fin 8) 15601029 15856869 := join c3_110_110 c3_111_111 (by decide) (by decide) (by decide)
theorem c3_108_111 : Offers 100000 48000 56000 (3:Fin 8) 15346437 15856869 := join c3_108_109 c3_110_111 (by decide) (by decide) (by decide)
theorem c3_112_112 : Offers 100000 48000 56000 (3:Fin 8) 15855621 15983621 := single 100000 48000 56000 2662339 (3:Fin 8) pilot_prime_2662339 (by decide) (by decide) (by decide)
theorem c3_113_113 : Offers 100000 48000 56000 (3:Fin 8) 15982373 16110373 := single 100000 48000 56000 2684707 (3:Fin 8) pilot_prime_2684707 (by decide) (by decide) (by decide)
theorem c3_112_113 : Offers 100000 48000 56000 (3:Fin 8) 15855621 16110373 := join c3_112_112 c3_113_113 (by decide) (by decide) (by decide)
theorem c3_114_114 : Offers 100000 48000 56000 (3:Fin 8) 16107493 16235493 := single 100000 48000 56000 2706787 (3:Fin 8) pilot_prime_2706787 (by decide) (by decide) (by decide)
theorem c3_112_114 : Offers 100000 48000 56000 (3:Fin 8) 15855621 16235493 := join c3_112_113 c3_114_114 (by decide) (by decide) (by decide)
theorem c3_108_114 : Offers 100000 48000 56000 (3:Fin 8) 15346437 16235493 := join c3_108_111 c3_112_114 (by decide) (by decide) (by decide)
theorem c3_101_114 : Offers 100000 48000 56000 (3:Fin 8) 14461077 16235493 := join c3_101_107 c3_108_114 (by decide) (by decide) (by decide)
theorem c3_87_114 : Offers 100000 48000 56000 (3:Fin 8) 12685189 16235493 := join c3_87_100 c3_101_114 (by decide) (by decide) (by decide)
theorem c3_58_114 : Offers 100000 48000 56000 (3:Fin 8) 8994421 16235493 := join c3_58_86 c3_87_114 (by decide) (by decide) (by decide)
theorem c3_0_114 : Offers 100000 48000 56000 (3:Fin 8) 1619413 16235493 := join c3_0_57 c3_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150169 : Nat.Prime 150169 := prime_cert%
  [small {2; 3; 17; 23},
   pock (6257, 3, 2 ^ 4 * 17 * 23),
   pock (150169, 7, 2 ^ 3 * 3 * 6257)]

theorem pilot_prime_172681 : Nat.Prime 172681 := prime_cert%
  [small {2; 3; 5; 1439},
   pock (172681, 7, 2 ^ 3 * 3 * 5 * 1439)]

theorem pilot_prime_195241 : Nat.Prime 195241 := prime_cert%
  [small {2; 3; 5; 1627},
   pock (195241, 11, 2 ^ 3 * 3 * 5 * 1627)]

theorem pilot_prime_217561 : Nat.Prime 217561 := prime_cert%
  [small {2; 3; 5; 7; 37},
   pock (217561, 29, 2 ^ 3 * 3 * 5 * 7 ^ 2 * 37)]

theorem pilot_prime_240073 : Nat.Prime 240073 := prime_cert%
  [small {2; 3; 7; 1429},
   pock (240073, 5, 2 ^ 3 * 3 * 7 * 1429)]

theorem pilot_prime_262489 : Nat.Prime 262489 := prime_cert%
  [small {2; 3; 1367},
   pock (10937, 3, 2 ^ 3 * 1367),
   pock (262489, 13, 2 ^ 3 * 3 * 10937)]

theorem pilot_prime_285049 : Nat.Prime 285049 := prime_cert%
  [small {2; 3; 37; 107},
   pock (285049, 11, 2 ^ 3 * 3 ^ 2 * 37 * 107)]

theorem pilot_prime_307609 : Nat.Prime 307609 := prime_cert%
  [small {2; 3; 7; 1831},
   pock (307609, 17, 2 ^ 3 * 3 * 7 * 1831)]

theorem pilot_prime_329977 : Nat.Prime 329977 := prime_cert%
  [small {2; 3; 29; 79},
   pock (4583, 5, 2 * 29 * 79),
   pock (329977, 5, 2 ^ 3 * 3 ^ 2 * 4583)]

theorem pilot_prime_352489 : Nat.Prime 352489 := prime_cert%
  [small {2; 3; 19; 773},
   pock (352489, 43, 2 ^ 3 * 3 * 19 * 773)]

theorem pilot_prime_375049 : Nat.Prime 375049 := prime_cert%
  [small {2; 3; 7; 31},
   pock (5209, 17, 2 ^ 3 * 3 * 7 * 31),
   pock (375049, 7, 2 ^ 3 * 3 ^ 2 * 5209)]

theorem pilot_prime_396937 : Nat.Prime 396937 := prime_cert%
  [small {2; 3; 37; 149},
   pock (396937, 5, 2 ^ 3 * 3 ^ 2 * 37 * 149)]

theorem pilot_prime_419449 : Nat.Prime 419449 := prime_cert%
  [small {2; 3; 17; 257},
   pock (17477, 2, 2 ^ 2 * 17 * 257),
   pock (419449, 11, 2 ^ 3 * 3 * 17477)]

theorem pilot_prime_442009 : Nat.Prime 442009 := prime_cert%
  [small {2; 3; 7; 877},
   pock (442009, 19, 2 ^ 3 * 3 ^ 2 * 7 * 877)]

theorem pilot_prime_464521 : Nat.Prime 464521 := prime_cert%
  [small {2; 3; 5; 7; 79},
   pock (464521, 11, 2 ^ 3 * 3 * 5 * 7 ^ 2 * 79)]

theorem pilot_prime_486697 : Nat.Prime 486697 := prime_cert%
  [small {2; 3; 7; 2897},
   pock (486697, 5, 2 ^ 3 * 3 * 7 * 2897)]

theorem pilot_prime_508969 : Nat.Prime 508969 := prime_cert%
  [small {2; 3; 19; 31},
   pock (7069, 2, 2 ^ 2 * 3 * 19 * 31),
   pock (508969, 7, 2 ^ 3 * 3 ^ 2 * 7069)]

theorem pilot_prime_531481 : Nat.Prime 531481 := prime_cert%
  [small {2; 3; 5; 43; 103},
   pock (531481, 13, 2 ^ 3 * 3 * 5 * 43 * 103)]

theorem pilot_prime_553897 : Nat.Prime 553897 := prime_cert%
  [small {2; 3; 7; 157},
   pock (553897, 15, 2 ^ 3 * 3 ^ 2 * 7 ^ 2 * 157)]

theorem pilot_prime_576313 : Nat.Prime 576313 := prime_cert%
  [small {2; 3; 11; 37; 59},
   pock (576313, 7, 2 ^ 3 * 3 * 11 * 37 * 59)]

theorem pilot_prime_598777 : Nat.Prime 598777 := prime_cert%
  [small {2; 3; 61; 409},
   pock (598777, 10, 2 ^ 3 * 3 * 61 * 409)]

theorem pilot_prime_621337 : Nat.Prime 621337 := prime_cert%
  [small {2; 3; 809},
   pock (25889, 3, 2 ^ 5 * 809),
   pock (621337, 5, 2 ^ 3 * 3 * 25889)]

theorem pilot_prime_643849 : Nat.Prime 643849 := prime_cert%
  [small {2; 3; 139; 193},
   pock (643849, 7, 2 ^ 3 * 3 * 139 * 193)]

theorem pilot_prime_666073 : Nat.Prime 666073 := prime_cert%
  [small {2; 3; 11; 29},
   pock (666073, 5, 2 ^ 3 * 3 ^ 2 * 11 * 29 ^ 2)]

theorem pilot_prime_688393 : Nat.Prime 688393 := prime_cert%
  [small {2; 3; 59},
   pock (3187, 2, 2 * 3 ^ 3 * 59),
   pock (688393, 5, 2 ^ 3 * 3 ^ 3 * 3187)]

theorem pilot_prime_710713 : Nat.Prime 710713 := prime_cert%
  [small {2; 3; 5; 7; 47},
   pock (9871, 3, 2 * 3 * 5 * 7 * 47),
   pock (710713, 7, 2 ^ 3 * 3 ^ 2 * 9871)]

theorem pilot_prime_733273 : Nat.Prime 733273 := prime_cert%
  [small {2; 3; 19; 67},
   pock (30553, 5, 2 ^ 3 * 3 * 19 * 67),
   pock (733273, 5, 2 ^ 3 * 3 * 30553)]

theorem pilot_prime_755737 : Nat.Prime 755737 := prime_cert%
  [small {2; 3; 41},
   pock (31489, 7, 2 ^ 8 * 3 * 41),
   pock (755737, 5, 2 ^ 3 * 3 * 31489)]

theorem pilot_prime_778201 : Nat.Prime 778201 := prime_cert%
  [small {2; 3; 5; 1297},
   pock (778201, 11, 2 ^ 3 * 3 * 5 ^ 2 * 1297)]

theorem pilot_prime_800521 : Nat.Prime 800521 := prime_cert%
  [small {2; 3; 5; 7; 953},
   pock (800521, 11, 2 ^ 3 * 3 * 5 * 7 * 953)]

theorem pilot_prime_823033 : Nat.Prime 823033 := prime_cert%
  [small {2; 3; 7; 23; 71},
   pock (823033, 5, 2 ^ 3 * 3 ^ 2 * 7 * 23 * 71)]

theorem pilot_prime_845209 : Nat.Prime 845209 := prime_cert%
  [small {2; 3; 7; 13; 43},
   pock (845209, 11, 2 ^ 3 * 3 ^ 3 * 7 * 13 * 43)]

theorem pilot_prime_867577 : Nat.Prime 867577 := prime_cert%
  [small {2; 3; 37; 977},
   pock (867577, 5, 2 ^ 3 * 3 * 37 * 977)]

theorem pilot_prime_889657 : Nat.Prime 889657 := prime_cert%
  [small {2; 3; 19; 1951},
   pock (889657, 7, 2 ^ 3 * 3 * 19 * 1951)]

theorem pilot_prime_912217 : Nat.Prime 912217 := prime_cert%
  [small {2; 3; 191; 199},
   pock (912217, 5, 2 ^ 3 * 3 * 191 * 199)]

theorem pilot_prime_934537 : Nat.Prime 934537 := prime_cert%
  [small {2; 3; 23; 1693},
   pock (934537, 10, 2 ^ 3 * 3 * 23 * 1693)]

theorem pilot_prime_957097 : Nat.Prime 957097 := prime_cert%
  [small {2; 3; 7; 211},
   pock (957097, 5, 2 ^ 3 * 3 ^ 4 * 7 * 211)]

theorem pilot_prime_979369 : Nat.Prime 979369 := prime_cert%
  [small {2; 3; 13; 43; 73},
   pock (979369, 19, 2 ^ 3 * 3 * 13 * 43 * 73)]

theorem pilot_prime_1001593 : Nat.Prime 1001593 := prime_cert%
  [small {2; 3; 19; 61},
   pock (4637, 2, 2 ^ 2 * 19 * 61),
   pock (1001593, 7, 2 ^ 3 * 3 ^ 3 * 4637)]

theorem pilot_prime_1023769 : Nat.Prime 1023769 := prime_cert%
  [small {2; 3; 59; 241},
   pock (1023769, 7, 2 ^ 3 * 3 ^ 2 * 59 * 241)]

theorem pilot_prime_1046329 : Nat.Prime 1046329 := prime_cert%
  [small {2; 3; 7; 173},
   pock (43597, 2, 2 ^ 2 * 3 ^ 2 * 7 * 173),
   pock (1046329, 13, 2 ^ 3 * 3 * 43597)]

theorem pilot_prime_1068889 : Nat.Prime 1068889 := prime_cert%
  [small {2; 3; 19; 293},
   pock (44537, 3, 2 ^ 3 * 19 * 293),
   pock (1068889, 7, 2 ^ 3 * 3 * 44537)]

theorem pilot_prime_1091401 : Nat.Prime 1091401 := prime_cert%
  [small {2; 3; 5; 17; 107},
   pock (1091401, 7, 2 ^ 3 * 3 * 5 ^ 2 * 17 * 107)]

theorem pilot_prime_1113961 : Nat.Prime 1113961 := prime_cert%
  [small {2; 3; 5; 7; 13; 17},
   pock (9283, 2, 2 * 3 * 7 * 13 * 17),
   pock (1113961, 11, 2 ^ 3 * 3 * 5 * 9283)]

theorem pilot_prime_1136329 : Nat.Prime 1136329 := prime_cert%
  [small {2; 3; 113; 419},
   pock (1136329, 11, 2 ^ 3 * 3 * 113 * 419)]

theorem pilot_prime_1158841 : Nat.Prime 1158841 := prime_cert%
  [small {2; 3; 5; 29; 37},
   pock (1158841, 13, 2 ^ 3 * 3 ^ 3 * 5 * 29 * 37)]

theorem pilot_prime_1181209 : Nat.Prime 1181209 := prime_cert%
  [small {2; 3; 7; 79; 89},
   pock (1181209, 11, 2 ^ 3 * 3 * 7 * 79 * 89)]

theorem pilot_prime_1203193 : Nat.Prime 1203193 := prime_cert%
  [small {2; 3; 17; 983},
   pock (1203193, 5, 2 ^ 3 * 3 ^ 2 * 17 * 983)]

theorem pilot_prime_1225657 : Nat.Prime 1225657 := prime_cert%
  [small {2; 3; 29; 587},
   pock (1225657, 5, 2 ^ 3 * 3 ^ 2 * 29 * 587)]

theorem pilot_prime_1248217 : Nat.Prime 1248217 := prime_cert%
  [small {2; 3; 11; 197},
   pock (52009, 17, 2 ^ 3 * 3 * 11 * 197),
   pock (1248217, 5, 2 ^ 3 * 3 * 52009)]

theorem pilot_prime_1270537 : Nat.Prime 1270537 := prime_cert%
  [small {2; 3; 167; 317},
   pock (1270537, 10, 2 ^ 3 * 3 * 167 * 317)]

theorem pilot_prime_1293001 : Nat.Prime 1293001 := prime_cert%
  [small {2; 3; 5; 431},
   pock (1293001, 7, 2 ^ 3 * 3 * 5 ^ 3 * 431)]

theorem pilot_prime_1315177 : Nat.Prime 1315177 := prime_cert%
  [small {2; 3; 761},
   pock (9133, 6, 2 ^ 2 * 3 * 761),
   pock (54799, 3, 2 * 3 * 9133),
   pock (1315177, 5, 2 ^ 3 * 3 * 54799)]

theorem pilot_prime_1337689 : Nat.Prime 1337689 := prime_cert%
  [small {2; 3; 11; 563},
   pock (1337689, 7, 2 ^ 3 * 3 ^ 3 * 11 * 563)]

theorem pilot_prime_1360201 : Nat.Prime 1360201 := prime_cert%
  [small {2; 3; 5; 2267},
   pock (1360201, 7, 2 ^ 3 * 3 * 5 ^ 2 * 2267)]

theorem pilot_prime_1382089 : Nat.Prime 1382089 := prime_cert%
  [small {2; 3; 59; 61},
   pock (28793, 3, 2 ^ 3 * 59 * 61),
   pock (57587, 2, 2 * 28793),
   pock (1382089, 19, 2 ^ 3 * 3 * 57587)]

theorem pilot_prime_1404649 : Nat.Prime 1404649 := prime_cert%
  [small {2; 3; 7; 929},
   pock (1404649, 17, 2 ^ 3 * 3 ^ 3 * 7 * 929)]

theorem pilot_prime_1427017 : Nat.Prime 1427017 := prime_cert%
  [small {2; 3; 37; 1607},
   pock (1427017, 5, 2 ^ 3 * 3 * 37 * 1607)]

theorem pilot_prime_1449577 : Nat.Prime 1449577 := prime_cert%
  [small {2; 3; 2237},
   pock (1449577, 7, 2 ^ 3 * 3 ^ 4 * 2237)]

theorem pilot_prime_1472137 : Nat.Prime 1472137 := prime_cert%
  [small {2; 3; 19; 269},
   pock (10223, 5, 2 * 19 * 269),
   pock (61339, 2, 2 * 3 * 10223),
   pock (1472137, 5, 2 ^ 3 * 3 * 61339)]

theorem pilot_prime_1494697 : Nat.Prime 1494697 := prime_cert%
  [small {2; 3; 7; 31; 41},
   pock (1494697, 5, 2 ^ 3 * 3 * 7 ^ 2 * 31 * 41)]

theorem pilot_prime_1517209 : Nat.Prime 1517209 := prime_cert%
  [small {2; 3; 7; 11; 821},
   pock (1517209, 13, 2 ^ 3 * 3 * 7 * 11 * 821)]

theorem pilot_prime_1539721 : Nat.Prime 1539721 := prime_cert%
  [small {2; 3; 5; 7; 13; 47},
   pock (1539721, 19, 2 ^ 3 * 3 ^ 2 * 5 * 7 * 13 * 47)]

theorem pilot_prime_1562089 : Nat.Prime 1562089 := prime_cert%
  [small {2; 3; 11; 61; 97},
   pock (1562089, 17, 2 ^ 3 * 3 * 11 * 61 * 97)]

theorem pilot_prime_1584409 : Nat.Prime 1584409 := prime_cert%
  [small {2; 3; 5; 7; 23; 41},
   pock (9431, 7, 2 * 5 * 23 * 41),
   pock (1584409, 11, 2 ^ 3 * 3 * 7 * 9431)]

theorem pilot_prime_1606921 : Nat.Prime 1606921 := prime_cert%
  [small {2; 3; 5; 7; 1913},
   pock (1606921, 19, 2 ^ 3 * 3 * 5 * 7 * 1913)]

theorem pilot_prime_1629337 : Nat.Prime 1629337 := prime_cert%
  [small {2; 3; 29; 2341},
   pock (1629337, 5, 2 ^ 3 * 3 * 29 * 2341)]

theorem pilot_prime_1651801 : Nat.Prime 1651801 := prime_cert%
  [small {2; 3; 5; 2753},
   pock (1651801, 11, 2 ^ 3 * 3 * 5 ^ 2 * 2753)]

theorem pilot_prime_1674073 : Nat.Prime 1674073 := prime_cert%
  [small {2; 3; 5; 31},
   pock (23251, 2, 2 * 3 * 5 ^ 3 * 31),
   pock (1674073, 13, 2 ^ 3 * 3 ^ 2 * 23251)]

theorem pilot_prime_1696249 : Nat.Prime 1696249 := prime_cert%
  [small {2; 3; 13; 151},
   pock (7853, 2, 2 ^ 2 * 13 * 151),
   pock (1696249, 17, 2 ^ 3 * 3 ^ 3 * 7853)]

theorem pilot_prime_1718713 : Nat.Prime 1718713 := prime_cert%
  [small {2; 3; 73; 109},
   pock (1718713, 7, 2 ^ 3 * 3 ^ 3 * 73 * 109)]

theorem pilot_prime_1741273 : Nat.Prime 1741273 := prime_cert%
  [small {2; 3; 5; 13; 31},
   pock (5581, 6, 2 ^ 2 * 3 ^ 2 * 5 * 31),
   pock (1741273, 5, 2 ^ 3 * 3 * 13 * 5581)]

theorem pilot_prime_1763401 : Nat.Prime 1763401 := prime_cert%
  [small {2; 3; 5; 2939},
   pock (1763401, 7, 2 ^ 3 * 3 * 5 ^ 2 * 2939)]

theorem pilot_prime_1785961 : Nat.Prime 1785961 := prime_cert%
  [small {2; 3; 5; 11; 41},
   pock (1785961, 13, 2 ^ 3 * 3 ^ 2 * 5 * 11 ^ 2 * 41)]

theorem pilot_prime_1808377 : Nat.Prime 1808377 := prime_cert%
  [small {2; 3; 151; 499},
   pock (1808377, 10, 2 ^ 3 * 3 * 151 * 499)]

theorem pilot_prime_1830889 : Nat.Prime 1830889 := prime_cert%
  [small {2; 3; 59; 431},
   pock (1830889, 13, 2 ^ 3 * 3 ^ 2 * 59 * 431)]

theorem pilot_prime_1853209 : Nat.Prime 1853209 := prime_cert%
  [small {2; 3; 7; 919},
   pock (3677, 2, 2 ^ 2 * 919),
   pock (1853209, 11, 2 ^ 3 * 3 ^ 2 * 7 * 3677)]

theorem pilot_prime_1875529 : Nat.Prime 1875529 := prime_cert%
  [small {2; 3; 19; 457},
   pock (1875529, 7, 2 ^ 3 * 3 ^ 3 * 19 * 457)]

theorem pilot_prime_1897801 : Nat.Prime 1897801 := prime_cert%
  [small {2; 3; 5; 17; 31},
   pock (3163, 3, 2 * 3 * 17 * 31),
   pock (1897801, 14, 2 ^ 3 * 3 * 5 ^ 2 * 3163)]

theorem pilot_prime_1920361 : Nat.Prime 1920361 := prime_cert%
  [small {2; 3; 5; 13; 1231},
   pock (1920361, 23, 2 ^ 3 * 3 * 5 * 13 * 1231)]

theorem pilot_prime_1942873 : Nat.Prime 1942873 := prime_cert%
  [small {2; 3; 281},
   pock (3373, 5, 2 ^ 2 * 3 * 281),
   pock (80953, 7, 2 ^ 3 * 3 * 3373),
   pock (1942873, 5, 2 ^ 3 * 3 * 80953)]

theorem pilot_prime_1965289 : Nat.Prime 1965289 := prime_cert%
  [small {2; 3; 13; 47; 67},
   pock (6299, 2, 2 * 47 * 67),
   pock (1965289, 22, 2 ^ 3 * 3 * 13 * 6299)]

theorem pilot_prime_1987849 : Nat.Prime 1987849 := prime_cert%
  [small {2; 3; 43; 107},
   pock (9203, 2, 2 * 43 * 107),
   pock (1987849, 11, 2 ^ 3 * 3 ^ 3 * 9203)]

theorem pilot_prime_2009977 : Nat.Prime 2009977 := prime_cert%
  [small {2; 3; 89; 941},
   pock (2009977, 5, 2 ^ 3 * 3 * 89 * 941)]

theorem pilot_prime_2032489 : Nat.Prime 2032489 := prime_cert%
  [small {2; 3; 7},
   pock (7057, 5, 2 ^ 4 * 3 ^ 2 * 7 ^ 2),
   pock (28229, 2, 2 ^ 2 * 7057),
   pock (2032489, 11, 2 ^ 3 * 3 ^ 2 * 28229)]

theorem pilot_prime_2054761 : Nat.Prime 2054761 := prime_cert%
  [small {2; 3; 5; 7; 1223},
   pock (17123, 2, 2 * 7 * 1223),
   pock (2054761, 23, 2 ^ 3 * 3 * 5 * 17123)]

theorem pilot_prime_2077321 : Nat.Prime 2077321 := prime_cert%
  [small {2; 3; 5; 7; 2473},
   pock (2077321, 34, 2 ^ 3 * 3 * 5 * 7 * 2473)]

theorem pilot_prime_2099641 : Nat.Prime 2099641 := prime_cert%
  [small {2; 3; 5},
   pock (17497, 5, 2 ^ 3 * 3 ^ 7),
   pock (2099641, 14, 2 ^ 3 * 3 * 5 * 17497)]

theorem pilot_prime_2122009 : Nat.Prime 2122009 := prime_cert%
  [small {2; 3; 7; 17; 743},
   pock (2122009, 11, 2 ^ 3 * 3 * 7 * 17 * 743)]

theorem pilot_prime_2144137 : Nat.Prime 2144137 := prime_cert%
  [small {2; 3; 41; 2179},
   pock (2144137, 5, 2 ^ 3 * 3 * 41 * 2179)]

theorem pilot_prime_2166601 : Nat.Prime 2166601 := prime_cert%
  [small {2; 3; 5; 23; 157},
   pock (2166601, 11, 2 ^ 3 * 3 * 5 ^ 2 * 23 * 157)]

theorem pilot_prime_2189017 : Nat.Prime 2189017 := prime_cert%
  [small {2; 3; 563},
   pock (30403, 5, 2 * 3 ^ 3 * 563),
   pock (2189017, 5, 2 ^ 3 * 3 ^ 2 * 30403)]

theorem pilot_prime_2211577 : Nat.Prime 2211577 := prime_cert%
  [small {2; 3; 43; 2143},
   pock (2211577, 10, 2 ^ 3 * 3 * 43 * 2143)]

theorem pilot_prime_2233993 : Nat.Prime 2233993 := prime_cert%
  [small {2; 3; 5; 11; 47},
   pock (4231, 3, 2 * 3 ^ 2 * 5 * 47),
   pock (93083, 2, 2 * 11 * 4231),
   pock (2233993, 5, 2 ^ 3 * 3 * 93083)]

theorem pilot_prime_2256361 : Nat.Prime 2256361 := prime_cert%
  [small {2; 3; 5; 7; 17; 79},
   pock (18803, 5, 2 * 7 * 17 * 79),
   pock (2256361, 11, 2 ^ 3 * 3 * 5 * 18803)]

theorem pilot_prime_2278729 : Nat.Prime 2278729 := prime_cert%
  [small {2; 3; 23; 43},
   pock (31649, 3, 2 ^ 5 * 23 * 43),
   pock (2278729, 11, 2 ^ 3 * 3 ^ 2 * 31649)]

theorem pilot_prime_2301241 : Nat.Prime 2301241 := prime_cert%
  [small {2; 3; 5; 127; 151},
   pock (2301241, 7, 2 ^ 3 * 3 * 5 * 127 * 151)]

theorem pilot_prime_2323801 : Nat.Prime 2323801 := prime_cert%
  [small {2; 3; 5; 1291},
   pock (2323801, 11, 2 ^ 3 * 3 ^ 2 * 5 ^ 2 * 1291)]

theorem pilot_prime_2346313 : Nat.Prime 2346313 := prime_cert%
  [small {2; 3; 59; 1657},
   pock (2346313, 10, 2 ^ 3 * 3 * 59 * 1657)]

theorem pilot_prime_2368537 : Nat.Prime 2368537 := prime_cert%
  [small {2; 3; 257},
   pock (98689, 7, 2 ^ 7 * 3 * 257),
   pock (2368537, 5, 2 ^ 3 * 3 * 98689)]

theorem pilot_prime_2391097 : Nat.Prime 2391097 := prime_cert%
  [small {2; 3; 67; 1487},
   pock (2391097, 5, 2 ^ 3 * 3 * 67 * 1487)]

theorem pilot_prime_2413657 : Nat.Prime 2413657 := prime_cert%
  [small {2; 3; 7; 19},
   pock (4789, 2, 2 ^ 2 * 3 ^ 2 * 7 * 19),
   pock (2413657, 5, 2 ^ 3 * 3 ^ 2 * 7 * 4789)]

theorem pilot_prime_2436121 : Nat.Prime 2436121 := prime_cert%
  [small {2; 3; 5; 67; 101},
   pock (2436121, 11, 2 ^ 3 * 3 ^ 2 * 5 * 67 * 101)]

theorem pilot_prime_2458681 : Nat.Prime 2458681 := prime_cert%
  [small {2; 3; 5; 7; 2927},
   pock (2458681, 17, 2 ^ 3 * 3 * 5 * 7 * 2927)]

theorem pilot_prime_2481097 : Nat.Prime 2481097 := prime_cert%
  [small {2; 3; 5; 17; 19},
   pock (5441, 3, 2 ^ 6 * 5 * 17),
   pock (2481097, 7, 2 ^ 3 * 3 * 19 * 5441)]

theorem pilot_prime_2503513 : Nat.Prime 2503513 := prime_cert%
  [small {2; 3; 11; 29; 109},
   pock (2503513, 5, 2 ^ 3 * 3 ^ 2 * 11 * 29 * 109)]

theorem pilot_prime_2525161 : Nat.Prime 2525161 := prime_cert%
  [small {2; 3; 5; 11; 1913},
   pock (2525161, 23, 2 ^ 3 * 3 * 5 * 11 * 1913)]

theorem pilot_prime_2547529 : Nat.Prime 2547529 := prime_cert%
  [small {2; 3; 179; 593},
   pock (2547529, 7, 2 ^ 3 * 3 * 179 * 593)]

theorem pilot_prime_2569753 : Nat.Prime 2569753 := prime_cert%
  [small {2; 3; 1487},
   pock (11897, 3, 2 ^ 3 * 1487),
   pock (2569753, 10, 2 ^ 3 * 3 ^ 3 * 11897)]

theorem pilot_prime_2591737 : Nat.Prime 2591737 := prime_cert%
  [small {2; 3; 7; 857},
   pock (15427, 2, 2 * 3 ^ 2 * 857),
   pock (2591737, 5, 2 ^ 3 * 3 * 7 * 15427)]

theorem pilot_prime_2613817 : Nat.Prime 2613817 := prime_cert%
  [small {2; 3; 5; 11},
   pock (12101, 3, 2 ^ 2 * 5 ^ 2 * 11 ^ 2),
   pock (2613817, 5, 2 ^ 3 * 3 ^ 3 * 12101)]

theorem pilot_prime_2636233 : Nat.Prime 2636233 := prime_cert%
  [small {2; 3; 113},
   pock (18307, 11, 2 * 3 ^ 4 * 113),
   pock (109843, 2, 2 * 3 * 18307),
   pock (2636233, 5, 2 ^ 3 * 3 * 109843)]

theorem pilot_prime_2658793 : Nat.Prime 2658793 := prime_cert%
  [small {2; 3; 139; 797},
   pock (2658793, 5, 2 ^ 3 * 3 * 139 * 797)]

theorem pilot_prime_2681017 : Nat.Prime 2681017 := prime_cert%
  [small {2; 3; 13; 661},
   pock (2681017, 15, 2 ^ 3 * 3 * 13 ^ 2 * 661)]

theorem pilot_prime_2703577 : Nat.Prime 2703577 := prime_cert%
  [small {2; 3; 127; 887},
   pock (2703577, 5, 2 ^ 3 * 3 * 127 * 887)]

theorem c4_0_0 : Offers 100000 48000 56000 (4:Fin 8) 1619991 1747991 := single 100000 48000 56000 150169 (4:Fin 8) pilot_prime_150169 (by decide) (by decide) (by decide)
theorem c4_1_1 : Offers 100000 48000 56000 (4:Fin 8) 1747559 1875559 := single 100000 48000 56000 172681 (4:Fin 8) pilot_prime_172681 (by decide) (by decide) (by decide)
theorem c4_0_1 : Offers 100000 48000 56000 (4:Fin 8) 1619991 1875559 := join c4_0_0 c4_1_1 (by decide) (by decide) (by decide)
theorem c4_2_2 : Offers 100000 48000 56000 (4:Fin 8) 1875399 2003399 := single 100000 48000 56000 195241 (4:Fin 8) pilot_prime_195241 (by decide) (by decide) (by decide)
theorem c4_3_3 : Offers 100000 48000 56000 (4:Fin 8) 2001879 2129879 := single 100000 48000 56000 217561 (4:Fin 8) pilot_prime_217561 (by decide) (by decide) (by decide)
theorem c4_2_3 : Offers 100000 48000 56000 (4:Fin 8) 1875399 2129879 := join c4_2_2 c4_3_3 (by decide) (by decide) (by decide)
theorem c4_0_3 : Offers 100000 48000 56000 (4:Fin 8) 1619991 2129879 := join c4_0_1 c4_2_3 (by decide) (by decide) (by decide)
theorem c4_4_4 : Offers 100000 48000 56000 (4:Fin 8) 2129447 2257447 := single 100000 48000 56000 240073 (4:Fin 8) pilot_prime_240073 (by decide) (by decide) (by decide)
theorem c4_5_5 : Offers 100000 48000 56000 (4:Fin 8) 2256471 2384471 := single 100000 48000 56000 262489 (4:Fin 8) pilot_prime_262489 (by decide) (by decide) (by decide)
theorem c4_4_5 : Offers 100000 48000 56000 (4:Fin 8) 2129447 2384471 := join c4_4_4 c4_5_5 (by decide) (by decide) (by decide)
theorem c4_6_6 : Offers 100000 48000 56000 (4:Fin 8) 2384311 2512311 := single 100000 48000 56000 285049 (4:Fin 8) pilot_prime_285049 (by decide) (by decide) (by decide)
theorem c4_7_7 : Offers 100000 48000 56000 (4:Fin 8) 2512151 2640151 := single 100000 48000 56000 307609 (4:Fin 8) pilot_prime_307609 (by decide) (by decide) (by decide)
theorem c4_6_7 : Offers 100000 48000 56000 (4:Fin 8) 2384311 2640151 := join c4_6_6 c4_7_7 (by decide) (by decide) (by decide)
theorem c4_4_7 : Offers 100000 48000 56000 (4:Fin 8) 2129447 2640151 := join c4_4_5 c4_6_7 (by decide) (by decide) (by decide)
theorem c4_0_7 : Offers 100000 48000 56000 (4:Fin 8) 1619991 2640151 := join c4_0_3 c4_4_7 (by decide) (by decide) (by decide)
theorem c4_8_8 : Offers 100000 48000 56000 (4:Fin 8) 2638903 2766903 := single 100000 48000 56000 329977 (4:Fin 8) pilot_prime_329977 (by decide) (by decide) (by decide)
theorem c4_9_9 : Offers 100000 48000 56000 (4:Fin 8) 2766471 2894471 := single 100000 48000 56000 352489 (4:Fin 8) pilot_prime_352489 (by decide) (by decide) (by decide)
theorem c4_8_9 : Offers 100000 48000 56000 (4:Fin 8) 2638903 2894471 := join c4_8_8 c4_9_9 (by decide) (by decide) (by decide)
theorem c4_10_10 : Offers 100000 48000 56000 (4:Fin 8) 2894311 3022311 := single 100000 48000 56000 375049 (4:Fin 8) pilot_prime_375049 (by decide) (by decide) (by decide)
theorem c4_11_11 : Offers 100000 48000 56000 (4:Fin 8) 3018343 3146343 := single 100000 48000 56000 396937 (4:Fin 8) pilot_prime_396937 (by decide) (by decide) (by decide)
theorem c4_10_11 : Offers 100000 48000 56000 (4:Fin 8) 2894311 3146343 := join c4_10_10 c4_11_11 (by decide) (by decide) (by decide)
theorem c4_8_11 : Offers 100000 48000 56000 (4:Fin 8) 2638903 3146343 := join c4_8_9 c4_10_11 (by decide) (by decide) (by decide)
theorem c4_12_12 : Offers 100000 48000 56000 (4:Fin 8) 3145911 3273911 := single 100000 48000 56000 419449 (4:Fin 8) pilot_prime_419449 (by decide) (by decide) (by decide)
theorem c4_13_13 : Offers 100000 48000 56000 (4:Fin 8) 3273751 3401751 := single 100000 48000 56000 442009 (4:Fin 8) pilot_prime_442009 (by decide) (by decide) (by decide)
theorem c4_12_13 : Offers 100000 48000 56000 (4:Fin 8) 3145911 3401751 := join c4_12_12 c4_13_13 (by decide) (by decide) (by decide)
theorem c4_14_14 : Offers 100000 48000 56000 (4:Fin 8) 3401319 3529319 := single 100000 48000 56000 464521 (4:Fin 8) pilot_prime_464521 (by decide) (by decide) (by decide)
theorem c4_12_14 : Offers 100000 48000 56000 (4:Fin 8) 3145911 3529319 := join c4_12_13 c4_14_14 (by decide) (by decide) (by decide)
theorem c4_8_14 : Offers 100000 48000 56000 (4:Fin 8) 2638903 3529319 := join c4_8_11 c4_12_14 (by decide) (by decide) (by decide)
theorem c4_0_14 : Offers 100000 48000 56000 (4:Fin 8) 1619991 3529319 := join c4_0_7 c4_8_14 (by decide) (by decide) (by decide)
theorem c4_15_15 : Offers 100000 48000 56000 (4:Fin 8) 3526983 3654983 := single 100000 48000 56000 486697 (4:Fin 8) pilot_prime_486697 (by decide) (by decide) (by decide)
theorem c4_16_16 : Offers 100000 48000 56000 (4:Fin 8) 3653191 3781191 := single 100000 48000 56000 508969 (4:Fin 8) pilot_prime_508969 (by decide) (by decide) (by decide)
theorem c4_15_16 : Offers 100000 48000 56000 (4:Fin 8) 3526983 3781191 := join c4_15_15 c4_16_16 (by decide) (by decide) (by decide)
theorem c4_17_17 : Offers 100000 48000 56000 (4:Fin 8) 3780759 3908759 := single 100000 48000 56000 531481 (4:Fin 8) pilot_prime_531481 (by decide) (by decide) (by decide)
theorem c4_18_18 : Offers 100000 48000 56000 (4:Fin 8) 3907783 4035783 := single 100000 48000 56000 553897 (4:Fin 8) pilot_prime_553897 (by decide) (by decide) (by decide)
theorem c4_17_18 : Offers 100000 48000 56000 (4:Fin 8) 3780759 4035783 := join c4_17_17 c4_18_18 (by decide) (by decide) (by decide)
theorem c4_15_18 : Offers 100000 48000 56000 (4:Fin 8) 3526983 4035783 := join c4_15_16 c4_17_18 (by decide) (by decide) (by decide)
theorem c4_19_19 : Offers 100000 48000 56000 (4:Fin 8) 4034807 4162807 := single 100000 48000 56000 576313 (4:Fin 8) pilot_prime_576313 (by decide) (by decide) (by decide)
theorem c4_20_20 : Offers 100000 48000 56000 (4:Fin 8) 4162103 4290103 := single 100000 48000 56000 598777 (4:Fin 8) pilot_prime_598777 (by decide) (by decide) (by decide)
theorem c4_19_20 : Offers 100000 48000 56000 (4:Fin 8) 4034807 4290103 := join c4_19_19 c4_20_20 (by decide) (by decide) (by decide)
theorem c4_21_21 : Offers 100000 48000 56000 (4:Fin 8) 4289943 4417943 := single 100000 48000 56000 621337 (4:Fin 8) pilot_prime_621337 (by decide) (by decide) (by decide)
theorem c4_19_21 : Offers 100000 48000 56000 (4:Fin 8) 4034807 4417943 := join c4_19_20 c4_21_21 (by decide) (by decide) (by decide)
theorem c4_15_21 : Offers 100000 48000 56000 (4:Fin 8) 3526983 4417943 := join c4_15_18 c4_19_21 (by decide) (by decide) (by decide)
theorem c4_22_22 : Offers 100000 48000 56000 (4:Fin 8) 4417511 4545511 := single 100000 48000 56000 643849 (4:Fin 8) pilot_prime_643849 (by decide) (by decide) (by decide)
theorem c4_23_23 : Offers 100000 48000 56000 (4:Fin 8) 4543447 4671447 := single 100000 48000 56000 666073 (4:Fin 8) pilot_prime_666073 (by decide) (by decide) (by decide)
theorem c4_22_23 : Offers 100000 48000 56000 (4:Fin 8) 4417511 4671447 := join c4_22_22 c4_23_23 (by decide) (by decide) (by decide)
theorem c4_24_24 : Offers 100000 48000 56000 (4:Fin 8) 4669927 4797927 := single 100000 48000 56000 688393 (4:Fin 8) pilot_prime_688393 (by decide) (by decide) (by decide)
theorem c4_25_25 : Offers 100000 48000 56000 (4:Fin 8) 4796407 4924407 := single 100000 48000 56000 710713 (4:Fin 8) pilot_prime_710713 (by decide) (by decide) (by decide)
theorem c4_24_25 : Offers 100000 48000 56000 (4:Fin 8) 4669927 4924407 := join c4_24_24 c4_25_25 (by decide) (by decide) (by decide)
theorem c4_22_25 : Offers 100000 48000 56000 (4:Fin 8) 4417511 4924407 := join c4_22_23 c4_24_25 (by decide) (by decide) (by decide)
theorem c4_26_26 : Offers 100000 48000 56000 (4:Fin 8) 4924247 5052247 := single 100000 48000 56000 733273 (4:Fin 8) pilot_prime_733273 (by decide) (by decide) (by decide)
theorem c4_27_27 : Offers 100000 48000 56000 (4:Fin 8) 5051543 5179543 := single 100000 48000 56000 755737 (4:Fin 8) pilot_prime_755737 (by decide) (by decide) (by decide)
theorem c4_26_27 : Offers 100000 48000 56000 (4:Fin 8) 4924247 5179543 := join c4_26_26 c4_27_27 (by decide) (by decide) (by decide)
theorem c4_28_28 : Offers 100000 48000 56000 (4:Fin 8) 5178839 5306839 := single 100000 48000 56000 778201 (4:Fin 8) pilot_prime_778201 (by decide) (by decide) (by decide)
theorem c4_26_28 : Offers 100000 48000 56000 (4:Fin 8) 4924247 5306839 := join c4_26_27 c4_28_28 (by decide) (by decide) (by decide)
theorem c4_22_28 : Offers 100000 48000 56000 (4:Fin 8) 4417511 5306839 := join c4_22_25 c4_26_28 (by decide) (by decide) (by decide)
theorem c4_15_28 : Offers 100000 48000 56000 (4:Fin 8) 3526983 5306839 := join c4_15_21 c4_22_28 (by decide) (by decide) (by decide)
theorem c4_0_28 : Offers 100000 48000 56000 (4:Fin 8) 1619991 5306839 := join c4_0_14 c4_15_28 (by decide) (by decide) (by decide)
theorem c4_29_29 : Offers 100000 48000 56000 (4:Fin 8) 5305319 5433319 := single 100000 48000 56000 800521 (4:Fin 8) pilot_prime_800521 (by decide) (by decide) (by decide)
theorem c4_30_30 : Offers 100000 48000 56000 (4:Fin 8) 5432887 5560887 := single 100000 48000 56000 823033 (4:Fin 8) pilot_prime_823033 (by decide) (by decide) (by decide)
theorem c4_29_30 : Offers 100000 48000 56000 (4:Fin 8) 5305319 5560887 := join c4_29_29 c4_30_30 (by decide) (by decide) (by decide)
theorem c4_31_31 : Offers 100000 48000 56000 (4:Fin 8) 5558551 5686551 := single 100000 48000 56000 845209 (4:Fin 8) pilot_prime_845209 (by decide) (by decide) (by decide)
theorem c4_32_32 : Offers 100000 48000 56000 (4:Fin 8) 5685303 5813303 := single 100000 48000 56000 867577 (4:Fin 8) pilot_prime_867577 (by decide) (by decide) (by decide)
theorem c4_31_32 : Offers 100000 48000 56000 (4:Fin 8) 5558551 5813303 := join c4_31_31 c4_32_32 (by decide) (by decide) (by decide)
theorem c4_29_32 : Offers 100000 48000 56000 (4:Fin 8) 5305319 5813303 := join c4_29_30 c4_31_32 (by decide) (by decide) (by decide)
theorem c4_33_33 : Offers 100000 48000 56000 (4:Fin 8) 5810423 5938423 := single 100000 48000 56000 889657 (4:Fin 8) pilot_prime_889657 (by decide) (by decide) (by decide)
theorem c4_34_34 : Offers 100000 48000 56000 (4:Fin 8) 5938263 6066263 := single 100000 48000 56000 912217 (4:Fin 8) pilot_prime_912217 (by decide) (by decide) (by decide)
theorem c4_33_34 : Offers 100000 48000 56000 (4:Fin 8) 5810423 6066263 := join c4_33_33 c4_34_34 (by decide) (by decide) (by decide)
theorem c4_35_35 : Offers 100000 48000 56000 (4:Fin 8) 6064743 6192743 := single 100000 48000 56000 934537 (4:Fin 8) pilot_prime_934537 (by decide) (by decide) (by decide)
theorem c4_36_36 : Offers 100000 48000 56000 (4:Fin 8) 6192583 6320583 := single 100000 48000 56000 957097 (4:Fin 8) pilot_prime_957097 (by decide) (by decide) (by decide)
theorem c4_35_36 : Offers 100000 48000 56000 (4:Fin 8) 6064743 6320583 := join c4_35_35 c4_36_36 (by decide) (by decide) (by decide)
theorem c4_33_36 : Offers 100000 48000 56000 (4:Fin 8) 5810423 6320583 := join c4_33_34 c4_35_36 (by decide) (by decide) (by decide)
theorem c4_29_36 : Offers 100000 48000 56000 (4:Fin 8) 5305319 6320583 := join c4_29_32 c4_33_36 (by decide) (by decide) (by decide)
theorem c4_37_37 : Offers 100000 48000 56000 (4:Fin 8) 6318791 6446791 := single 100000 48000 56000 979369 (4:Fin 8) pilot_prime_979369 (by decide) (by decide) (by decide)
theorem c4_38_38 : Offers 100000 48000 56000 (4:Fin 8) 6444727 6572727 := single 100000 48000 56000 1001593 (4:Fin 8) pilot_prime_1001593 (by decide) (by decide) (by decide)
theorem c4_37_38 : Offers 100000 48000 56000 (4:Fin 8) 6318791 6572727 := join c4_37_37 c4_38_38 (by decide) (by decide) (by decide)
theorem c4_39_39 : Offers 100000 48000 56000 (4:Fin 8) 6570391 6698391 := single 100000 48000 56000 1023769 (4:Fin 8) pilot_prime_1023769 (by decide) (by decide) (by decide)
theorem c4_40_40 : Offers 100000 48000 56000 (4:Fin 8) 6698231 6826231 := single 100000 48000 56000 1046329 (4:Fin 8) pilot_prime_1046329 (by decide) (by decide) (by decide)
theorem c4_39_40 : Offers 100000 48000 56000 (4:Fin 8) 6570391 6826231 := join c4_39_39 c4_40_40 (by decide) (by decide) (by decide)
theorem c4_37_40 : Offers 100000 48000 56000 (4:Fin 8) 6318791 6826231 := join c4_37_38 c4_39_40 (by decide) (by decide) (by decide)
theorem c4_41_41 : Offers 100000 48000 56000 (4:Fin 8) 6826071 6954071 := single 100000 48000 56000 1068889 (4:Fin 8) pilot_prime_1068889 (by decide) (by decide) (by decide)
theorem c4_42_42 : Offers 100000 48000 56000 (4:Fin 8) 6953639 7081639 := single 100000 48000 56000 1091401 (4:Fin 8) pilot_prime_1091401 (by decide) (by decide) (by decide)
theorem c4_41_42 : Offers 100000 48000 56000 (4:Fin 8) 6826071 7081639 := join c4_41_41 c4_42_42 (by decide) (by decide) (by decide)
theorem c4_43_43 : Offers 100000 48000 56000 (4:Fin 8) 7081479 7209479 := single 100000 48000 56000 1113961 (4:Fin 8) pilot_prime_1113961 (by decide) (by decide) (by decide)
theorem c4_41_43 : Offers 100000 48000 56000 (4:Fin 8) 6826071 7209479 := join c4_41_42 c4_43_43 (by decide) (by decide) (by decide)
theorem c4_37_43 : Offers 100000 48000 56000 (4:Fin 8) 6318791 7209479 := join c4_37_40 c4_41_43 (by decide) (by decide) (by decide)
theorem c4_29_43 : Offers 100000 48000 56000 (4:Fin 8) 5305319 7209479 := join c4_29_36 c4_37_43 (by decide) (by decide) (by decide)
theorem c4_44_44 : Offers 100000 48000 56000 (4:Fin 8) 7208231 7336231 := single 100000 48000 56000 1136329 (4:Fin 8) pilot_prime_1136329 (by decide) (by decide) (by decide)
theorem c4_45_45 : Offers 100000 48000 56000 (4:Fin 8) 7335799 7463799 := single 100000 48000 56000 1158841 (4:Fin 8) pilot_prime_1158841 (by decide) (by decide) (by decide)
theorem c4_44_45 : Offers 100000 48000 56000 (4:Fin 8) 7208231 7463799 := join c4_44_44 c4_45_45 (by decide) (by decide) (by decide)
theorem c4_46_46 : Offers 100000 48000 56000 (4:Fin 8) 7462551 7590551 := single 100000 48000 56000 1181209 (4:Fin 8) pilot_prime_1181209 (by decide) (by decide) (by decide)
theorem c4_47_47 : Offers 100000 48000 56000 (4:Fin 8) 7587127 7715127 := single 100000 48000 56000 1203193 (4:Fin 8) pilot_prime_1203193 (by decide) (by decide) (by decide)
theorem c4_46_47 : Offers 100000 48000 56000 (4:Fin 8) 7462551 7715127 := join c4_46_46 c4_47_47 (by decide) (by decide) (by decide)
theorem c4_44_47 : Offers 100000 48000 56000 (4:Fin 8) 7208231 7715127 := join c4_44_45 c4_46_47 (by decide) (by decide) (by decide)
theorem c4_48_48 : Offers 100000 48000 56000 (4:Fin 8) 7714423 7842423 := single 100000 48000 56000 1225657 (4:Fin 8) pilot_prime_1225657 (by decide) (by decide) (by decide)
theorem c4_49_49 : Offers 100000 48000 56000 (4:Fin 8) 7842263 7970263 := single 100000 48000 56000 1248217 (4:Fin 8) pilot_prime_1248217 (by decide) (by decide) (by decide)
theorem c4_48_49 : Offers 100000 48000 56000 (4:Fin 8) 7714423 7970263 := join c4_48_48 c4_49_49 (by decide) (by decide) (by decide)
theorem c4_50_50 : Offers 100000 48000 56000 (4:Fin 8) 7968743 8096743 := single 100000 48000 56000 1270537 (4:Fin 8) pilot_prime_1270537 (by decide) (by decide) (by decide)
theorem c4_48_50 : Offers 100000 48000 56000 (4:Fin 8) 7714423 8096743 := join c4_48_49 c4_50_50 (by decide) (by decide) (by decide)
theorem c4_44_50 : Offers 100000 48000 56000 (4:Fin 8) 7208231 8096743 := join c4_44_47 c4_48_50 (by decide) (by decide) (by decide)
theorem c4_51_51 : Offers 100000 48000 56000 (4:Fin 8) 8096039 8224039 := single 100000 48000 56000 1293001 (4:Fin 8) pilot_prime_1293001 (by decide) (by decide) (by decide)
theorem c4_52_52 : Offers 100000 48000 56000 (4:Fin 8) 8221703 8349703 := single 100000 48000 56000 1315177 (4:Fin 8) pilot_prime_1315177 (by decide) (by decide) (by decide)
theorem c4_51_52 : Offers 100000 48000 56000 (4:Fin 8) 8096039 8349703 := join c4_51_51 c4_52_52 (by decide) (by decide) (by decide)
theorem c4_53_53 : Offers 100000 48000 56000 (4:Fin 8) 8349271 8477271 := single 100000 48000 56000 1337689 (4:Fin 8) pilot_prime_1337689 (by decide) (by decide) (by decide)
theorem c4_54_54 : Offers 100000 48000 56000 (4:Fin 8) 8476839 8604839 := single 100000 48000 56000 1360201 (4:Fin 8) pilot_prime_1360201 (by decide) (by decide) (by decide)
theorem c4_53_54 : Offers 100000 48000 56000 (4:Fin 8) 8349271 8604839 := join c4_53_53 c4_54_54 (by decide) (by decide) (by decide)
theorem c4_51_54 : Offers 100000 48000 56000 (4:Fin 8) 8096039 8604839 := join c4_51_52 c4_53_54 (by decide) (by decide) (by decide)
theorem c4_55_55 : Offers 100000 48000 56000 (4:Fin 8) 8600871 8728871 := single 100000 48000 56000 1382089 (4:Fin 8) pilot_prime_1382089 (by decide) (by decide) (by decide)
theorem c4_56_56 : Offers 100000 48000 56000 (4:Fin 8) 8728711 8856711 := single 100000 48000 56000 1404649 (4:Fin 8) pilot_prime_1404649 (by decide) (by decide) (by decide)
theorem c4_55_56 : Offers 100000 48000 56000 (4:Fin 8) 8600871 8856711 := join c4_55_55 c4_56_56 (by decide) (by decide) (by decide)
theorem c4_57_57 : Offers 100000 48000 56000 (4:Fin 8) 8855463 8983463 := single 100000 48000 56000 1427017 (4:Fin 8) pilot_prime_1427017 (by decide) (by decide) (by decide)
theorem c4_55_57 : Offers 100000 48000 56000 (4:Fin 8) 8600871 8983463 := join c4_55_56 c4_57_57 (by decide) (by decide) (by decide)
theorem c4_51_57 : Offers 100000 48000 56000 (4:Fin 8) 8096039 8983463 := join c4_51_54 c4_55_57 (by decide) (by decide) (by decide)
theorem c4_44_57 : Offers 100000 48000 56000 (4:Fin 8) 7208231 8983463 := join c4_44_50 c4_51_57 (by decide) (by decide) (by decide)
theorem c4_29_57 : Offers 100000 48000 56000 (4:Fin 8) 5305319 8983463 := join c4_29_43 c4_44_57 (by decide) (by decide) (by decide)
theorem c4_0_57 : Offers 100000 48000 56000 (4:Fin 8) 1619991 8983463 := join c4_0_28 c4_29_57 (by decide) (by decide) (by decide)
theorem c4_58_58 : Offers 100000 48000 56000 (4:Fin 8) 8983303 9111303 := single 100000 48000 56000 1449577 (4:Fin 8) pilot_prime_1449577 (by decide) (by decide) (by decide)
theorem c4_59_59 : Offers 100000 48000 56000 (4:Fin 8) 9111143 9239143 := single 100000 48000 56000 1472137 (4:Fin 8) pilot_prime_1472137 (by decide) (by decide) (by decide)
theorem c4_58_59 : Offers 100000 48000 56000 (4:Fin 8) 8983303 9239143 := join c4_58_58 c4_59_59 (by decide) (by decide) (by decide)
theorem c4_60_60 : Offers 100000 48000 56000 (4:Fin 8) 9238983 9366983 := single 100000 48000 56000 1494697 (4:Fin 8) pilot_prime_1494697 (by decide) (by decide) (by decide)
theorem c4_61_61 : Offers 100000 48000 56000 (4:Fin 8) 9366551 9494551 := single 100000 48000 56000 1517209 (4:Fin 8) pilot_prime_1517209 (by decide) (by decide) (by decide)
theorem c4_60_61 : Offers 100000 48000 56000 (4:Fin 8) 9238983 9494551 := join c4_60_60 c4_61_61 (by decide) (by decide) (by decide)
theorem c4_58_61 : Offers 100000 48000 56000 (4:Fin 8) 8983303 9494551 := join c4_58_59 c4_60_61 (by decide) (by decide) (by decide)
theorem c4_62_62 : Offers 100000 48000 56000 (4:Fin 8) 9494119 9622119 := single 100000 48000 56000 1539721 (4:Fin 8) pilot_prime_1539721 (by decide) (by decide) (by decide)
theorem c4_63_63 : Offers 100000 48000 56000 (4:Fin 8) 9620871 9748871 := single 100000 48000 56000 1562089 (4:Fin 8) pilot_prime_1562089 (by decide) (by decide) (by decide)
theorem c4_62_63 : Offers 100000 48000 56000 (4:Fin 8) 9494119 9748871 := join c4_62_62 c4_63_63 (by decide) (by decide) (by decide)
theorem c4_64_64 : Offers 100000 48000 56000 (4:Fin 8) 9747351 9875351 := single 100000 48000 56000 1584409 (4:Fin 8) pilot_prime_1584409 (by decide) (by decide) (by decide)
theorem c4_65_65 : Offers 100000 48000 56000 (4:Fin 8) 9874919 10002919 := single 100000 48000 56000 1606921 (4:Fin 8) pilot_prime_1606921 (by decide) (by decide) (by decide)
theorem c4_64_65 : Offers 100000 48000 56000 (4:Fin 8) 9747351 10002919 := join c4_64_64 c4_65_65 (by decide) (by decide) (by decide)
theorem c4_62_65 : Offers 100000 48000 56000 (4:Fin 8) 9494119 10002919 := join c4_62_63 c4_64_65 (by decide) (by decide) (by decide)
theorem c4_58_65 : Offers 100000 48000 56000 (4:Fin 8) 8983303 10002919 := join c4_58_61 c4_62_65 (by decide) (by decide) (by decide)
theorem c4_66_66 : Offers 100000 48000 56000 (4:Fin 8) 10001943 10129943 := single 100000 48000 56000 1629337 (4:Fin 8) pilot_prime_1629337 (by decide) (by decide) (by decide)
theorem c4_67_67 : Offers 100000 48000 56000 (4:Fin 8) 10129239 10257239 := single 100000 48000 56000 1651801 (4:Fin 8) pilot_prime_1651801 (by decide) (by decide) (by decide)
theorem c4_66_67 : Offers 100000 48000 56000 (4:Fin 8) 10001943 10257239 := join c4_66_66 c4_67_67 (by decide) (by decide) (by decide)
theorem c4_68_68 : Offers 100000 48000 56000 (4:Fin 8) 10255447 10383447 := single 100000 48000 56000 1674073 (4:Fin 8) pilot_prime_1674073 (by decide) (by decide) (by decide)
theorem c4_69_69 : Offers 100000 48000 56000 (4:Fin 8) 10381111 10509111 := single 100000 48000 56000 1696249 (4:Fin 8) pilot_prime_1696249 (by decide) (by decide) (by decide)
theorem c4_68_69 : Offers 100000 48000 56000 (4:Fin 8) 10255447 10509111 := join c4_68_68 c4_69_69 (by decide) (by decide) (by decide)
theorem c4_66_69 : Offers 100000 48000 56000 (4:Fin 8) 10001943 10509111 := join c4_66_67 c4_68_69 (by decide) (by decide) (by decide)
theorem c4_70_70 : Offers 100000 48000 56000 (4:Fin 8) 10508407 10636407 := single 100000 48000 56000 1718713 (4:Fin 8) pilot_prime_1718713 (by decide) (by decide) (by decide)
theorem c4_71_71 : Offers 100000 48000 56000 (4:Fin 8) 10636247 10764247 := single 100000 48000 56000 1741273 (4:Fin 8) pilot_prime_1741273 (by decide) (by decide) (by decide)
theorem c4_70_71 : Offers 100000 48000 56000 (4:Fin 8) 10508407 10764247 := join c4_70_70 c4_71_71 (by decide) (by decide) (by decide)
theorem c4_72_72 : Offers 100000 48000 56000 (4:Fin 8) 10761639 10889639 := single 100000 48000 56000 1763401 (4:Fin 8) pilot_prime_1763401 (by decide) (by decide) (by decide)
theorem c4_70_72 : Offers 100000 48000 56000 (4:Fin 8) 10508407 10889639 := join c4_70_71 c4_72_72 (by decide) (by decide) (by decide)
theorem c4_66_72 : Offers 100000 48000 56000 (4:Fin 8) 10001943 10889639 := join c4_66_69 c4_70_72 (by decide) (by decide) (by decide)
theorem c4_58_72 : Offers 100000 48000 56000 (4:Fin 8) 8983303 10889639 := join c4_58_65 c4_66_72 (by decide) (by decide) (by decide)
theorem c4_73_73 : Offers 100000 48000 56000 (4:Fin 8) 10889479 11017479 := single 100000 48000 56000 1785961 (4:Fin 8) pilot_prime_1785961 (by decide) (by decide) (by decide)
theorem c4_74_74 : Offers 100000 48000 56000 (4:Fin 8) 11016503 11144503 := single 100000 48000 56000 1808377 (4:Fin 8) pilot_prime_1808377 (by decide) (by decide) (by decide)
theorem c4_73_74 : Offers 100000 48000 56000 (4:Fin 8) 10889479 11144503 := join c4_73_73 c4_74_74 (by decide) (by decide) (by decide)
theorem c4_75_75 : Offers 100000 48000 56000 (4:Fin 8) 11144071 11272071 := single 100000 48000 56000 1830889 (4:Fin 8) pilot_prime_1830889 (by decide) (by decide) (by decide)
theorem c4_76_76 : Offers 100000 48000 56000 (4:Fin 8) 11270551 11398551 := single 100000 48000 56000 1853209 (4:Fin 8) pilot_prime_1853209 (by decide) (by decide) (by decide)
theorem c4_75_76 : Offers 100000 48000 56000 (4:Fin 8) 11144071 11398551 := join c4_75_75 c4_76_76 (by decide) (by decide) (by decide)
theorem c4_73_76 : Offers 100000 48000 56000 (4:Fin 8) 10889479 11398551 := join c4_73_74 c4_75_76 (by decide) (by decide) (by decide)
theorem c4_77_77 : Offers 100000 48000 56000 (4:Fin 8) 11397031 11525031 := single 100000 48000 56000 1875529 (4:Fin 8) pilot_prime_1875529 (by decide) (by decide) (by decide)
theorem c4_78_78 : Offers 100000 48000 56000 (4:Fin 8) 11523239 11651239 := single 100000 48000 56000 1897801 (4:Fin 8) pilot_prime_1897801 (by decide) (by decide) (by decide)
theorem c4_77_78 : Offers 100000 48000 56000 (4:Fin 8) 11397031 11651239 := join c4_77_77 c4_78_78 (by decide) (by decide) (by decide)
theorem c4_79_79 : Offers 100000 48000 56000 (4:Fin 8) 11651079 11779079 := single 100000 48000 56000 1920361 (4:Fin 8) pilot_prime_1920361 (by decide) (by decide) (by decide)
theorem c4_77_79 : Offers 100000 48000 56000 (4:Fin 8) 11397031 11779079 := join c4_77_78 c4_79_79 (by decide) (by decide) (by decide)
theorem c4_73_79 : Offers 100000 48000 56000 (4:Fin 8) 10889479 11779079 := join c4_73_76 c4_77_79 (by decide) (by decide) (by decide)
theorem c4_80_80 : Offers 100000 48000 56000 (4:Fin 8) 11778647 11906647 := single 100000 48000 56000 1942873 (4:Fin 8) pilot_prime_1942873 (by decide) (by decide) (by decide)
theorem c4_81_81 : Offers 100000 48000 56000 (4:Fin 8) 11905671 12033671 := single 100000 48000 56000 1965289 (4:Fin 8) pilot_prime_1965289 (by decide) (by decide) (by decide)
theorem c4_80_81 : Offers 100000 48000 56000 (4:Fin 8) 11778647 12033671 := join c4_80_80 c4_81_81 (by decide) (by decide) (by decide)
theorem c4_82_82 : Offers 100000 48000 56000 (4:Fin 8) 12033511 12161511 := single 100000 48000 56000 1987849 (4:Fin 8) pilot_prime_1987849 (by decide) (by decide) (by decide)
theorem c4_83_83 : Offers 100000 48000 56000 (4:Fin 8) 12158903 12286903 := single 100000 48000 56000 2009977 (4:Fin 8) pilot_prime_2009977 (by decide) (by decide) (by decide)
theorem c4_82_83 : Offers 100000 48000 56000 (4:Fin 8) 12033511 12286903 := join c4_82_82 c4_83_83 (by decide) (by decide) (by decide)
theorem c4_80_83 : Offers 100000 48000 56000 (4:Fin 8) 11778647 12286903 := join c4_80_81 c4_82_83 (by decide) (by decide) (by decide)
theorem c4_84_84 : Offers 100000 48000 56000 (4:Fin 8) 12286471 12414471 := single 100000 48000 56000 2032489 (4:Fin 8) pilot_prime_2032489 (by decide) (by decide) (by decide)
theorem c4_85_85 : Offers 100000 48000 56000 (4:Fin 8) 12412679 12540679 := single 100000 48000 56000 2054761 (4:Fin 8) pilot_prime_2054761 (by decide) (by decide) (by decide)
theorem c4_84_85 : Offers 100000 48000 56000 (4:Fin 8) 12286471 12540679 := join c4_84_84 c4_85_85 (by decide) (by decide) (by decide)
theorem c4_86_86 : Offers 100000 48000 56000 (4:Fin 8) 12540519 12668519 := single 100000 48000 56000 2077321 (4:Fin 8) pilot_prime_2077321 (by decide) (by decide) (by decide)
theorem c4_84_86 : Offers 100000 48000 56000 (4:Fin 8) 12286471 12668519 := join c4_84_85 c4_86_86 (by decide) (by decide) (by decide)
theorem c4_80_86 : Offers 100000 48000 56000 (4:Fin 8) 11778647 12668519 := join c4_80_83 c4_84_86 (by decide) (by decide) (by decide)
theorem c4_73_86 : Offers 100000 48000 56000 (4:Fin 8) 10889479 12668519 := join c4_73_79 c4_80_86 (by decide) (by decide) (by decide)
theorem c4_58_86 : Offers 100000 48000 56000 (4:Fin 8) 8983303 12668519 := join c4_58_72 c4_73_86 (by decide) (by decide) (by decide)
theorem c4_87_87 : Offers 100000 48000 56000 (4:Fin 8) 12666999 12794999 := single 100000 48000 56000 2099641 (4:Fin 8) pilot_prime_2099641 (by decide) (by decide) (by decide)
theorem c4_88_88 : Offers 100000 48000 56000 (4:Fin 8) 12793751 12921751 := single 100000 48000 56000 2122009 (4:Fin 8) pilot_prime_2122009 (by decide) (by decide) (by decide)
theorem c4_87_88 : Offers 100000 48000 56000 (4:Fin 8) 12666999 12921751 := join c4_87_87 c4_88_88 (by decide) (by decide) (by decide)
theorem c4_89_89 : Offers 100000 48000 56000 (4:Fin 8) 12919143 13047143 := single 100000 48000 56000 2144137 (4:Fin 8) pilot_prime_2144137 (by decide) (by decide) (by decide)
theorem c4_90_90 : Offers 100000 48000 56000 (4:Fin 8) 13046439 13174439 := single 100000 48000 56000 2166601 (4:Fin 8) pilot_prime_2166601 (by decide) (by decide) (by decide)
theorem c4_89_90 : Offers 100000 48000 56000 (4:Fin 8) 12919143 13174439 := join c4_89_89 c4_90_90 (by decide) (by decide) (by decide)
theorem c4_87_90 : Offers 100000 48000 56000 (4:Fin 8) 12666999 13174439 := join c4_87_88 c4_89_90 (by decide) (by decide) (by decide)
theorem c4_91_91 : Offers 100000 48000 56000 (4:Fin 8) 13173463 13301463 := single 100000 48000 56000 2189017 (4:Fin 8) pilot_prime_2189017 (by decide) (by decide) (by decide)
theorem c4_92_92 : Offers 100000 48000 56000 (4:Fin 8) 13301303 13429303 := single 100000 48000 56000 2211577 (4:Fin 8) pilot_prime_2211577 (by decide) (by decide) (by decide)
theorem c4_91_92 : Offers 100000 48000 56000 (4:Fin 8) 13173463 13429303 := join c4_91_91 c4_92_92 (by decide) (by decide) (by decide)
theorem c4_93_93 : Offers 100000 48000 56000 (4:Fin 8) 13428327 13556327 := single 100000 48000 56000 2233993 (4:Fin 8) pilot_prime_2233993 (by decide) (by decide) (by decide)
theorem c4_91_93 : Offers 100000 48000 56000 (4:Fin 8) 13173463 13556327 := join c4_91_92 c4_93_93 (by decide) (by decide) (by decide)
theorem c4_87_93 : Offers 100000 48000 56000 (4:Fin 8) 12666999 13556327 := join c4_87_90 c4_91_93 (by decide) (by decide) (by decide)
theorem c4_94_94 : Offers 100000 48000 56000 (4:Fin 8) 13555079 13683079 := single 100000 48000 56000 2256361 (4:Fin 8) pilot_prime_2256361 (by decide) (by decide) (by decide)
theorem c4_95_95 : Offers 100000 48000 56000 (4:Fin 8) 13681831 13809831 := single 100000 48000 56000 2278729 (4:Fin 8) pilot_prime_2278729 (by decide) (by decide) (by decide)
theorem c4_94_95 : Offers 100000 48000 56000 (4:Fin 8) 13555079 13809831 := join c4_94_94 c4_95_95 (by decide) (by decide) (by decide)
theorem c4_96_96 : Offers 100000 48000 56000 (4:Fin 8) 13809399 13937399 := single 100000 48000 56000 2301241 (4:Fin 8) pilot_prime_2301241 (by decide) (by decide) (by decide)
theorem c4_97_97 : Offers 100000 48000 56000 (4:Fin 8) 13937239 14065239 := single 100000 48000 56000 2323801 (4:Fin 8) pilot_prime_2323801 (by decide) (by decide) (by decide)
theorem c4_96_97 : Offers 100000 48000 56000 (4:Fin 8) 13809399 14065239 := join c4_96_96 c4_97_97 (by decide) (by decide) (by decide)
theorem c4_94_97 : Offers 100000 48000 56000 (4:Fin 8) 13555079 14065239 := join c4_94_95 c4_96_97 (by decide) (by decide) (by decide)
theorem c4_98_98 : Offers 100000 48000 56000 (4:Fin 8) 14064807 14192807 := single 100000 48000 56000 2346313 (4:Fin 8) pilot_prime_2346313 (by decide) (by decide) (by decide)
theorem c4_99_99 : Offers 100000 48000 56000 (4:Fin 8) 14190743 14318743 := single 100000 48000 56000 2368537 (4:Fin 8) pilot_prime_2368537 (by decide) (by decide) (by decide)
theorem c4_98_99 : Offers 100000 48000 56000 (4:Fin 8) 14064807 14318743 := join c4_98_98 c4_99_99 (by decide) (by decide) (by decide)
theorem c4_100_100 : Offers 100000 48000 56000 (4:Fin 8) 14318583 14446583 := single 100000 48000 56000 2391097 (4:Fin 8) pilot_prime_2391097 (by decide) (by decide) (by decide)
theorem c4_98_100 : Offers 100000 48000 56000 (4:Fin 8) 14064807 14446583 := join c4_98_99 c4_100_100 (by decide) (by decide) (by decide)
theorem c4_94_100 : Offers 100000 48000 56000 (4:Fin 8) 13555079 14446583 := join c4_94_97 c4_98_100 (by decide) (by decide) (by decide)
theorem c4_87_100 : Offers 100000 48000 56000 (4:Fin 8) 12666999 14446583 := join c4_87_93 c4_94_100 (by decide) (by decide) (by decide)
theorem c4_101_101 : Offers 100000 48000 56000 (4:Fin 8) 14446423 14574423 := single 100000 48000 56000 2413657 (4:Fin 8) pilot_prime_2413657 (by decide) (by decide) (by decide)
theorem c4_102_102 : Offers 100000 48000 56000 (4:Fin 8) 14573719 14701719 := single 100000 48000 56000 2436121 (4:Fin 8) pilot_prime_2436121 (by decide) (by decide) (by decide)
theorem c4_101_102 : Offers 100000 48000 56000 (4:Fin 8) 14446423 14701719 := join c4_101_101 c4_102_102 (by decide) (by decide) (by decide)
theorem c4_103_103 : Offers 100000 48000 56000 (4:Fin 8) 14701559 14829559 := single 100000 48000 56000 2458681 (4:Fin 8) pilot_prime_2458681 (by decide) (by decide) (by decide)
theorem c4_104_104 : Offers 100000 48000 56000 (4:Fin 8) 14828583 14956583 := single 100000 48000 56000 2481097 (4:Fin 8) pilot_prime_2481097 (by decide) (by decide) (by decide)
theorem c4_103_104 : Offers 100000 48000 56000 (4:Fin 8) 14701559 14956583 := join c4_103_103 c4_104_104 (by decide) (by decide) (by decide)
theorem c4_101_104 : Offers 100000 48000 56000 (4:Fin 8) 14446423 14956583 := join c4_101_102 c4_103_104 (by decide) (by decide) (by decide)
theorem c4_105_105 : Offers 100000 48000 56000 (4:Fin 8) 14955607 15083607 := single 100000 48000 56000 2503513 (4:Fin 8) pilot_prime_2503513 (by decide) (by decide) (by decide)
theorem c4_106_106 : Offers 100000 48000 56000 (4:Fin 8) 15078279 15206279 := single 100000 48000 56000 2525161 (4:Fin 8) pilot_prime_2525161 (by decide) (by decide) (by decide)
theorem c4_105_106 : Offers 100000 48000 56000 (4:Fin 8) 14955607 15206279 := join c4_105_105 c4_106_106 (by decide) (by decide) (by decide)
theorem c4_107_107 : Offers 100000 48000 56000 (4:Fin 8) 15205031 15333031 := single 100000 48000 56000 2547529 (4:Fin 8) pilot_prime_2547529 (by decide) (by decide) (by decide)
theorem c4_105_107 : Offers 100000 48000 56000 (4:Fin 8) 14955607 15333031 := join c4_105_106 c4_107_107 (by decide) (by decide) (by decide)
theorem c4_101_107 : Offers 100000 48000 56000 (4:Fin 8) 14446423 15333031 := join c4_101_104 c4_105_107 (by decide) (by decide) (by decide)
theorem c4_108_108 : Offers 100000 48000 56000 (4:Fin 8) 15330967 15458967 := single 100000 48000 56000 2569753 (4:Fin 8) pilot_prime_2569753 (by decide) (by decide) (by decide)
theorem c4_109_109 : Offers 100000 48000 56000 (4:Fin 8) 15455543 15583543 := single 100000 48000 56000 2591737 (4:Fin 8) pilot_prime_2591737 (by decide) (by decide) (by decide)
theorem c4_108_109 : Offers 100000 48000 56000 (4:Fin 8) 15330967 15583543 := join c4_108_108 c4_109_109 (by decide) (by decide) (by decide)
theorem c4_110_110 : Offers 100000 48000 56000 (4:Fin 8) 15580663 15708663 := single 100000 48000 56000 2613817 (4:Fin 8) pilot_prime_2613817 (by decide) (by decide) (by decide)
theorem c4_111_111 : Offers 100000 48000 56000 (4:Fin 8) 15707687 15835687 := single 100000 48000 56000 2636233 (4:Fin 8) pilot_prime_2636233 (by decide) (by decide) (by decide)
theorem c4_110_111 : Offers 100000 48000 56000 (4:Fin 8) 15580663 15835687 := join c4_110_110 c4_111_111 (by decide) (by decide) (by decide)
theorem c4_108_111 : Offers 100000 48000 56000 (4:Fin 8) 15330967 15835687 := join c4_108_109 c4_110_111 (by decide) (by decide) (by decide)
theorem c4_112_112 : Offers 100000 48000 56000 (4:Fin 8) 15835527 15963527 := single 100000 48000 56000 2658793 (4:Fin 8) pilot_prime_2658793 (by decide) (by decide) (by decide)
theorem c4_113_113 : Offers 100000 48000 56000 (4:Fin 8) 15961463 16089463 := single 100000 48000 56000 2681017 (4:Fin 8) pilot_prime_2681017 (by decide) (by decide) (by decide)
theorem c4_112_113 : Offers 100000 48000 56000 (4:Fin 8) 15835527 16089463 := join c4_112_112 c4_113_113 (by decide) (by decide) (by decide)
theorem c4_114_114 : Offers 100000 48000 56000 (4:Fin 8) 16089303 16217303 := single 100000 48000 56000 2703577 (4:Fin 8) pilot_prime_2703577 (by decide) (by decide) (by decide)
theorem c4_112_114 : Offers 100000 48000 56000 (4:Fin 8) 15835527 16217303 := join c4_112_113 c4_114_114 (by decide) (by decide) (by decide)
theorem c4_108_114 : Offers 100000 48000 56000 (4:Fin 8) 15330967 16217303 := join c4_108_111 c4_112_114 (by decide) (by decide) (by decide)
theorem c4_101_114 : Offers 100000 48000 56000 (4:Fin 8) 14446423 16217303 := join c4_101_107 c4_108_114 (by decide) (by decide) (by decide)
theorem c4_87_114 : Offers 100000 48000 56000 (4:Fin 8) 12666999 16217303 := join c4_87_100 c4_101_114 (by decide) (by decide) (by decide)
theorem c4_58_114 : Offers 100000 48000 56000 (4:Fin 8) 8983303 16217303 := join c4_58_86 c4_87_114 (by decide) (by decide) (by decide)
theorem c4_0_114 : Offers 100000 48000 56000 (4:Fin 8) 1619991 16217303 := join c4_0_57 c4_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150223 : Nat.Prime 150223 := prime_cert%
  [small {2; 3; 11; 569},
   pock (25037, 2, 2 ^ 2 * 11 * 569),
   pock (150223, 13, 2 * 3 * 25037)]

theorem pilot_prime_172687 : Nat.Prime 172687 := prime_cert%
  [small {2; 3; 17; 1693},
   pock (172687, 3, 2 * 3 * 17 * 1693)]

theorem pilot_prime_195103 : Nat.Prime 195103 := prime_cert%
  [small {2; 3; 7; 43},
   pock (3613, 2, 2 ^ 2 * 3 * 7 * 43),
   pock (195103, 5, 2 * 3 ^ 3 * 3613)]

theorem pilot_prime_217519 : Nat.Prime 217519 := prime_cert%
  [small {2; 3; 7; 863},
   pock (5179, 2, 2 * 3 * 863),
   pock (217519, 6, 2 * 3 * 7 * 5179)]

theorem pilot_prime_239263 : Nat.Prime 239263 := prime_cert%
  [small {2; 3; 11; 151},
   pock (3323, 2, 2 * 11 * 151),
   pock (39877, 2, 2 ^ 2 * 3 * 3323),
   pock (239263, 3, 2 * 3 * 39877)]

theorem pilot_prime_261823 : Nat.Prime 261823 := prime_cert%
  [small {2; 3; 11; 661},
   pock (3967, 6, 2 * 3 * 661),
   pock (261823, 3, 2 * 3 * 11 * 3967)]

theorem pilot_prime_284191 : Nat.Prime 284191 := prime_cert%
  [small {2; 3; 5; 37},
   pock (9473, 3, 2 ^ 8 * 37),
   pock (284191, 3, 2 * 3 * 5 * 9473)]

theorem pilot_prime_306703 : Nat.Prime 306703 := prime_cert%
  [small {2; 3; 11; 1549},
   pock (306703, 5, 2 * 3 ^ 2 * 11 * 1549)]

theorem pilot_prime_329167 : Nat.Prime 329167 := prime_cert%
  [small {2; 3; 41; 223},
   pock (18287, 5, 2 * 41 * 223),
   pock (329167, 3, 2 * 3 ^ 2 * 18287)]

theorem pilot_prime_351727 : Nat.Prime 351727 := prime_cert%
  [small {2; 3; 31; 61},
   pock (351727, 3, 2 * 3 * 31 ^ 2 * 61)]

theorem pilot_prime_374287 : Nat.Prime 374287 := prime_cert%
  [small {2; 3; 11; 53; 107},
   pock (374287, 7, 2 * 3 * 11 * 53 * 107)]

theorem pilot_prime_396703 : Nat.Prime 396703 := prime_cert%
  [small {2; 3; 17},
   pock (3673, 5, 2 ^ 3 * 3 ^ 3 * 17),
   pock (22039, 6, 2 * 3 * 3673),
   pock (396703, 3, 2 * 3 ^ 2 * 22039)]

theorem pilot_prime_418927 : Nat.Prime 418927 := prime_cert%
  [small {2; 3; 5; 349},
   pock (3491, 2, 2 * 5 * 349),
   pock (69821, 7, 2 ^ 2 * 5 * 3491),
   pock (418927, 5, 2 * 3 * 69821)]

theorem pilot_prime_441247 : Nat.Prime 441247 := prime_cert%
  [small {2; 3; 7; 13; 101},
   pock (5657, 3, 2 ^ 3 * 7 * 101),
   pock (441247, 5, 2 * 3 * 13 * 5657)]

theorem pilot_prime_463807 : Nat.Prime 463807 := prime_cert%
  [small {2; 3; 7; 409},
   pock (463807, 3, 2 * 3 ^ 4 * 7 * 409)]

theorem pilot_prime_486223 : Nat.Prime 486223 := prime_cert%
  [small {2; 3; 11; 53; 139},
   pock (486223, 11, 2 * 3 * 11 * 53 * 139)]

theorem pilot_prime_508159 : Nat.Prime 508159 := prime_cert%
  [small {2; 3; 7; 37; 109},
   pock (508159, 3, 2 * 3 ^ 2 * 7 * 37 * 109)]

theorem pilot_prime_530527 : Nat.Prime 530527 := prime_cert%
  [small {2; 3; 29; 127},
   pock (3049, 11, 2 ^ 3 * 3 * 127),
   pock (530527, 10, 2 * 3 * 29 * 3049)]

theorem pilot_prime_552991 : Nat.Prime 552991 := prime_cert%
  [small {2; 3; 5},
   pock (18433, 5, 2 ^ 11 * 3 ^ 2),
   pock (552991, 15, 2 * 3 * 5 * 18433)]

theorem pilot_prime_575551 : Nat.Prime 575551 := prime_cert%
  [small {2; 3; 5; 1279},
   pock (575551, 6, 2 * 3 ^ 2 * 5 ^ 2 * 1279)]

theorem pilot_prime_597967 : Nat.Prime 597967 := prime_cert%
  [small {2; 3; 5; 11; 151},
   pock (99661, 2, 2 ^ 2 * 3 * 5 * 11 * 151),
   pock (597967, 3, 2 * 3 * 99661)]

theorem pilot_prime_620383 : Nat.Prime 620383 := prime_cert%
  [small {2; 3; 5; 7; 211},
   pock (14771, 2, 2 * 5 * 7 * 211),
   pock (620383, 3, 2 * 3 * 7 * 14771)]

theorem pilot_prime_642799 : Nat.Prime 642799 := prime_cert%
  [small {2; 3; 13; 41; 67},
   pock (642799, 3, 2 * 3 ^ 2 * 13 * 41 * 67)]

theorem pilot_prime_665359 : Nat.Prime 665359 := prime_cert%
  [small {2; 3; 173; 641},
   pock (665359, 3, 2 * 3 * 173 * 641)]

theorem pilot_prime_687823 : Nat.Prime 687823 := prime_cert%
  [small {2; 3; 29; 59; 67},
   pock (687823, 6, 2 * 3 * 29 * 59 * 67)]

theorem pilot_prime_710383 : Nat.Prime 710383 := prime_cert%
  [small {2; 3; 197; 601},
   pock (710383, 3, 2 * 3 * 197 * 601)]

theorem pilot_prime_732943 : Nat.Prime 732943 := prime_cert%
  [small {2; 3; 7; 277},
   pock (732943, 5, 2 * 3 ^ 3 * 7 ^ 2 * 277)]

theorem pilot_prime_755311 : Nat.Prime 755311 := prime_cert%
  [small {2; 3; 5; 17; 1481},
   pock (755311, 3, 2 * 3 * 5 * 17 * 1481)]

theorem pilot_prime_777871 : Nat.Prime 777871 := prime_cert%
  [small {2; 3; 5; 43; 67},
   pock (777871, 6, 2 * 3 ^ 3 * 5 * 43 * 67)]

theorem pilot_prime_800287 : Nat.Prime 800287 := prime_cert%
  [small {2; 3; 83; 1607},
   pock (800287, 5, 2 * 3 * 83 * 1607)]

theorem pilot_prime_822607 : Nat.Prime 822607 := prime_cert%
  [small {2; 3; 71; 1931},
   pock (822607, 3, 2 * 3 * 71 * 1931)]

theorem pilot_prime_845167 : Nat.Prime 845167 := prime_cert%
  [small {2; 3; 5; 7; 503},
   pock (10061, 3, 2 ^ 2 * 5 * 503),
   pock (20123, 2, 2 * 10061),
   pock (845167, 7, 2 * 3 * 7 * 20123)]

theorem pilot_prime_867679 : Nat.Prime 867679 := prime_cert%
  [small {2; 3; 7; 73; 283},
   pock (867679, 3, 2 * 3 * 7 * 73 * 283)]

theorem pilot_prime_889951 : Nat.Prime 889951 := prime_cert%
  [small {2; 3; 5; 17; 349},
   pock (889951, 23, 2 * 3 * 5 ^ 2 * 17 * 349)]

theorem pilot_prime_912511 : Nat.Prime 912511 := prime_cert%
  [small {2; 3; 5; 37; 137},
   pock (10139, 2, 2 * 37 * 137),
   pock (912511, 3, 2 * 3 ^ 2 * 5 * 10139)]

theorem pilot_prime_935071 : Nat.Prime 935071 := prime_cert%
  [small {2; 3; 5; 71; 439},
   pock (935071, 11, 2 * 3 * 5 * 71 * 439)]

theorem pilot_prime_957247 : Nat.Prime 957247 := prime_cert%
  [small {2; 3; 5; 2659},
   pock (159541, 2, 2 ^ 2 * 3 * 5 * 2659),
   pock (957247, 5, 2 * 3 * 159541)]

theorem pilot_prime_979807 : Nat.Prime 979807 := prime_cert%
  [small {2; 3; 73; 2237},
   pock (979807, 3, 2 * 3 * 73 * 2237)]

theorem pilot_prime_1001983 : Nat.Prime 1001983 := prime_cert%
  [small {2; 3; 31; 2693},
   pock (5387, 2, 2 * 2693),
   pock (1001983, 3, 2 * 3 * 31 * 5387)]

theorem pilot_prime_1024399 : Nat.Prime 1024399 := prime_cert%
  [small {2; 3; 5; 7; 271},
   pock (56911, 3, 2 * 3 * 5 * 7 * 271),
   pock (1024399, 3, 2 * 3 ^ 2 * 56911)]

theorem pilot_prime_1046959 : Nat.Prime 1046959 := prime_cert%
  [small {2; 3; 11; 29; 547},
   pock (1046959, 3, 2 * 3 * 11 * 29 * 547)]

theorem pilot_prime_1069183 : Nat.Prime 1069183 := prime_cert%
  [small {2; 3; 17; 1747},
   pock (59399, 7, 2 * 17 * 1747),
   pock (1069183, 3, 2 * 3 ^ 2 * 59399)]

theorem pilot_prime_1091551 : Nat.Prime 1091551 := prime_cert%
  [small {2; 3; 5; 19; 383},
   pock (1091551, 3, 2 * 3 * 5 ^ 2 * 19 * 383)]

theorem pilot_prime_1114111 : Nat.Prime 1114111 := prime_cert%
  [small {2; 3; 5; 2063},
   pock (12379, 2, 2 * 3 * 2063),
   pock (1114111, 3, 2 * 3 ^ 2 * 5 * 12379)]

theorem pilot_prime_1136623 : Nat.Prime 1136623 := prime_cert%
  [small {2; 3; 13; 607},
   pock (3643, 2, 2 * 3 * 607),
   pock (189437, 2, 2 ^ 2 * 13 * 3643),
   pock (1136623, 5, 2 * 3 * 189437)]

theorem pilot_prime_1159087 : Nat.Prime 1159087 := prime_cert%
  [small {2; 3; 5; 13; 743},
   pock (193181, 2, 2 ^ 2 * 5 * 13 * 743),
   pock (1159087, 3, 2 * 3 * 193181)]

theorem pilot_prime_1181647 : Nat.Prime 1181647 := prime_cert%
  [small {2; 3; 7; 521},
   pock (65647, 3, 2 * 3 ^ 2 * 7 * 521),
   pock (1181647, 3, 2 * 3 ^ 2 * 65647)]

theorem pilot_prime_1204207 : Nat.Prime 1204207 := prime_cert%
  [small {2; 3; 419; 479},
   pock (1204207, 3, 2 * 3 * 419 * 479)]

theorem pilot_prime_1226767 : Nat.Prime 1226767 := prime_cert%
  [small {2; 3; 5; 19; 269},
   pock (10223, 5, 2 * 19 * 269),
   pock (204461, 3, 2 ^ 2 * 5 * 10223),
   pock (1226767, 3, 2 * 3 * 204461)]

theorem pilot_prime_1248991 : Nat.Prime 1248991 := prime_cert%
  [small {2; 3; 5; 17; 31; 79},
   pock (1248991, 6, 2 * 3 * 5 * 17 * 31 * 79)]

theorem pilot_prime_1271551 : Nat.Prime 1271551 := prime_cert%
  [small {2; 3; 5; 7; 173},
   pock (1271551, 6, 2 * 3 * 5 ^ 2 * 7 ^ 2 * 173)]

theorem pilot_prime_1293967 : Nat.Prime 1293967 := prime_cert%
  [small {2; 3; 5; 599},
   pock (11981, 2, 2 ^ 2 * 5 * 599),
   pock (71887, 3, 2 * 3 * 11981),
   pock (1293967, 6, 2 * 3 ^ 2 * 71887)]

theorem pilot_prime_1316527 : Nat.Prime 1316527 := prime_cert%
  [small {2; 3; 11; 13; 59},
   pock (3719, 7, 2 * 11 * 13 ^ 2),
   pock (1316527, 3, 2 * 3 * 59 * 3719)]

theorem pilot_prime_1339087 : Nat.Prime 1339087 := prime_cert%
  [small {2; 3; 7; 19; 839},
   pock (31883, 2, 2 * 19 * 839),
   pock (1339087, 3, 2 * 3 * 7 * 31883)]

theorem pilot_prime_1361599 : Nat.Prime 1361599 := prime_cert%
  [small {2; 3; 7; 17; 1907},
   pock (1361599, 6, 2 * 3 * 7 * 17 * 1907)]

theorem pilot_prime_1383583 : Nat.Prime 1383583 := prime_cert%
  [small {2; 3; 1201},
   pock (57649, 13, 2 ^ 4 * 3 * 1201),
   pock (230597, 2, 2 ^ 2 * 57649),
   pock (1383583, 6, 2 * 3 * 230597)]

theorem pilot_prime_1405759 : Nat.Prime 1405759 := prime_cert%
  [small {2; 3; 1627},
   pock (58573, 2, 2 ^ 2 * 3 ^ 2 * 1627),
   pock (234293, 2, 2 ^ 2 * 58573),
   pock (1405759, 3, 2 * 3 * 234293)]

theorem pilot_prime_1428127 : Nat.Prime 1428127 := prime_cert%
  [small {2; 3; 7; 37; 919},
   pock (1428127, 5, 2 * 3 * 7 * 37 * 919)]

theorem pilot_prime_1450639 : Nat.Prime 1450639 := prime_cert%
  [small {2; 3; 7; 29; 397},
   pock (1450639, 6, 2 * 3 ^ 2 * 7 * 29 * 397)]

theorem pilot_prime_1473103 : Nat.Prime 1473103 := prime_cert%
  [small {2; 3; 17; 29; 83},
   pock (81839, 7, 2 * 17 * 29 * 83),
   pock (1473103, 3, 2 * 3 ^ 2 * 81839)]

theorem pilot_prime_1495567 : Nat.Prime 1495567 := prime_cert%
  [small {2; 3; 19; 1093},
   pock (4373, 2, 2 ^ 2 * 1093),
   pock (1495567, 3, 2 * 3 ^ 2 * 19 * 4373)]

theorem pilot_prime_1517983 : Nat.Prime 1517983 := prime_cert%
  [small {2; 3; 431; 587},
   pock (1517983, 5, 2 * 3 * 431 * 587)]

theorem pilot_prime_1540543 : Nat.Prime 1540543 := prime_cert%
  [small {2; 3; 1783},
   pock (64189, 2, 2 ^ 2 * 3 ^ 2 * 1783),
   pock (256757, 2, 2 ^ 2 * 64189),
   pock (1540543, 3, 2 * 3 * 256757)]

theorem pilot_prime_1562863 : Nat.Prime 1562863 := prime_cert%
  [small {2; 3; 7; 127; 293},
   pock (1562863, 3, 2 * 3 * 7 * 127 * 293)]

theorem pilot_prime_1585279 : Nat.Prime 1585279 := prime_cert%
  [small {2; 3; 31; 947},
   pock (1585279, 3, 2 * 3 ^ 3 * 31 * 947)]

theorem pilot_prime_1607839 : Nat.Prime 1607839 := prime_cert%
  [small {2; 3; 23; 61; 191},
   pock (1607839, 6, 2 * 3 * 23 * 61 * 191)]

theorem pilot_prime_1630399 : Nat.Prime 1630399 := prime_cert%
  [small {2; 3; 7; 11},
   pock (3529, 17, 2 ^ 3 * 3 ^ 2 * 7 ^ 2),
   pock (1630399, 3, 2 * 3 * 7 * 11 * 3529)]

theorem pilot_prime_1652863 : Nat.Prime 1652863 := prime_cert%
  [small {2; 3; 7; 79; 83},
   pock (3319, 6, 2 * 3 * 7 * 79),
   pock (1652863, 5, 2 * 3 * 83 * 3319)]

theorem pilot_prime_1675327 : Nat.Prime 1675327 := prime_cert%
  [small {2; 3; 5; 23; 607},
   pock (279221, 3, 2 ^ 2 * 5 * 23 * 607),
   pock (1675327, 3, 2 * 3 * 279221)]

theorem pilot_prime_1697887 : Nat.Prime 1697887 := prime_cert%
  [small {2; 3; 79; 199},
   pock (94327, 3, 2 * 3 * 79 * 199),
   pock (1697887, 3, 2 * 3 ^ 2 * 94327)]

theorem pilot_prime_1720399 : Nat.Prime 1720399 := prime_cert%
  [small {2; 3; 97; 739},
   pock (286733, 2, 2 ^ 2 * 97 * 739),
   pock (1720399, 3, 2 * 3 * 286733)]

theorem pilot_prime_1742527 : Nat.Prime 1742527 := prime_cert%
  [small {2; 3; 23; 61},
   pock (1742527, 3, 2 * 3 ^ 3 * 23 ^ 2 * 61)]

theorem pilot_prime_1765087 : Nat.Prime 1765087 := prime_cert%
  [small {2; 3; 5; 19; 43},
   pock (4903, 3, 2 * 3 * 19 * 43),
   pock (294181, 2, 2 ^ 2 * 3 * 5 * 4903),
   pock (1765087, 3, 2 * 3 * 294181)]

theorem pilot_prime_1787407 : Nat.Prime 1787407 := prime_cert%
  [small {2; 3; 13; 19; 67},
   pock (15679, 11, 2 * 3 ^ 2 * 13 * 67),
   pock (1787407, 3, 2 * 3 * 19 * 15679)]

theorem pilot_prime_1809967 : Nat.Prime 1809967 := prime_cert%
  [small {2; 3; 31; 37; 263},
   pock (1809967, 11, 2 * 3 * 31 * 37 * 263)]

theorem pilot_prime_1832239 : Nat.Prime 1832239 := prime_cert%
  [small {2; 3; 137; 743},
   pock (1832239, 3, 2 * 3 ^ 2 * 137 * 743)]

theorem pilot_prime_1854703 : Nat.Prime 1854703 := prime_cert%
  [small {2; 3; 167; 617},
   pock (1854703, 5, 2 * 3 ^ 2 * 167 * 617)]

theorem pilot_prime_1877023 : Nat.Prime 1877023 := prime_cert%
  [small {2; 3; 7; 19},
   pock (14897, 3, 2 ^ 4 * 7 ^ 2 * 19),
   pock (1877023, 3, 2 * 3 ^ 2 * 7 * 14897)]

theorem pilot_prime_1899343 : Nat.Prime 1899343 := prime_cert%
  [small {2; 3; 17; 2069},
   pock (1899343, 3, 2 * 3 ^ 3 * 17 * 2069)]

theorem pilot_prime_1921327 : Nat.Prime 1921327 := prime_cert%
  [small {2; 3; 11; 43; 677},
   pock (1921327, 5, 2 * 3 * 11 * 43 * 677)]

theorem pilot_prime_1943839 : Nat.Prime 1943839 := prime_cert%
  [small {2; 3; 13; 71},
   pock (1943839, 6, 2 * 3 ^ 4 * 13 ^ 2 * 71)]

theorem pilot_prime_1966399 : Nat.Prime 1966399 := prime_cert%
  [small {2; 3; 7; 17},
   pock (46819, 2, 2 * 3 ^ 4 * 17 ^ 2),
   pock (1966399, 6, 2 * 3 * 7 * 46819)]

theorem pilot_prime_1988671 : Nat.Prime 1988671 := prime_cert%
  [small {2; 3; 5; 151; 439},
   pock (1988671, 3, 2 * 3 * 5 * 151 * 439)]

theorem pilot_prime_2011183 : Nat.Prime 2011183 := prime_cert%
  [small {2; 3; 7; 79; 101},
   pock (4243, 2, 2 * 3 * 7 * 101),
   pock (2011183, 3, 2 * 3 * 79 * 4243)]

theorem pilot_prime_2033743 : Nat.Prime 2033743 := prime_cert%
  [small {2; 3; 5; 37; 229},
   pock (9161, 3, 2 ^ 3 * 5 * 229),
   pock (2033743, 5, 2 * 3 * 37 * 9161)]

theorem pilot_prime_2056207 : Nat.Prime 2056207 := prime_cert%
  [small {2; 3; 97; 883},
   pock (3533, 2, 2 ^ 2 * 883),
   pock (2056207, 3, 2 * 3 * 97 * 3533)]

theorem pilot_prime_2078719 : Nat.Prime 2078719 := prime_cert%
  [small {2; 3; 5; 2887},
   pock (28871, 13, 2 * 5 * 2887),
   pock (346453, 2, 2 ^ 2 * 3 * 28871),
   pock (2078719, 3, 2 * 3 * 346453)]

theorem pilot_prime_2100991 : Nat.Prime 2100991 := prime_cert%
  [small {2; 3; 5; 59; 1187},
   pock (2100991, 14, 2 * 3 * 5 * 59 * 1187)]

theorem pilot_prime_2123263 : Nat.Prime 2123263 := prime_cert%
  [small {2; 3; 37; 797},
   pock (58979, 2, 2 * 37 * 797),
   pock (117959, 7, 2 * 58979),
   pock (2123263, 3, 2 * 3 ^ 2 * 117959)]

theorem pilot_prime_2145823 : Nat.Prime 2145823 := prime_cert%
  [small {2; 3; 7; 19; 2689},
   pock (2145823, 3, 2 * 3 * 7 * 19 * 2689)]

theorem pilot_prime_2168239 : Nat.Prime 2168239 := prime_cert%
  [small {2; 3; 11; 43; 191},
   pock (361373, 2, 2 ^ 2 * 11 * 43 * 191),
   pock (2168239, 3, 2 * 3 * 361373)]

theorem pilot_prime_2190751 : Nat.Prime 2190751 := prime_cert%
  [small {2; 3; 5; 23; 127},
   pock (2190751, 3, 2 * 3 * 5 ^ 3 * 23 * 127)]

theorem pilot_prime_2213311 : Nat.Prime 2213311 := prime_cert%
  [small {2; 3; 5; 11; 19; 353},
   pock (2213311, 3, 2 * 3 * 5 * 11 * 19 * 353)]

theorem pilot_prime_2235631 : Nat.Prime 2235631 := prime_cert%
  [small {2; 3; 5; 23},
   pock (74521, 13, 2 ^ 3 * 3 ^ 4 * 5 * 23),
   pock (2235631, 3, 2 * 3 * 5 * 74521)]

theorem pilot_prime_2257471 : Nat.Prime 2257471 := prime_cert%
  [small {2; 3; 5; 929},
   pock (2257471, 6, 2 * 3 ^ 5 * 5 * 929)]

theorem pilot_prime_2279839 : Nat.Prime 2279839 := prime_cert%
  [small {2; 3; 11; 19; 101},
   pock (34543, 6, 2 * 3 ^ 2 * 19 * 101),
   pock (2279839, 15, 2 * 3 * 11 * 34543)]

theorem pilot_prime_2302303 : Nat.Prime 2302303 := prime_cert%
  [small {2; 3; 263; 1459},
   pock (2302303, 5, 2 * 3 * 263 * 1459)]

theorem pilot_prime_2324191 : Nat.Prime 2324191 := prime_cert%
  [small {2; 3; 5; 7; 11; 503},
   pock (7043, 2, 2 * 7 * 503),
   pock (2324191, 7, 2 * 3 * 5 * 11 * 7043)]

theorem pilot_prime_2346559 : Nat.Prime 2346559 := prime_cert%
  [small {2; 3; 5; 113; 173},
   pock (3461, 2, 2 ^ 2 * 5 * 173),
   pock (2346559, 3, 2 * 3 * 113 * 3461)]

theorem pilot_prime_2369071 : Nat.Prime 2369071 := prime_cert%
  [small {2; 3; 5; 11; 2393},
   pock (2369071, 6, 2 * 3 ^ 2 * 5 * 11 * 2393)]

theorem pilot_prime_2391583 : Nat.Prime 2391583 := prime_cert%
  [small {2; 3; 199; 2003},
   pock (2391583, 3, 2 * 3 * 199 * 2003)]

theorem pilot_prime_2413951 : Nat.Prime 2413951 := prime_cert%
  [small {2; 3; 5; 7; 11; 19},
   pock (2413951, 12, 2 * 3 * 5 ^ 2 * 7 * 11 ^ 2 * 19)]

theorem pilot_prime_2435551 : Nat.Prime 2435551 := prime_cert%
  [small {2; 3; 5; 13; 1249},
   pock (2435551, 3, 2 * 3 * 5 ^ 2 * 13 * 1249)]

theorem pilot_prime_2458063 : Nat.Prime 2458063 := prime_cert%
  [small {2; 3; 7; 23; 53},
   pock (4877, 2, 2 ^ 2 * 23 * 53),
   pock (68279, 7, 2 * 7 * 4877),
   pock (136559, 11, 2 * 68279),
   pock (2458063, 3, 2 * 3 ^ 2 * 136559)]

theorem pilot_prime_2480479 : Nat.Prime 2480479 := prime_cert%
  [small {2; 3; 7; 11; 13; 59},
   pock (2480479, 6, 2 * 3 * 7 ^ 2 * 11 * 13 * 59)]

theorem pilot_prime_2502991 : Nat.Prime 2502991 := prime_cert%
  [small {2; 3; 5; 7; 29; 137},
   pock (2502991, 7, 2 * 3 ^ 2 * 5 * 7 * 29 * 137)]

theorem pilot_prime_2525071 : Nat.Prime 2525071 := prime_cert%
  [small {2; 3; 5; 73; 1153},
   pock (2525071, 12, 2 * 3 * 5 * 73 * 1153)]

theorem pilot_prime_2547631 : Nat.Prime 2547631 := prime_cert%
  [small {2; 3; 5; 29; 61},
   pock (14153, 3, 2 ^ 3 * 29 * 61),
   pock (28307, 2, 2 * 14153),
   pock (2547631, 6, 2 * 3 ^ 2 * 5 * 28307)]

theorem pilot_prime_2570047 : Nat.Prime 2570047 := prime_cert%
  [small {2; 3; 5; 53; 101},
   pock (4241, 3, 2 ^ 4 * 5 * 53),
   pock (2570047, 5, 2 * 3 * 101 * 4241)]

theorem pilot_prime_2591839 : Nat.Prime 2591839 := prime_cert%
  [small {2; 3; 31; 43},
   pock (5333, 2, 2 ^ 2 * 31 * 43),
   pock (2591839, 3, 2 * 3 ^ 5 * 5333)]

theorem pilot_prime_2614351 : Nat.Prime 2614351 := prime_cert%
  [small {2; 3; 5; 29; 601},
   pock (2614351, 3, 2 * 3 * 5 ^ 2 * 29 * 601)]

theorem pilot_prime_2636863 : Nat.Prime 2636863 := prime_cert%
  [small {2; 3; 79; 103},
   pock (5563, 2, 2 * 3 ^ 3 * 103),
   pock (2636863, 3, 2 * 3 * 79 * 5563)]

theorem pilot_prime_2658847 : Nat.Prime 2658847 := prime_cert%
  [small {2; 3; 13; 19; 23},
   pock (19267, 3, 2 * 3 * 13 ^ 2 * 19),
   pock (2658847, 5, 2 * 3 * 23 * 19267)]

theorem pilot_prime_2681167 : Nat.Prime 2681167 := prime_cert%
  [small {2; 3; 19; 29; 811},
   pock (2681167, 3, 2 * 3 * 19 * 29 * 811)]

theorem pilot_prime_2703199 : Nat.Prime 2703199 := prime_cert%
  [small {2; 3; 163; 691},
   pock (450533, 2, 2 ^ 2 * 163 * 691),
   pock (2703199, 3, 2 * 3 * 450533)]

theorem c5_0_0 : Offers 100000 48000 56000 (5:Fin 8) 1620297 1748297 := single 100000 48000 56000 150223 (5:Fin 8) pilot_prime_150223 (by decide) (by decide) (by decide)
theorem c5_1_1 : Offers 100000 48000 56000 (5:Fin 8) 1747593 1875593 := single 100000 48000 56000 172687 (5:Fin 8) pilot_prime_172687 (by decide) (by decide) (by decide)
theorem c5_0_1 : Offers 100000 48000 56000 (5:Fin 8) 1620297 1875593 := join c5_0_0 c5_1_1 (by decide) (by decide) (by decide)
theorem c5_2_2 : Offers 100000 48000 56000 (5:Fin 8) 1874617 2002617 := single 100000 48000 56000 195103 (5:Fin 8) pilot_prime_195103 (by decide) (by decide) (by decide)
theorem c5_3_3 : Offers 100000 48000 56000 (5:Fin 8) 2001641 2129641 := single 100000 48000 56000 217519 (5:Fin 8) pilot_prime_217519 (by decide) (by decide) (by decide)
theorem c5_2_3 : Offers 100000 48000 56000 (5:Fin 8) 1874617 2129641 := join c5_2_2 c5_3_3 (by decide) (by decide) (by decide)
theorem c5_0_3 : Offers 100000 48000 56000 (5:Fin 8) 1620297 2129641 := join c5_0_1 c5_2_3 (by decide) (by decide) (by decide)
theorem c5_4_4 : Offers 100000 48000 56000 (5:Fin 8) 2124857 2252857 := single 100000 48000 56000 239263 (5:Fin 8) pilot_prime_239263 (by decide) (by decide) (by decide)
theorem c5_5_5 : Offers 100000 48000 56000 (5:Fin 8) 2252697 2380697 := single 100000 48000 56000 261823 (5:Fin 8) pilot_prime_261823 (by decide) (by decide) (by decide)
theorem c5_4_5 : Offers 100000 48000 56000 (5:Fin 8) 2124857 2380697 := join c5_4_4 c5_5_5 (by decide) (by decide) (by decide)
theorem c5_6_6 : Offers 100000 48000 56000 (5:Fin 8) 2379449 2507449 := single 100000 48000 56000 284191 (5:Fin 8) pilot_prime_284191 (by decide) (by decide) (by decide)
theorem c5_7_7 : Offers 100000 48000 56000 (5:Fin 8) 2507017 2635017 := single 100000 48000 56000 306703 (5:Fin 8) pilot_prime_306703 (by decide) (by decide) (by decide)
theorem c5_6_7 : Offers 100000 48000 56000 (5:Fin 8) 2379449 2635017 := join c5_6_6 c5_7_7 (by decide) (by decide) (by decide)
theorem c5_4_7 : Offers 100000 48000 56000 (5:Fin 8) 2124857 2635017 := join c5_4_5 c5_6_7 (by decide) (by decide) (by decide)
theorem c5_0_7 : Offers 100000 48000 56000 (5:Fin 8) 1620297 2635017 := join c5_0_3 c5_4_7 (by decide) (by decide) (by decide)
theorem c5_8_8 : Offers 100000 48000 56000 (5:Fin 8) 2634313 2762313 := single 100000 48000 56000 329167 (5:Fin 8) pilot_prime_329167 (by decide) (by decide) (by decide)
theorem c5_9_9 : Offers 100000 48000 56000 (5:Fin 8) 2762153 2890153 := single 100000 48000 56000 351727 (5:Fin 8) pilot_prime_351727 (by decide) (by decide) (by decide)
theorem c5_8_9 : Offers 100000 48000 56000 (5:Fin 8) 2634313 2890153 := join c5_8_8 c5_9_9 (by decide) (by decide) (by decide)
theorem c5_10_10 : Offers 100000 48000 56000 (5:Fin 8) 2889993 3017993 := single 100000 48000 56000 374287 (5:Fin 8) pilot_prime_374287 (by decide) (by decide) (by decide)
theorem c5_11_11 : Offers 100000 48000 56000 (5:Fin 8) 3017017 3145017 := single 100000 48000 56000 396703 (5:Fin 8) pilot_prime_396703 (by decide) (by decide) (by decide)
theorem c5_10_11 : Offers 100000 48000 56000 (5:Fin 8) 2889993 3145017 := join c5_10_10 c5_11_11 (by decide) (by decide) (by decide)
theorem c5_8_11 : Offers 100000 48000 56000 (5:Fin 8) 2634313 3145017 := join c5_8_9 c5_10_11 (by decide) (by decide) (by decide)
theorem c5_12_12 : Offers 100000 48000 56000 (5:Fin 8) 3142953 3270953 := single 100000 48000 56000 418927 (5:Fin 8) pilot_prime_418927 (by decide) (by decide) (by decide)
theorem c5_13_13 : Offers 100000 48000 56000 (5:Fin 8) 3269433 3397433 := single 100000 48000 56000 441247 (5:Fin 8) pilot_prime_441247 (by decide) (by decide) (by decide)
theorem c5_12_13 : Offers 100000 48000 56000 (5:Fin 8) 3142953 3397433 := join c5_12_12 c5_13_13 (by decide) (by decide) (by decide)
theorem c5_14_14 : Offers 100000 48000 56000 (5:Fin 8) 3397273 3525273 := single 100000 48000 56000 463807 (5:Fin 8) pilot_prime_463807 (by decide) (by decide) (by decide)
theorem c5_12_14 : Offers 100000 48000 56000 (5:Fin 8) 3142953 3525273 := join c5_12_13 c5_14_14 (by decide) (by decide) (by decide)
theorem c5_8_14 : Offers 100000 48000 56000 (5:Fin 8) 2634313 3525273 := join c5_8_11 c5_12_14 (by decide) (by decide) (by decide)
theorem c5_0_14 : Offers 100000 48000 56000 (5:Fin 8) 1620297 3525273 := join c5_0_7 c5_8_14 (by decide) (by decide) (by decide)
theorem c5_15_15 : Offers 100000 48000 56000 (5:Fin 8) 3524297 3652297 := single 100000 48000 56000 486223 (5:Fin 8) pilot_prime_486223 (by decide) (by decide) (by decide)
theorem c5_16_16 : Offers 100000 48000 56000 (5:Fin 8) 3648601 3776601 := single 100000 48000 56000 508159 (5:Fin 8) pilot_prime_508159 (by decide) (by decide) (by decide)
theorem c5_15_16 : Offers 100000 48000 56000 (5:Fin 8) 3524297 3776601 := join c5_15_15 c5_16_16 (by decide) (by decide) (by decide)
theorem c5_17_17 : Offers 100000 48000 56000 (5:Fin 8) 3775353 3903353 := single 100000 48000 56000 530527 (5:Fin 8) pilot_prime_530527 (by decide) (by decide) (by decide)
theorem c5_18_18 : Offers 100000 48000 56000 (5:Fin 8) 3902649 4030649 := single 100000 48000 56000 552991 (5:Fin 8) pilot_prime_552991 (by decide) (by decide) (by decide)
theorem c5_17_18 : Offers 100000 48000 56000 (5:Fin 8) 3775353 4030649 := join c5_17_17 c5_18_18 (by decide) (by decide) (by decide)
theorem c5_15_18 : Offers 100000 48000 56000 (5:Fin 8) 3524297 4030649 := join c5_15_16 c5_17_18 (by decide) (by decide) (by decide)
theorem c5_19_19 : Offers 100000 48000 56000 (5:Fin 8) 4030489 4158489 := single 100000 48000 56000 575551 (5:Fin 8) pilot_prime_575551 (by decide) (by decide) (by decide)
theorem c5_20_20 : Offers 100000 48000 56000 (5:Fin 8) 4157513 4285513 := single 100000 48000 56000 597967 (5:Fin 8) pilot_prime_597967 (by decide) (by decide) (by decide)
theorem c5_19_20 : Offers 100000 48000 56000 (5:Fin 8) 4030489 4285513 := join c5_19_19 c5_20_20 (by decide) (by decide) (by decide)
theorem c5_21_21 : Offers 100000 48000 56000 (5:Fin 8) 4284537 4412537 := single 100000 48000 56000 620383 (5:Fin 8) pilot_prime_620383 (by decide) (by decide) (by decide)
theorem c5_19_21 : Offers 100000 48000 56000 (5:Fin 8) 4030489 4412537 := join c5_19_20 c5_21_21 (by decide) (by decide) (by decide)
theorem c5_15_21 : Offers 100000 48000 56000 (5:Fin 8) 3524297 4412537 := join c5_15_18 c5_19_21 (by decide) (by decide) (by decide)
theorem c5_22_22 : Offers 100000 48000 56000 (5:Fin 8) 4411561 4539561 := single 100000 48000 56000 642799 (5:Fin 8) pilot_prime_642799 (by decide) (by decide) (by decide)
theorem c5_23_23 : Offers 100000 48000 56000 (5:Fin 8) 4539401 4667401 := single 100000 48000 56000 665359 (5:Fin 8) pilot_prime_665359 (by decide) (by decide) (by decide)
theorem c5_22_23 : Offers 100000 48000 56000 (5:Fin 8) 4411561 4667401 := join c5_22_22 c5_23_23 (by decide) (by decide) (by decide)
theorem c5_24_24 : Offers 100000 48000 56000 (5:Fin 8) 4666697 4794697 := single 100000 48000 56000 687823 (5:Fin 8) pilot_prime_687823 (by decide) (by decide) (by decide)
theorem c5_25_25 : Offers 100000 48000 56000 (5:Fin 8) 4794537 4922537 := single 100000 48000 56000 710383 (5:Fin 8) pilot_prime_710383 (by decide) (by decide) (by decide)
theorem c5_24_25 : Offers 100000 48000 56000 (5:Fin 8) 4666697 4922537 := join c5_24_24 c5_25_25 (by decide) (by decide) (by decide)
theorem c5_22_25 : Offers 100000 48000 56000 (5:Fin 8) 4411561 4922537 := join c5_22_23 c5_24_25 (by decide) (by decide) (by decide)
theorem c5_26_26 : Offers 100000 48000 56000 (5:Fin 8) 4922377 5050377 := single 100000 48000 56000 732943 (5:Fin 8) pilot_prime_732943 (by decide) (by decide) (by decide)
theorem c5_27_27 : Offers 100000 48000 56000 (5:Fin 8) 5049129 5177129 := single 100000 48000 56000 755311 (5:Fin 8) pilot_prime_755311 (by decide) (by decide) (by decide)
theorem c5_26_27 : Offers 100000 48000 56000 (5:Fin 8) 4922377 5177129 := join c5_26_26 c5_27_27 (by decide) (by decide) (by decide)
theorem c5_28_28 : Offers 100000 48000 56000 (5:Fin 8) 5176969 5304969 := single 100000 48000 56000 777871 (5:Fin 8) pilot_prime_777871 (by decide) (by decide) (by decide)
theorem c5_26_28 : Offers 100000 48000 56000 (5:Fin 8) 4922377 5304969 := join c5_26_27 c5_28_28 (by decide) (by decide) (by decide)
theorem c5_22_28 : Offers 100000 48000 56000 (5:Fin 8) 4411561 5304969 := join c5_22_25 c5_26_28 (by decide) (by decide) (by decide)
theorem c5_15_28 : Offers 100000 48000 56000 (5:Fin 8) 3524297 5304969 := join c5_15_21 c5_22_28 (by decide) (by decide) (by decide)
theorem c5_0_28 : Offers 100000 48000 56000 (5:Fin 8) 1620297 5304969 := join c5_0_14 c5_15_28 (by decide) (by decide) (by decide)
theorem c5_29_29 : Offers 100000 48000 56000 (5:Fin 8) 5303993 5431993 := single 100000 48000 56000 800287 (5:Fin 8) pilot_prime_800287 (by decide) (by decide) (by decide)
theorem c5_30_30 : Offers 100000 48000 56000 (5:Fin 8) 5430473 5558473 := single 100000 48000 56000 822607 (5:Fin 8) pilot_prime_822607 (by decide) (by decide) (by decide)
theorem c5_29_30 : Offers 100000 48000 56000 (5:Fin 8) 5303993 5558473 := join c5_29_29 c5_30_30 (by decide) (by decide) (by decide)
theorem c5_31_31 : Offers 100000 48000 56000 (5:Fin 8) 5558313 5686313 := single 100000 48000 56000 845167 (5:Fin 8) pilot_prime_845167 (by decide) (by decide) (by decide)
theorem c5_32_32 : Offers 100000 48000 56000 (5:Fin 8) 5685881 5813881 := single 100000 48000 56000 867679 (5:Fin 8) pilot_prime_867679 (by decide) (by decide) (by decide)
theorem c5_31_32 : Offers 100000 48000 56000 (5:Fin 8) 5558313 5813881 := join c5_31_31 c5_32_32 (by decide) (by decide) (by decide)
theorem c5_29_32 : Offers 100000 48000 56000 (5:Fin 8) 5303993 5813881 := join c5_29_30 c5_31_32 (by decide) (by decide) (by decide)
theorem c5_33_33 : Offers 100000 48000 56000 (5:Fin 8) 5812089 5940089 := single 100000 48000 56000 889951 (5:Fin 8) pilot_prime_889951 (by decide) (by decide) (by decide)
theorem c5_34_34 : Offers 100000 48000 56000 (5:Fin 8) 5939929 6067929 := single 100000 48000 56000 912511 (5:Fin 8) pilot_prime_912511 (by decide) (by decide) (by decide)
theorem c5_33_34 : Offers 100000 48000 56000 (5:Fin 8) 5812089 6067929 := join c5_33_33 c5_34_34 (by decide) (by decide) (by decide)
theorem c5_35_35 : Offers 100000 48000 56000 (5:Fin 8) 6067769 6195769 := single 100000 48000 56000 935071 (5:Fin 8) pilot_prime_935071 (by decide) (by decide) (by decide)
theorem c5_36_36 : Offers 100000 48000 56000 (5:Fin 8) 6193433 6321433 := single 100000 48000 56000 957247 (5:Fin 8) pilot_prime_957247 (by decide) (by decide) (by decide)
theorem c5_35_36 : Offers 100000 48000 56000 (5:Fin 8) 6067769 6321433 := join c5_35_35 c5_36_36 (by decide) (by decide) (by decide)
theorem c5_33_36 : Offers 100000 48000 56000 (5:Fin 8) 5812089 6321433 := join c5_33_34 c5_35_36 (by decide) (by decide) (by decide)
theorem c5_29_36 : Offers 100000 48000 56000 (5:Fin 8) 5303993 6321433 := join c5_29_32 c5_33_36 (by decide) (by decide) (by decide)
theorem c5_37_37 : Offers 100000 48000 56000 (5:Fin 8) 6321273 6449273 := single 100000 48000 56000 979807 (5:Fin 8) pilot_prime_979807 (by decide) (by decide) (by decide)
theorem c5_38_38 : Offers 100000 48000 56000 (5:Fin 8) 6446937 6574937 := single 100000 48000 56000 1001983 (5:Fin 8) pilot_prime_1001983 (by decide) (by decide) (by decide)
theorem c5_37_38 : Offers 100000 48000 56000 (5:Fin 8) 6321273 6574937 := join c5_37_37 c5_38_38 (by decide) (by decide) (by decide)
theorem c5_39_39 : Offers 100000 48000 56000 (5:Fin 8) 6573961 6701961 := single 100000 48000 56000 1024399 (5:Fin 8) pilot_prime_1024399 (by decide) (by decide) (by decide)
theorem c5_40_40 : Offers 100000 48000 56000 (5:Fin 8) 6701801 6829801 := single 100000 48000 56000 1046959 (5:Fin 8) pilot_prime_1046959 (by decide) (by decide) (by decide)
theorem c5_39_40 : Offers 100000 48000 56000 (5:Fin 8) 6573961 6829801 := join c5_39_39 c5_40_40 (by decide) (by decide) (by decide)
theorem c5_37_40 : Offers 100000 48000 56000 (5:Fin 8) 6321273 6829801 := join c5_37_38 c5_39_40 (by decide) (by decide) (by decide)
theorem c5_41_41 : Offers 100000 48000 56000 (5:Fin 8) 6827737 6955737 := single 100000 48000 56000 1069183 (5:Fin 8) pilot_prime_1069183 (by decide) (by decide) (by decide)
theorem c5_42_42 : Offers 100000 48000 56000 (5:Fin 8) 6954489 7082489 := single 100000 48000 56000 1091551 (5:Fin 8) pilot_prime_1091551 (by decide) (by decide) (by decide)
theorem c5_41_42 : Offers 100000 48000 56000 (5:Fin 8) 6827737 7082489 := join c5_41_41 c5_42_42 (by decide) (by decide) (by decide)
theorem c5_43_43 : Offers 100000 48000 56000 (5:Fin 8) 7082329 7210329 := single 100000 48000 56000 1114111 (5:Fin 8) pilot_prime_1114111 (by decide) (by decide) (by decide)
theorem c5_41_43 : Offers 100000 48000 56000 (5:Fin 8) 6827737 7210329 := join c5_41_42 c5_43_43 (by decide) (by decide) (by decide)
theorem c5_37_43 : Offers 100000 48000 56000 (5:Fin 8) 6321273 7210329 := join c5_37_40 c5_41_43 (by decide) (by decide) (by decide)
theorem c5_29_43 : Offers 100000 48000 56000 (5:Fin 8) 5303993 7210329 := join c5_29_36 c5_37_43 (by decide) (by decide) (by decide)
theorem c5_44_44 : Offers 100000 48000 56000 (5:Fin 8) 7209897 7337897 := single 100000 48000 56000 1136623 (5:Fin 8) pilot_prime_1136623 (by decide) (by decide) (by decide)
theorem c5_45_45 : Offers 100000 48000 56000 (5:Fin 8) 7337193 7465193 := single 100000 48000 56000 1159087 (5:Fin 8) pilot_prime_1159087 (by decide) (by decide) (by decide)
theorem c5_44_45 : Offers 100000 48000 56000 (5:Fin 8) 7209897 7465193 := join c5_44_44 c5_45_45 (by decide) (by decide) (by decide)
theorem c5_46_46 : Offers 100000 48000 56000 (5:Fin 8) 7465033 7593033 := single 100000 48000 56000 1181647 (5:Fin 8) pilot_prime_1181647 (by decide) (by decide) (by decide)
theorem c5_47_47 : Offers 100000 48000 56000 (5:Fin 8) 7592873 7720873 := single 100000 48000 56000 1204207 (5:Fin 8) pilot_prime_1204207 (by decide) (by decide) (by decide)
theorem c5_46_47 : Offers 100000 48000 56000 (5:Fin 8) 7465033 7720873 := join c5_46_46 c5_47_47 (by decide) (by decide) (by decide)
theorem c5_44_47 : Offers 100000 48000 56000 (5:Fin 8) 7209897 7720873 := join c5_44_45 c5_46_47 (by decide) (by decide) (by decide)
theorem c5_48_48 : Offers 100000 48000 56000 (5:Fin 8) 7720713 7848713 := single 100000 48000 56000 1226767 (5:Fin 8) pilot_prime_1226767 (by decide) (by decide) (by decide)
theorem c5_49_49 : Offers 100000 48000 56000 (5:Fin 8) 7846649 7974649 := single 100000 48000 56000 1248991 (5:Fin 8) pilot_prime_1248991 (by decide) (by decide) (by decide)
theorem c5_48_49 : Offers 100000 48000 56000 (5:Fin 8) 7720713 7974649 := join c5_48_48 c5_49_49 (by decide) (by decide) (by decide)
theorem c5_50_50 : Offers 100000 48000 56000 (5:Fin 8) 7974489 8102489 := single 100000 48000 56000 1271551 (5:Fin 8) pilot_prime_1271551 (by decide) (by decide) (by decide)
theorem c5_48_50 : Offers 100000 48000 56000 (5:Fin 8) 7720713 8102489 := join c5_48_49 c5_50_50 (by decide) (by decide) (by decide)
theorem c5_44_50 : Offers 100000 48000 56000 (5:Fin 8) 7209897 8102489 := join c5_44_47 c5_48_50 (by decide) (by decide) (by decide)
theorem c5_51_51 : Offers 100000 48000 56000 (5:Fin 8) 8101513 8229513 := single 100000 48000 56000 1293967 (5:Fin 8) pilot_prime_1293967 (by decide) (by decide) (by decide)
theorem c5_52_52 : Offers 100000 48000 56000 (5:Fin 8) 8229353 8357353 := single 100000 48000 56000 1316527 (5:Fin 8) pilot_prime_1316527 (by decide) (by decide) (by decide)
theorem c5_51_52 : Offers 100000 48000 56000 (5:Fin 8) 8101513 8357353 := join c5_51_51 c5_52_52 (by decide) (by decide) (by decide)
theorem c5_53_53 : Offers 100000 48000 56000 (5:Fin 8) 8357193 8485193 := single 100000 48000 56000 1339087 (5:Fin 8) pilot_prime_1339087 (by decide) (by decide) (by decide)
theorem c5_54_54 : Offers 100000 48000 56000 (5:Fin 8) 8484761 8612761 := single 100000 48000 56000 1361599 (5:Fin 8) pilot_prime_1361599 (by decide) (by decide) (by decide)
theorem c5_53_54 : Offers 100000 48000 56000 (5:Fin 8) 8357193 8612761 := join c5_53_53 c5_54_54 (by decide) (by decide) (by decide)
theorem c5_51_54 : Offers 100000 48000 56000 (5:Fin 8) 8101513 8612761 := join c5_51_52 c5_53_54 (by decide) (by decide) (by decide)
theorem c5_55_55 : Offers 100000 48000 56000 (5:Fin 8) 8609337 8737337 := single 100000 48000 56000 1383583 (5:Fin 8) pilot_prime_1383583 (by decide) (by decide) (by decide)
theorem c5_56_56 : Offers 100000 48000 56000 (5:Fin 8) 8735001 8863001 := single 100000 48000 56000 1405759 (5:Fin 8) pilot_prime_1405759 (by decide) (by decide) (by decide)
theorem c5_55_56 : Offers 100000 48000 56000 (5:Fin 8) 8609337 8863001 := join c5_55_55 c5_56_56 (by decide) (by decide) (by decide)
theorem c5_57_57 : Offers 100000 48000 56000 (5:Fin 8) 8861753 8989753 := single 100000 48000 56000 1428127 (5:Fin 8) pilot_prime_1428127 (by decide) (by decide) (by decide)
theorem c5_55_57 : Offers 100000 48000 56000 (5:Fin 8) 8609337 8989753 := join c5_55_56 c5_57_57 (by decide) (by decide) (by decide)
theorem c5_51_57 : Offers 100000 48000 56000 (5:Fin 8) 8101513 8989753 := join c5_51_54 c5_55_57 (by decide) (by decide) (by decide)
theorem c5_44_57 : Offers 100000 48000 56000 (5:Fin 8) 7209897 8989753 := join c5_44_50 c5_51_57 (by decide) (by decide) (by decide)
theorem c5_29_57 : Offers 100000 48000 56000 (5:Fin 8) 5303993 8989753 := join c5_29_43 c5_44_57 (by decide) (by decide) (by decide)
theorem c5_0_57 : Offers 100000 48000 56000 (5:Fin 8) 1620297 8989753 := join c5_0_28 c5_29_57 (by decide) (by decide) (by decide)
theorem c5_58_58 : Offers 100000 48000 56000 (5:Fin 8) 8989321 9117321 := single 100000 48000 56000 1450639 (5:Fin 8) pilot_prime_1450639 (by decide) (by decide) (by decide)
theorem c5_59_59 : Offers 100000 48000 56000 (5:Fin 8) 9116617 9244617 := single 100000 48000 56000 1473103 (5:Fin 8) pilot_prime_1473103 (by decide) (by decide) (by decide)
theorem c5_58_59 : Offers 100000 48000 56000 (5:Fin 8) 8989321 9244617 := join c5_58_58 c5_59_59 (by decide) (by decide) (by decide)
theorem c5_60_60 : Offers 100000 48000 56000 (5:Fin 8) 9243913 9371913 := single 100000 48000 56000 1495567 (5:Fin 8) pilot_prime_1495567 (by decide) (by decide) (by decide)
theorem c5_61_61 : Offers 100000 48000 56000 (5:Fin 8) 9370937 9498937 := single 100000 48000 56000 1517983 (5:Fin 8) pilot_prime_1517983 (by decide) (by decide) (by decide)
theorem c5_60_61 : Offers 100000 48000 56000 (5:Fin 8) 9243913 9498937 := join c5_60_60 c5_61_61 (by decide) (by decide) (by decide)
theorem c5_58_61 : Offers 100000 48000 56000 (5:Fin 8) 8989321 9498937 := join c5_58_59 c5_60_61 (by decide) (by decide) (by decide)
theorem c5_62_62 : Offers 100000 48000 56000 (5:Fin 8) 9498777 9626777 := single 100000 48000 56000 1540543 (5:Fin 8) pilot_prime_1540543 (by decide) (by decide) (by decide)
theorem c5_63_63 : Offers 100000 48000 56000 (5:Fin 8) 9625257 9753257 := single 100000 48000 56000 1562863 (5:Fin 8) pilot_prime_1562863 (by decide) (by decide) (by decide)
theorem c5_62_63 : Offers 100000 48000 56000 (5:Fin 8) 9498777 9753257 := join c5_62_62 c5_63_63 (by decide) (by decide) (by decide)
theorem c5_64_64 : Offers 100000 48000 56000 (5:Fin 8) 9752281 9880281 := single 100000 48000 56000 1585279 (5:Fin 8) pilot_prime_1585279 (by decide) (by decide) (by decide)
theorem c5_65_65 : Offers 100000 48000 56000 (5:Fin 8) 9880121 10008121 := single 100000 48000 56000 1607839 (5:Fin 8) pilot_prime_1607839 (by decide) (by decide) (by decide)
theorem c5_64_65 : Offers 100000 48000 56000 (5:Fin 8) 9752281 10008121 := join c5_64_64 c5_65_65 (by decide) (by decide) (by decide)
theorem c5_62_65 : Offers 100000 48000 56000 (5:Fin 8) 9498777 10008121 := join c5_62_63 c5_64_65 (by decide) (by decide) (by decide)
theorem c5_58_65 : Offers 100000 48000 56000 (5:Fin 8) 8989321 10008121 := join c5_58_61 c5_62_65 (by decide) (by decide) (by decide)
theorem c5_66_66 : Offers 100000 48000 56000 (5:Fin 8) 10007961 10135961 := single 100000 48000 56000 1630399 (5:Fin 8) pilot_prime_1630399 (by decide) (by decide) (by decide)
theorem c5_67_67 : Offers 100000 48000 56000 (5:Fin 8) 10135257 10263257 := single 100000 48000 56000 1652863 (5:Fin 8) pilot_prime_1652863 (by decide) (by decide) (by decide)
theorem c5_66_67 : Offers 100000 48000 56000 (5:Fin 8) 10007961 10263257 := join c5_66_66 c5_67_67 (by decide) (by decide) (by decide)
theorem c5_68_68 : Offers 100000 48000 56000 (5:Fin 8) 10262553 10390553 := single 100000 48000 56000 1675327 (5:Fin 8) pilot_prime_1675327 (by decide) (by decide) (by decide)
theorem c5_69_69 : Offers 100000 48000 56000 (5:Fin 8) 10390393 10518393 := single 100000 48000 56000 1697887 (5:Fin 8) pilot_prime_1697887 (by decide) (by decide) (by decide)
theorem c5_68_69 : Offers 100000 48000 56000 (5:Fin 8) 10262553 10518393 := join c5_68_68 c5_69_69 (by decide) (by decide) (by decide)
theorem c5_66_69 : Offers 100000 48000 56000 (5:Fin 8) 10007961 10518393 := join c5_66_67 c5_68_69 (by decide) (by decide) (by decide)
theorem c5_70_70 : Offers 100000 48000 56000 (5:Fin 8) 10517961 10645961 := single 100000 48000 56000 1720399 (5:Fin 8) pilot_prime_1720399 (by decide) (by decide) (by decide)
theorem c5_71_71 : Offers 100000 48000 56000 (5:Fin 8) 10643353 10771353 := single 100000 48000 56000 1742527 (5:Fin 8) pilot_prime_1742527 (by decide) (by decide) (by decide)
theorem c5_70_71 : Offers 100000 48000 56000 (5:Fin 8) 10517961 10771353 := join c5_70_70 c5_71_71 (by decide) (by decide) (by decide)
theorem c5_72_72 : Offers 100000 48000 56000 (5:Fin 8) 10771193 10899193 := single 100000 48000 56000 1765087 (5:Fin 8) pilot_prime_1765087 (by decide) (by decide) (by decide)
theorem c5_70_72 : Offers 100000 48000 56000 (5:Fin 8) 10517961 10899193 := join c5_70_71 c5_72_72 (by decide) (by decide) (by decide)
theorem c5_66_72 : Offers 100000 48000 56000 (5:Fin 8) 10007961 10899193 := join c5_66_69 c5_70_72 (by decide) (by decide) (by decide)
theorem c5_58_72 : Offers 100000 48000 56000 (5:Fin 8) 8989321 10899193 := join c5_58_65 c5_66_72 (by decide) (by decide) (by decide)
theorem c5_73_73 : Offers 100000 48000 56000 (5:Fin 8) 10897673 11025673 := single 100000 48000 56000 1787407 (5:Fin 8) pilot_prime_1787407 (by decide) (by decide) (by decide)
theorem c5_74_74 : Offers 100000 48000 56000 (5:Fin 8) 11025513 11153513 := single 100000 48000 56000 1809967 (5:Fin 8) pilot_prime_1809967 (by decide) (by decide) (by decide)
theorem c5_73_74 : Offers 100000 48000 56000 (5:Fin 8) 10897673 11153513 := join c5_73_73 c5_74_74 (by decide) (by decide) (by decide)
theorem c5_75_75 : Offers 100000 48000 56000 (5:Fin 8) 11151721 11279721 := single 100000 48000 56000 1832239 (5:Fin 8) pilot_prime_1832239 (by decide) (by decide) (by decide)
theorem c5_76_76 : Offers 100000 48000 56000 (5:Fin 8) 11279017 11407017 := single 100000 48000 56000 1854703 (5:Fin 8) pilot_prime_1854703 (by decide) (by decide) (by decide)
theorem c5_75_76 : Offers 100000 48000 56000 (5:Fin 8) 11151721 11407017 := join c5_75_75 c5_76_76 (by decide) (by decide) (by decide)
theorem c5_73_76 : Offers 100000 48000 56000 (5:Fin 8) 10897673 11407017 := join c5_73_74 c5_75_76 (by decide) (by decide) (by decide)
theorem c5_77_77 : Offers 100000 48000 56000 (5:Fin 8) 11405497 11533497 := single 100000 48000 56000 1877023 (5:Fin 8) pilot_prime_1877023 (by decide) (by decide) (by decide)
theorem c5_78_78 : Offers 100000 48000 56000 (5:Fin 8) 11531977 11659977 := single 100000 48000 56000 1899343 (5:Fin 8) pilot_prime_1899343 (by decide) (by decide) (by decide)
theorem c5_77_78 : Offers 100000 48000 56000 (5:Fin 8) 11405497 11659977 := join c5_77_77 c5_78_78 (by decide) (by decide) (by decide)
theorem c5_79_79 : Offers 100000 48000 56000 (5:Fin 8) 11656553 11784553 := single 100000 48000 56000 1921327 (5:Fin 8) pilot_prime_1921327 (by decide) (by decide) (by decide)
theorem c5_77_79 : Offers 100000 48000 56000 (5:Fin 8) 11405497 11784553 := join c5_77_78 c5_79_79 (by decide) (by decide) (by decide)
theorem c5_73_79 : Offers 100000 48000 56000 (5:Fin 8) 10897673 11784553 := join c5_73_76 c5_77_79 (by decide) (by decide) (by decide)
theorem c5_80_80 : Offers 100000 48000 56000 (5:Fin 8) 11784121 11912121 := single 100000 48000 56000 1943839 (5:Fin 8) pilot_prime_1943839 (by decide) (by decide) (by decide)
theorem c5_81_81 : Offers 100000 48000 56000 (5:Fin 8) 11911961 12039961 := single 100000 48000 56000 1966399 (5:Fin 8) pilot_prime_1966399 (by decide) (by decide) (by decide)
theorem c5_80_81 : Offers 100000 48000 56000 (5:Fin 8) 11784121 12039961 := join c5_80_80 c5_81_81 (by decide) (by decide) (by decide)
theorem c5_82_82 : Offers 100000 48000 56000 (5:Fin 8) 12038169 12166169 := single 100000 48000 56000 1988671 (5:Fin 8) pilot_prime_1988671 (by decide) (by decide) (by decide)
theorem c5_83_83 : Offers 100000 48000 56000 (5:Fin 8) 12165737 12293737 := single 100000 48000 56000 2011183 (5:Fin 8) pilot_prime_2011183 (by decide) (by decide) (by decide)
theorem c5_82_83 : Offers 100000 48000 56000 (5:Fin 8) 12038169 12293737 := join c5_82_82 c5_83_83 (by decide) (by decide) (by decide)
theorem c5_80_83 : Offers 100000 48000 56000 (5:Fin 8) 11784121 12293737 := join c5_80_81 c5_82_83 (by decide) (by decide) (by decide)
theorem c5_84_84 : Offers 100000 48000 56000 (5:Fin 8) 12293577 12421577 := single 100000 48000 56000 2033743 (5:Fin 8) pilot_prime_2033743 (by decide) (by decide) (by decide)
theorem c5_85_85 : Offers 100000 48000 56000 (5:Fin 8) 12420873 12548873 := single 100000 48000 56000 2056207 (5:Fin 8) pilot_prime_2056207 (by decide) (by decide) (by decide)
theorem c5_84_85 : Offers 100000 48000 56000 (5:Fin 8) 12293577 12548873 := join c5_84_84 c5_85_85 (by decide) (by decide) (by decide)
theorem c5_86_86 : Offers 100000 48000 56000 (5:Fin 8) 12548441 12676441 := single 100000 48000 56000 2078719 (5:Fin 8) pilot_prime_2078719 (by decide) (by decide) (by decide)
theorem c5_84_86 : Offers 100000 48000 56000 (5:Fin 8) 12293577 12676441 := join c5_84_85 c5_86_86 (by decide) (by decide) (by decide)
theorem c5_80_86 : Offers 100000 48000 56000 (5:Fin 8) 11784121 12676441 := join c5_80_83 c5_84_86 (by decide) (by decide) (by decide)
theorem c5_73_86 : Offers 100000 48000 56000 (5:Fin 8) 10897673 12676441 := join c5_73_79 c5_80_86 (by decide) (by decide) (by decide)
theorem c5_58_86 : Offers 100000 48000 56000 (5:Fin 8) 8989321 12676441 := join c5_58_72 c5_73_86 (by decide) (by decide) (by decide)
theorem c5_87_87 : Offers 100000 48000 56000 (5:Fin 8) 12674649 12802649 := single 100000 48000 56000 2100991 (5:Fin 8) pilot_prime_2100991 (by decide) (by decide) (by decide)
theorem c5_88_88 : Offers 100000 48000 56000 (5:Fin 8) 12800857 12928857 := single 100000 48000 56000 2123263 (5:Fin 8) pilot_prime_2123263 (by decide) (by decide) (by decide)
theorem c5_87_88 : Offers 100000 48000 56000 (5:Fin 8) 12674649 12928857 := join c5_87_87 c5_88_88 (by decide) (by decide) (by decide)
theorem c5_89_89 : Offers 100000 48000 56000 (5:Fin 8) 12928697 13056697 := single 100000 48000 56000 2145823 (5:Fin 8) pilot_prime_2145823 (by decide) (by decide) (by decide)
theorem c5_90_90 : Offers 100000 48000 56000 (5:Fin 8) 13055721 13183721 := single 100000 48000 56000 2168239 (5:Fin 8) pilot_prime_2168239 (by decide) (by decide) (by decide)
theorem c5_89_90 : Offers 100000 48000 56000 (5:Fin 8) 12928697 13183721 := join c5_89_89 c5_90_90 (by decide) (by decide) (by decide)
theorem c5_87_90 : Offers 100000 48000 56000 (5:Fin 8) 12674649 13183721 := join c5_87_88 c5_89_90 (by decide) (by decide) (by decide)
theorem c5_91_91 : Offers 100000 48000 56000 (5:Fin 8) 13183289 13311289 := single 100000 48000 56000 2190751 (5:Fin 8) pilot_prime_2190751 (by decide) (by decide) (by decide)
theorem c5_92_92 : Offers 100000 48000 56000 (5:Fin 8) 13311129 13439129 := single 100000 48000 56000 2213311 (5:Fin 8) pilot_prime_2213311 (by decide) (by decide) (by decide)
theorem c5_91_92 : Offers 100000 48000 56000 (5:Fin 8) 13183289 13439129 := join c5_91_91 c5_92_92 (by decide) (by decide) (by decide)
theorem c5_93_93 : Offers 100000 48000 56000 (5:Fin 8) 13437609 13565609 := single 100000 48000 56000 2235631 (5:Fin 8) pilot_prime_2235631 (by decide) (by decide) (by decide)
theorem c5_91_93 : Offers 100000 48000 56000 (5:Fin 8) 13183289 13565609 := join c5_91_92 c5_93_93 (by decide) (by decide) (by decide)
theorem c5_87_93 : Offers 100000 48000 56000 (5:Fin 8) 12674649 13565609 := join c5_87_90 c5_91_93 (by decide) (by decide) (by decide)
theorem c5_94_94 : Offers 100000 48000 56000 (5:Fin 8) 13561369 13689369 := single 100000 48000 56000 2257471 (5:Fin 8) pilot_prime_2257471 (by decide) (by decide) (by decide)
theorem c5_95_95 : Offers 100000 48000 56000 (5:Fin 8) 13688121 13816121 := single 100000 48000 56000 2279839 (5:Fin 8) pilot_prime_2279839 (by decide) (by decide) (by decide)
theorem c5_94_95 : Offers 100000 48000 56000 (5:Fin 8) 13561369 13816121 := join c5_94_94 c5_95_95 (by decide) (by decide) (by decide)
theorem c5_96_96 : Offers 100000 48000 56000 (5:Fin 8) 13815417 13943417 := single 100000 48000 56000 2302303 (5:Fin 8) pilot_prime_2302303 (by decide) (by decide) (by decide)
theorem c5_97_97 : Offers 100000 48000 56000 (5:Fin 8) 13939449 14067449 := single 100000 48000 56000 2324191 (5:Fin 8) pilot_prime_2324191 (by decide) (by decide) (by decide)
theorem c5_96_97 : Offers 100000 48000 56000 (5:Fin 8) 13815417 14067449 := join c5_96_96 c5_97_97 (by decide) (by decide) (by decide)
theorem c5_94_97 : Offers 100000 48000 56000 (5:Fin 8) 13561369 14067449 := join c5_94_95 c5_96_97 (by decide) (by decide) (by decide)
theorem c5_98_98 : Offers 100000 48000 56000 (5:Fin 8) 14066201 14194201 := single 100000 48000 56000 2346559 (5:Fin 8) pilot_prime_2346559 (by decide) (by decide) (by decide)
theorem c5_99_99 : Offers 100000 48000 56000 (5:Fin 8) 14193769 14321769 := single 100000 48000 56000 2369071 (5:Fin 8) pilot_prime_2369071 (by decide) (by decide) (by decide)
theorem c5_98_99 : Offers 100000 48000 56000 (5:Fin 8) 14066201 14321769 := join c5_98_98 c5_99_99 (by decide) (by decide) (by decide)
theorem c5_100_100 : Offers 100000 48000 56000 (5:Fin 8) 14321337 14449337 := single 100000 48000 56000 2391583 (5:Fin 8) pilot_prime_2391583 (by decide) (by decide) (by decide)
theorem c5_98_100 : Offers 100000 48000 56000 (5:Fin 8) 14066201 14449337 := join c5_98_99 c5_100_100 (by decide) (by decide) (by decide)
theorem c5_94_100 : Offers 100000 48000 56000 (5:Fin 8) 13561369 14449337 := join c5_94_97 c5_98_100 (by decide) (by decide) (by decide)
theorem c5_87_100 : Offers 100000 48000 56000 (5:Fin 8) 12674649 14449337 := join c5_87_93 c5_94_100 (by decide) (by decide) (by decide)
theorem c5_101_101 : Offers 100000 48000 56000 (5:Fin 8) 14448089 14576089 := single 100000 48000 56000 2413951 (5:Fin 8) pilot_prime_2413951 (by decide) (by decide) (by decide)
theorem c5_102_102 : Offers 100000 48000 56000 (5:Fin 8) 14570489 14698489 := single 100000 48000 56000 2435551 (5:Fin 8) pilot_prime_2435551 (by decide) (by decide) (by decide)
theorem c5_101_102 : Offers 100000 48000 56000 (5:Fin 8) 14448089 14698489 := join c5_101_101 c5_102_102 (by decide) (by decide) (by decide)
theorem c5_103_103 : Offers 100000 48000 56000 (5:Fin 8) 14698057 14826057 := single 100000 48000 56000 2458063 (5:Fin 8) pilot_prime_2458063 (by decide) (by decide) (by decide)
theorem c5_104_104 : Offers 100000 48000 56000 (5:Fin 8) 14825081 14953081 := single 100000 48000 56000 2480479 (5:Fin 8) pilot_prime_2480479 (by decide) (by decide) (by decide)
theorem c5_103_104 : Offers 100000 48000 56000 (5:Fin 8) 14698057 14953081 := join c5_103_103 c5_104_104 (by decide) (by decide) (by decide)
theorem c5_101_104 : Offers 100000 48000 56000 (5:Fin 8) 14448089 14953081 := join c5_101_102 c5_103_104 (by decide) (by decide) (by decide)
theorem c5_105_105 : Offers 100000 48000 56000 (5:Fin 8) 14952649 15080649 := single 100000 48000 56000 2502991 (5:Fin 8) pilot_prime_2502991 (by decide) (by decide) (by decide)
theorem c5_106_106 : Offers 100000 48000 56000 (5:Fin 8) 15077769 15205769 := single 100000 48000 56000 2525071 (5:Fin 8) pilot_prime_2525071 (by decide) (by decide) (by decide)
theorem c5_105_106 : Offers 100000 48000 56000 (5:Fin 8) 14952649 15205769 := join c5_105_105 c5_106_106 (by decide) (by decide) (by decide)
theorem c5_107_107 : Offers 100000 48000 56000 (5:Fin 8) 15205609 15333609 := single 100000 48000 56000 2547631 (5:Fin 8) pilot_prime_2547631 (by decide) (by decide) (by decide)
theorem c5_105_107 : Offers 100000 48000 56000 (5:Fin 8) 14952649 15333609 := join c5_105_106 c5_107_107 (by decide) (by decide) (by decide)
theorem c5_101_107 : Offers 100000 48000 56000 (5:Fin 8) 14448089 15333609 := join c5_101_104 c5_105_107 (by decide) (by decide) (by decide)
theorem c5_108_108 : Offers 100000 48000 56000 (5:Fin 8) 15332633 15460633 := single 100000 48000 56000 2570047 (5:Fin 8) pilot_prime_2570047 (by decide) (by decide) (by decide)
theorem c5_109_109 : Offers 100000 48000 56000 (5:Fin 8) 15456121 15584121 := single 100000 48000 56000 2591839 (5:Fin 8) pilot_prime_2591839 (by decide) (by decide) (by decide)
theorem c5_108_109 : Offers 100000 48000 56000 (5:Fin 8) 15332633 15584121 := join c5_108_108 c5_109_109 (by decide) (by decide) (by decide)
theorem c5_110_110 : Offers 100000 48000 56000 (5:Fin 8) 15583689 15711689 := single 100000 48000 56000 2614351 (5:Fin 8) pilot_prime_2614351 (by decide) (by decide) (by decide)
theorem c5_111_111 : Offers 100000 48000 56000 (5:Fin 8) 15711257 15839257 := single 100000 48000 56000 2636863 (5:Fin 8) pilot_prime_2636863 (by decide) (by decide) (by decide)
theorem c5_110_111 : Offers 100000 48000 56000 (5:Fin 8) 15583689 15839257 := join c5_110_110 c5_111_111 (by decide) (by decide) (by decide)
theorem c5_108_111 : Offers 100000 48000 56000 (5:Fin 8) 15332633 15839257 := join c5_108_109 c5_110_111 (by decide) (by decide) (by decide)
theorem c5_112_112 : Offers 100000 48000 56000 (5:Fin 8) 15835833 15963833 := single 100000 48000 56000 2658847 (5:Fin 8) pilot_prime_2658847 (by decide) (by decide) (by decide)
theorem c5_113_113 : Offers 100000 48000 56000 (5:Fin 8) 15962313 16090313 := single 100000 48000 56000 2681167 (5:Fin 8) pilot_prime_2681167 (by decide) (by decide) (by decide)
theorem c5_112_113 : Offers 100000 48000 56000 (5:Fin 8) 15835833 16090313 := join c5_112_112 c5_113_113 (by decide) (by decide) (by decide)
theorem c5_114_114 : Offers 100000 48000 56000 (5:Fin 8) 16087161 16215161 := single 100000 48000 56000 2703199 (5:Fin 8) pilot_prime_2703199 (by decide) (by decide) (by decide)
theorem c5_112_114 : Offers 100000 48000 56000 (5:Fin 8) 15835833 16215161 := join c5_112_113 c5_114_114 (by decide) (by decide) (by decide)
theorem c5_108_114 : Offers 100000 48000 56000 (5:Fin 8) 15332633 16215161 := join c5_108_111 c5_112_114 (by decide) (by decide) (by decide)
theorem c5_101_114 : Offers 100000 48000 56000 (5:Fin 8) 14448089 16215161 := join c5_101_107 c5_108_114 (by decide) (by decide) (by decide)
theorem c5_87_114 : Offers 100000 48000 56000 (5:Fin 8) 12674649 16215161 := join c5_87_100 c5_101_114 (by decide) (by decide) (by decide)
theorem c5_58_114 : Offers 100000 48000 56000 (5:Fin 8) 8989321 16215161 := join c5_58_86 c5_87_114 (by decide) (by decide) (by decide)
theorem c5_0_114 : Offers 100000 48000 56000 (5:Fin 8) 1620297 16215161 := join c5_0_57 c5_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150373 : Nat.Prime 150373 := prime_cert%
  [small {2; 3; 29},
   pock (4177, 5, 2 ^ 4 * 3 ^ 2 * 29),
   pock (150373, 5, 2 ^ 2 * 3 ^ 2 * 4177)]

theorem pilot_prime_172933 : Nat.Prime 172933 := prime_cert%
  [small {2; 3; 5; 11; 131},
   pock (14411, 2, 2 * 5 * 11 * 131),
   pock (172933, 2, 2 ^ 2 * 3 * 14411)]

theorem pilot_prime_195493 : Nat.Prime 195493 := prime_cert%
  [small {2; 3; 11; 1481},
   pock (195493, 5, 2 ^ 2 * 3 * 11 * 1481)]

theorem pilot_prime_217909 : Nat.Prime 217909 := prime_cert%
  [small {2; 3; 17; 89},
   pock (6053, 2, 2 ^ 2 * 17 * 89),
   pock (217909, 2, 2 ^ 2 * 3 ^ 2 * 6053)]

theorem pilot_prime_240421 : Nat.Prime 240421 := prime_cert%
  [small {2; 3; 5; 2003},
   pock (4007, 5, 2 * 2003),
   pock (240421, 6, 2 ^ 2 * 3 * 5 * 4007)]

theorem pilot_prime_262981 : Nat.Prime 262981 := prime_cert%
  [small {2; 3; 5; 487},
   pock (262981, 2, 2 ^ 2 * 3 ^ 3 * 5 * 487)]

theorem pilot_prime_285301 : Nat.Prime 285301 := prime_cert%
  [small {2; 3; 5; 317},
   pock (285301, 17, 2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 317)]

theorem pilot_prime_307669 : Nat.Prime 307669 := prime_cert%
  [small {2; 3; 89},
   pock (4273, 5, 2 ^ 4 * 3 * 89),
   pock (25639, 3, 2 * 3 * 4273),
   pock (307669, 2, 2 ^ 2 * 3 * 25639)]

theorem pilot_prime_330229 : Nat.Prime 330229 := prime_cert%
  [small {2; 3; 2293},
   pock (9173, 2, 2 ^ 2 * 2293),
   pock (330229, 2, 2 ^ 2 * 3 ^ 2 * 9173)]

theorem pilot_prime_352741 : Nat.Prime 352741 := prime_cert%
  [small {2; 3; 5; 2939},
   pock (5879, 11, 2 * 2939),
   pock (352741, 10, 2 ^ 2 * 3 * 5 * 5879)]

theorem pilot_prime_375253 : Nat.Prime 375253 := prime_cert%
  [small {2; 3; 5; 53; 59},
   pock (31271, 7, 2 * 5 * 53 * 59),
   pock (375253, 5, 2 ^ 2 * 3 * 31271)]

theorem pilot_prime_397429 : Nat.Prime 397429 := prime_cert%
  [small {2; 3; 29; 571},
   pock (33119, 7, 2 * 29 * 571),
   pock (397429, 2, 2 ^ 2 * 3 * 33119)]

theorem pilot_prime_419893 : Nat.Prime 419893 := prime_cert%
  [small {2; 3; 5; 11; 53},
   pock (3181, 7, 2 ^ 2 * 3 * 5 * 53),
   pock (419893, 2, 2 ^ 2 * 3 * 11 * 3181)]

theorem pilot_prime_442069 : Nat.Prime 442069 := prime_cert%
  [small {2; 3; 11; 17; 197},
   pock (442069, 2, 2 ^ 2 * 3 * 11 * 17 * 197)]

theorem pilot_prime_464437 : Nat.Prime 464437 := prime_cert%
  [small {2; 3; 7; 19; 97},
   pock (464437, 5, 2 ^ 2 * 3 ^ 2 * 7 * 19 * 97)]

theorem pilot_prime_486949 : Nat.Prime 486949 := prime_cert%
  [small {2; 3; 7; 11; 17; 31},
   pock (486949, 6, 2 ^ 2 * 3 * 7 * 11 * 17 * 31)]

theorem pilot_prime_509413 : Nat.Prime 509413 := prime_cert%
  [small {2; 3; 5; 283},
   pock (42451, 3, 2 * 3 * 5 ^ 2 * 283),
   pock (509413, 2, 2 ^ 2 * 3 * 42451)]

theorem pilot_prime_531877 : Nat.Prime 531877 := prime_cert%
  [small {2; 3; 127; 349},
   pock (531877, 5, 2 ^ 2 * 3 * 127 * 349)]

theorem pilot_prime_554293 : Nat.Prime 554293 := prime_cert%
  [small {2; 3; 89; 173},
   pock (554293, 5, 2 ^ 2 * 3 ^ 2 * 89 * 173)]

theorem pilot_prime_576757 : Nat.Prime 576757 := prime_cert%
  [small {2; 3; 37; 433},
   pock (576757, 6, 2 ^ 2 * 3 ^ 2 * 37 * 433)]

theorem pilot_prime_598981 : Nat.Prime 598981 := prime_cert%
  [small {2; 3; 5; 67; 149},
   pock (598981, 2, 2 ^ 2 * 3 * 5 * 67 * 149)]

theorem pilot_prime_621541 : Nat.Prime 621541 := prime_cert%
  [small {2; 3; 5; 1151},
   pock (621541, 2, 2 ^ 2 * 3 ^ 3 * 5 * 1151)]

theorem pilot_prime_644101 : Nat.Prime 644101 := prime_cert%
  [small {2; 3; 5; 19; 113},
   pock (644101, 2, 2 ^ 2 * 3 * 5 ^ 2 * 19 * 113)]

theorem pilot_prime_666277 : Nat.Prime 666277 := prime_cert%
  [small {2; 3; 5; 7; 13; 61},
   pock (4271, 7, 2 * 5 * 7 * 61),
   pock (666277, 6, 2 ^ 2 * 3 * 13 * 4271)]

theorem pilot_prime_688741 : Nat.Prime 688741 := prime_cert%
  [small {2; 3; 5; 13; 883},
   pock (688741, 6, 2 ^ 2 * 3 * 5 * 13 * 883)]

theorem pilot_prime_710917 : Nat.Prime 710917 := prime_cert%
  [small {2; 3; 19; 1559},
   pock (59243, 2, 2 * 19 * 1559),
   pock (710917, 6, 2 ^ 2 * 3 * 59243)]

theorem pilot_prime_733477 : Nat.Prime 733477 := prime_cert%
  [small {2; 3; 19; 67},
   pock (3217, 5, 2 ^ 4 * 3 * 67),
   pock (733477, 2, 2 ^ 2 * 3 * 19 * 3217)]

theorem pilot_prime_755509 : Nat.Prime 755509 := prime_cert%
  [small {2; 3; 13; 29; 167},
   pock (755509, 6, 2 ^ 2 * 3 * 13 * 29 * 167)]

theorem pilot_prime_777877 : Nat.Prime 777877 := prime_cert%
  [small {2; 3; 11; 71; 83},
   pock (777877, 5, 2 ^ 2 * 3 * 11 * 71 * 83)]

theorem pilot_prime_800053 : Nat.Prime 800053 := prime_cert%
  [small {2; 3; 11; 19; 29},
   pock (800053, 6, 2 ^ 2 * 3 * 11 ^ 2 * 19 * 29)]

theorem pilot_prime_822517 : Nat.Prime 822517 := prime_cert%
  [small {2; 3; 43; 797},
   pock (68543, 5, 2 * 43 * 797),
   pock (822517, 2, 2 ^ 2 * 3 * 68543)]

theorem pilot_prime_844549 : Nat.Prime 844549 := prime_cert%
  [small {2; 3; 7; 11; 457},
   pock (70379, 6, 2 * 7 * 11 * 457),
   pock (844549, 2, 2 ^ 2 * 3 * 70379)]

theorem pilot_prime_866917 : Nat.Prime 866917 := prime_cert%
  [small {2; 3; 23; 349},
   pock (866917, 5, 2 ^ 2 * 3 ^ 3 * 23 * 349)]

theorem pilot_prime_889429 : Nat.Prime 889429 := prime_cert%
  [small {2; 3; 19; 47; 83},
   pock (889429, 2, 2 ^ 2 * 3 * 19 * 47 * 83)]

theorem pilot_prime_911893 : Nat.Prime 911893 := prime_cert%
  [small {2; 3; 5; 17; 149},
   pock (75991, 11, 2 * 3 * 5 * 17 * 149),
   pock (911893, 5, 2 ^ 2 * 3 * 75991)]

theorem pilot_prime_934117 : Nat.Prime 934117 := prime_cert%
  [small {2; 3; 17; 19; 241},
   pock (934117, 11, 2 ^ 2 * 3 * 17 * 19 * 241)]

theorem pilot_prime_956341 : Nat.Prime 956341 := prime_cert%
  [small {2; 3; 5; 7; 11; 23},
   pock (956341, 6, 2 ^ 2 * 3 ^ 3 * 5 * 7 * 11 * 23)]

theorem pilot_prime_978853 : Nat.Prime 978853 := prime_cert%
  [small {2; 3; 7; 43; 271},
   pock (978853, 58, 2 ^ 2 * 3 * 7 * 43 * 271)]

theorem pilot_prime_1001173 : Nat.Prime 1001173 := prime_cert%
  [small {2; 3; 5; 103},
   pock (83431, 12, 2 * 3 ^ 4 * 5 * 103),
   pock (1001173, 5, 2 ^ 2 * 3 * 83431)]

theorem pilot_prime_1023733 : Nat.Prime 1023733 := prime_cert%
  [small {2; 3; 7; 677},
   pock (9479, 7, 2 * 7 * 677),
   pock (1023733, 2, 2 ^ 2 * 3 ^ 3 * 9479)]

theorem pilot_prime_1046053 : Nat.Prime 1046053 := prime_cert%
  [small {2; 3; 7; 593},
   pock (1046053, 2, 2 ^ 2 * 3 ^ 2 * 7 ^ 2 * 593)]

theorem pilot_prime_1068517 : Nat.Prime 1068517 := prime_cert%
  [small {2; 3; 67; 443},
   pock (1068517, 2, 2 ^ 2 * 3 ^ 2 * 67 * 443)]

theorem pilot_prime_1090597 : Nat.Prime 1090597 := prime_cert%
  [small {2; 3; 5; 13; 233},
   pock (6991, 6, 2 * 3 * 5 * 233),
   pock (1090597, 5, 2 ^ 2 * 3 * 13 * 6991)]

theorem pilot_prime_1113157 : Nat.Prime 1113157 := prime_cert%
  [small {2; 3; 11; 937},
   pock (1113157, 5, 2 ^ 2 * 3 ^ 3 * 11 * 937)]

theorem pilot_prime_1135429 : Nat.Prime 1135429 := prime_cert%
  [small {2; 3; 7; 1931},
   pock (1135429, 18, 2 ^ 2 * 3 * 7 ^ 2 * 1931)]

theorem pilot_prime_1157749 : Nat.Prime 1157749 := prime_cert%
  [small {2; 3; 89; 271},
   pock (48239, 7, 2 * 89 * 271),
   pock (96479, 11, 2 * 48239),
   pock (1157749, 2, 2 ^ 2 * 3 * 96479)]

theorem pilot_prime_1180117 : Nat.Prime 1180117 := prime_cert%
  [small {2; 3; 7; 223},
   pock (1180117, 2, 2 ^ 2 * 3 ^ 3 * 7 ^ 2 * 223)]

theorem pilot_prime_1202629 : Nat.Prime 1202629 := prime_cert%
  [small {2; 3; 7; 103; 139},
   pock (1202629, 10, 2 ^ 2 * 3 * 7 * 103 * 139)]

theorem pilot_prime_1225093 : Nat.Prime 1225093 := prime_cert%
  [small {2; 3; 5; 11; 29},
   pock (9281, 3, 2 ^ 6 * 5 * 29),
   pock (1225093, 2, 2 ^ 2 * 3 * 11 * 9281)]

theorem pilot_prime_1247557 : Nat.Prime 1247557 := prime_cert%
  [small {2; 3; 61; 71},
   pock (8663, 5, 2 * 61 * 71),
   pock (17327, 5, 2 * 8663),
   pock (103963, 2, 2 * 3 * 17327),
   pock (1247557, 2, 2 ^ 2 * 3 * 103963)]

theorem pilot_prime_1269733 : Nat.Prime 1269733 := prime_cert%
  [small {2; 3; 19; 29},
   pock (5569, 13, 2 ^ 6 * 3 * 29),
   pock (1269733, 2, 2 ^ 2 * 3 * 19 * 5569)]

theorem pilot_prime_1292293 : Nat.Prime 1292293 := prime_cert%
  [small {2; 3; 7; 641},
   pock (35897, 3, 2 ^ 3 * 7 * 641),
   pock (1292293, 2, 2 ^ 2 * 3 ^ 2 * 35897)]

theorem pilot_prime_1314853 : Nat.Prime 1314853 := prime_cert%
  [small {2; 3; 7; 11; 1423},
   pock (1314853, 2, 2 ^ 2 * 3 * 7 * 11 * 1423)]

theorem pilot_prime_1337317 : Nat.Prime 1337317 := prime_cert%
  [small {2; 3; 5; 7; 199},
   pock (55721, 3, 2 ^ 3 * 5 * 7 * 199),
   pock (111443, 2, 2 * 55721),
   pock (1337317, 13, 2 ^ 2 * 3 * 111443)]

theorem pilot_prime_1359733 : Nat.Prime 1359733 := prime_cert%
  [small {2; 3; 5; 11; 103},
   pock (10301, 2, 2 ^ 2 * 5 ^ 2 * 103),
   pock (1359733, 2, 2 ^ 2 * 3 * 11 * 10301)]

theorem pilot_prime_1381621 : Nat.Prime 1381621 := prime_cert%
  [small {2; 3; 5; 29; 397},
   pock (23027, 2, 2 * 29 * 397),
   pock (1381621, 6, 2 ^ 2 * 3 * 5 * 23027)]

theorem pilot_prime_1404181 : Nat.Prime 1404181 := prime_cert%
  [small {2; 3; 5; 29; 269},
   pock (1404181, 6, 2 ^ 2 * 3 ^ 2 * 5 * 29 * 269)]

theorem pilot_prime_1426741 : Nat.Prime 1426741 := prime_cert%
  [small {2; 3; 5; 7; 43; 79},
   pock (1426741, 2, 2 ^ 2 * 3 * 5 * 7 * 43 * 79)]

theorem pilot_prime_1449061 : Nat.Prime 1449061 := prime_cert%
  [small {2; 3; 5; 7; 23},
   pock (24151, 6, 2 * 3 * 5 ^ 2 * 7 * 23),
   pock (1449061, 2, 2 ^ 2 * 3 * 5 * 24151)]

theorem pilot_prime_1471621 : Nat.Prime 1471621 := prime_cert%
  [small {2; 3; 5; 613},
   pock (6131, 2, 2 * 5 * 613),
   pock (12263, 5, 2 * 6131),
   pock (24527, 5, 2 * 12263),
   pock (1471621, 6, 2 ^ 2 * 3 * 5 * 24527)]

theorem pilot_prime_1494133 : Nat.Prime 1494133 := prime_cert%
  [small {2; 3; 89; 1399},
   pock (1494133, 2, 2 ^ 2 * 3 * 89 * 1399)]

theorem pilot_prime_1516693 : Nat.Prime 1516693 := prime_cert%
  [small {2; 3; 97; 1303},
   pock (1516693, 5, 2 ^ 2 * 3 * 97 * 1303)]

theorem pilot_prime_1539253 : Nat.Prime 1539253 := prime_cert%
  [small {2; 3; 11; 13; 23},
   pock (1539253, 2, 2 ^ 2 * 3 ^ 2 * 11 * 13 ^ 2 * 23)]

theorem pilot_prime_1561429 : Nat.Prime 1561429 := prime_cert%
  [small {2; 3; 11; 73},
   pock (3943, 3, 2 * 3 ^ 3 * 73),
   pock (1561429, 6, 2 ^ 2 * 3 ^ 2 * 11 * 3943)]

theorem pilot_prime_1583749 : Nat.Prime 1583749 := prime_cert%
  [small {2; 3; 29; 37; 41},
   pock (1583749, 10, 2 ^ 2 * 3 ^ 2 * 29 * 37 * 41)]

theorem pilot_prime_1606309 : Nat.Prime 1606309 := prime_cert%
  [small {2; 3; 11; 43; 283},
   pock (1606309, 2, 2 ^ 2 * 3 * 11 * 43 * 283)]

theorem pilot_prime_1628773 : Nat.Prime 1628773 := prime_cert%
  [small {2; 3; 5; 7; 277},
   pock (135731, 6, 2 * 5 * 7 ^ 2 * 277),
   pock (1628773, 2, 2 ^ 2 * 3 * 135731)]

theorem pilot_prime_1651093 : Nat.Prime 1651093 := prime_cert%
  [small {2; 3; 223; 617},
   pock (1651093, 5, 2 ^ 2 * 3 * 223 * 617)]

theorem pilot_prime_1673509 : Nat.Prime 1673509 := prime_cert%
  [small {2; 3; 11; 2113},
   pock (139459, 2, 2 * 3 * 11 * 2113),
   pock (1673509, 2, 2 ^ 2 * 3 * 139459)]

theorem pilot_prime_1696069 : Nat.Prime 1696069 := prime_cert%
  [small {2; 3; 11; 2141},
   pock (4283, 2, 2 * 2141),
   pock (1696069, 2, 2 ^ 2 * 3 ^ 2 * 11 * 4283)]

theorem pilot_prime_1718389 : Nat.Prime 1718389 := prime_cert%
  [small {2; 3; 7; 2273},
   pock (1718389, 2, 2 ^ 2 * 3 ^ 3 * 7 * 2273)]

theorem pilot_prime_1740853 : Nat.Prime 1740853 := prime_cert%
  [small {2; 3; 199},
   pock (1740853, 2, 2 ^ 2 * 3 ^ 7 * 199)]

theorem pilot_prime_1763413 : Nat.Prime 1763413 := prime_cert%
  [small {2; 3; 7; 2999},
   pock (1763413, 2, 2 ^ 2 * 3 * 7 ^ 2 * 2999)]

theorem pilot_prime_1785541 : Nat.Prime 1785541 := prime_cert%
  [small {2; 3; 5; 43; 173},
   pock (14879, 7, 2 * 43 * 173),
   pock (29759, 7, 2 * 14879),
   pock (1785541, 6, 2 ^ 2 * 3 * 5 * 29759)]

theorem pilot_prime_1807957 : Nat.Prime 1807957 := prime_cert%
  [small {2; 3; 5; 31},
   pock (50221, 13, 2 ^ 2 * 3 ^ 4 * 5 * 31),
   pock (1807957, 11, 2 ^ 2 * 3 ^ 2 * 50221)]

theorem pilot_prime_1830469 : Nat.Prime 1830469 := prime_cert%
  [small {2; 3; 19; 223},
   pock (25423, 3, 2 * 3 * 19 * 223),
   pock (152539, 2, 2 * 3 * 25423),
   pock (1830469, 2, 2 ^ 2 * 3 * 152539)]

theorem pilot_prime_1852789 : Nat.Prime 1852789 := prime_cert%
  [small {2; 3; 7; 23; 137},
   pock (1852789, 6, 2 ^ 2 * 3 * 7 ^ 2 * 23 * 137)]

theorem pilot_prime_1875109 : Nat.Prime 1875109 := prime_cert%
  [small {2; 3; 5; 7; 31},
   pock (8681, 15, 2 ^ 3 * 5 * 7 * 31),
   pock (156259, 2, 2 * 3 ^ 2 * 8681),
   pock (1875109, 2, 2 ^ 2 * 3 * 156259)]

theorem pilot_prime_1897669 : Nat.Prime 1897669 := prime_cert%
  [small {2; 3; 61},
   pock (5857, 7, 2 ^ 5 * 3 * 61),
   pock (1897669, 2, 2 ^ 2 * 3 ^ 4 * 5857)]

theorem pilot_prime_1919509 : Nat.Prime 1919509 := prime_cert%
  [small {2; 3; 103; 1553},
   pock (1919509, 2, 2 ^ 2 * 3 * 103 * 1553)]

theorem pilot_prime_1942021 : Nat.Prime 1942021 := prime_cert%
  [small {2; 3; 5; 29; 31},
   pock (10789, 2, 2 ^ 2 * 3 * 29 * 31),
   pock (1942021, 6, 2 ^ 2 * 3 ^ 2 * 5 * 10789)]

theorem pilot_prime_1964437 : Nat.Prime 1964437 := prime_cert%
  [small {2; 3; 127; 1289},
   pock (1964437, 2, 2 ^ 2 * 3 * 127 * 1289)]

theorem pilot_prime_1986997 : Nat.Prime 1986997 := prime_cert%
  [small {2; 3; 11; 53; 71},
   pock (15053, 2, 2 ^ 2 * 53 * 71),
   pock (1986997, 5, 2 ^ 2 * 3 * 11 * 15053)]

theorem pilot_prime_2009509 : Nat.Prime 2009509 := prime_cert%
  [small {2; 3; 151; 1109},
   pock (2009509, 11, 2 ^ 2 * 3 * 151 * 1109)]

theorem pilot_prime_2032021 : Nat.Prime 2032021 := prime_cert%
  [small {2; 3; 5; 53; 71},
   pock (2032021, 2, 2 ^ 2 * 3 ^ 3 * 5 * 53 * 71)]

theorem pilot_prime_2054581 : Nat.Prime 2054581 := prime_cert%
  [small {2; 3; 5; 11; 283},
   pock (2054581, 6, 2 ^ 2 * 3 * 5 * 11 ^ 2 * 283)]

theorem pilot_prime_2076901 : Nat.Prime 2076901 := prime_cert%
  [small {2; 3; 5; 7; 23; 43},
   pock (2076901, 2, 2 ^ 2 * 3 * 5 ^ 2 * 7 * 23 * 43)]

theorem pilot_prime_2099221 : Nat.Prime 2099221 := prime_cert%
  [small {2; 3; 5; 59; 593},
   pock (2099221, 2, 2 ^ 2 * 3 * 5 * 59 * 593)]

theorem pilot_prime_2121781 : Nat.Prime 2121781 := prime_cert%
  [small {2; 3; 5; 13; 17},
   pock (17681, 3, 2 ^ 4 * 5 * 13 * 17),
   pock (35363, 2, 2 * 17681),
   pock (2121781, 6, 2 ^ 2 * 3 * 5 * 35363)]

theorem pilot_prime_2143957 : Nat.Prime 2143957 := prime_cert%
  [small {2; 3; 5; 53; 337},
   pock (3371, 2, 2 * 5 * 337),
   pock (2143957, 2, 2 ^ 2 * 3 * 53 * 3371)]

theorem pilot_prime_2165941 : Nat.Prime 2165941 := prime_cert%
  [small {2; 3; 5; 7; 191},
   pock (2165941, 2, 2 ^ 2 * 3 ^ 4 * 5 * 7 * 191)]

theorem pilot_prime_2188309 : Nat.Prime 2188309 := prime_cert%
  [small {2; 3; 17; 631},
   pock (2188309, 2, 2 ^ 2 * 3 * 17 ^ 2 * 631)]

theorem pilot_prime_2210773 : Nat.Prime 2210773 := prime_cert%
  [small {2; 3; 5; 23; 89},
   pock (184231, 12, 2 * 3 ^ 2 * 5 * 23 * 89),
   pock (2210773, 2, 2 ^ 2 * 3 * 184231)]

theorem pilot_prime_2232613 : Nat.Prime 2232613 := prime_cert%
  [small {2; 3; 17; 19},
   pock (62017, 10, 2 ^ 6 * 3 * 17 * 19),
   pock (2232613, 2, 2 ^ 2 * 3 ^ 2 * 62017)]

theorem pilot_prime_2254933 : Nat.Prime 2254933 := prime_cert%
  [small {2; 3; 11; 13; 73},
   pock (20879, 11, 2 * 11 * 13 * 73),
   pock (2254933, 11, 2 ^ 2 * 3 ^ 3 * 20879)]

theorem pilot_prime_2277493 : Nat.Prime 2277493 := prime_cert%
  [small {2; 3; 7; 19; 1427},
   pock (2277493, 2, 2 ^ 2 * 3 * 7 * 19 * 1427)]

theorem pilot_prime_2299189 : Nat.Prime 2299189 := prime_cert%
  [small {2; 3; 11; 2903},
   pock (191599, 3, 2 * 3 * 11 * 2903),
   pock (2299189, 6, 2 ^ 2 * 3 * 191599)]

theorem pilot_prime_2321749 : Nat.Prime 2321749 := prime_cert%
  [small {2; 3; 11; 13; 41},
   pock (2321749, 6, 2 ^ 2 * 3 ^ 2 * 11 ^ 2 * 13 * 41)]

theorem pilot_prime_2344261 : Nat.Prime 2344261 := prime_cert%
  [small {2; 3; 5; 89; 439},
   pock (2344261, 2, 2 ^ 2 * 3 * 5 * 89 * 439)]

theorem pilot_prime_2366629 : Nat.Prime 2366629 := prime_cert%
  [small {2; 3; 11; 83},
   pock (17929, 11, 2 ^ 3 * 3 ^ 3 * 83),
   pock (2366629, 6, 2 ^ 2 * 3 * 11 * 17929)]

theorem pilot_prime_2389141 : Nat.Prime 2389141 := prime_cert%
  [small {2; 3; 5; 13; 1021},
   pock (2389141, 2, 2 ^ 2 * 3 ^ 2 * 5 * 13 * 1021)]

theorem pilot_prime_2411413 : Nat.Prime 2411413 := prime_cert%
  [small {2; 3; 7; 13; 23},
   pock (8737, 5, 2 ^ 5 * 3 * 7 * 13),
   pock (2411413, 2, 2 ^ 2 * 3 * 23 * 8737)]

theorem pilot_prime_2433829 : Nat.Prime 2433829 := prime_cert%
  [small {2; 3; 127; 1597},
   pock (2433829, 2, 2 ^ 2 * 3 * 127 * 1597)]

theorem pilot_prime_2456341 : Nat.Prime 2456341 := prime_cert%
  [small {2; 3; 5; 379},
   pock (6823, 3, 2 * 3 ^ 2 * 379),
   pock (40939, 2, 2 * 3 * 6823),
   pock (2456341, 6, 2 ^ 2 * 3 * 5 * 40939)]

theorem pilot_prime_2478709 : Nat.Prime 2478709 := prime_cert%
  [small {2; 3; 59; 389},
   pock (2478709, 2, 2 ^ 2 * 3 ^ 3 * 59 * 389)]

theorem pilot_prime_2501269 : Nat.Prime 2501269 := prime_cert%
  [small {2; 3; 7; 11; 2707},
   pock (2501269, 2, 2 ^ 2 * 3 * 7 * 11 * 2707)]

theorem pilot_prime_2523589 : Nat.Prime 2523589 := prime_cert%
  [small {2; 3; 11; 79},
   pock (210299, 2, 2 * 11 ^ 3 * 79),
   pock (2523589, 6, 2 ^ 2 * 3 * 210299)]

theorem pilot_prime_2546149 : Nat.Prime 2546149 := prime_cert%
  [small {2; 3; 11; 2411},
   pock (19289, 3, 2 ^ 3 * 2411),
   pock (2546149, 2, 2 ^ 2 * 3 * 11 * 19289)]

theorem pilot_prime_2568469 : Nat.Prime 2568469 := prime_cert%
  [small {2; 3; 7; 13},
   pock (30577, 5, 2 ^ 4 * 3 * 7 ^ 2 * 13),
   pock (2568469, 6, 2 ^ 2 * 3 * 7 * 30577)]

theorem pilot_prime_2590837 : Nat.Prime 2590837 := prime_cert%
  [small {2; 3; 5; 43; 251},
   pock (5021, 3, 2 ^ 2 * 5 * 251),
   pock (2590837, 2, 2 ^ 2 * 3 * 43 * 5021)]

theorem pilot_prime_2613397 : Nat.Prime 2613397 := prime_cert%
  [small {2; 3; 89; 2447},
   pock (2613397, 2, 2 ^ 2 * 3 * 89 * 2447)]

theorem pilot_prime_2635909 : Nat.Prime 2635909 := prime_cert%
  [small {2; 3; 11; 19; 1051},
   pock (2635909, 6, 2 ^ 2 * 3 * 11 * 19 * 1051)]

theorem pilot_prime_2658373 : Nat.Prime 2658373 := prime_cert%
  [small {2; 3; 19; 29; 67},
   pock (7639, 7, 2 * 3 * 19 * 67),
   pock (2658373, 14, 2 ^ 2 * 3 * 29 * 7639)]

theorem pilot_prime_2680837 : Nat.Prime 2680837 := prime_cert%
  [small {2; 3; 19; 2939},
   pock (5879, 11, 2 * 2939),
   pock (223403, 2, 2 * 19 * 5879),
   pock (2680837, 2, 2 ^ 2 * 3 * 223403)]

theorem pilot_prime_2703013 : Nat.Prime 2703013 := prime_cert%
  [small {2; 3; 13; 61; 71},
   pock (8663, 5, 2 * 61 * 71),
   pock (17327, 5, 2 * 8663),
   pock (2703013, 5, 2 ^ 2 * 3 * 13 * 17327)]

theorem c6_0_0 : Offers 100000 48000 56000 (6:Fin 8) 1621147 1749147 := single 100000 48000 56000 150373 (6:Fin 8) pilot_prime_150373 (by decide) (by decide) (by decide)
theorem c6_1_1 : Offers 100000 48000 56000 (6:Fin 8) 1748987 1876987 := single 100000 48000 56000 172933 (6:Fin 8) pilot_prime_172933 (by decide) (by decide) (by decide)
theorem c6_0_1 : Offers 100000 48000 56000 (6:Fin 8) 1621147 1876987 := join c6_0_0 c6_1_1 (by decide) (by decide) (by decide)
theorem c6_2_2 : Offers 100000 48000 56000 (6:Fin 8) 1876827 2004827 := single 100000 48000 56000 195493 (6:Fin 8) pilot_prime_195493 (by decide) (by decide) (by decide)
theorem c6_3_3 : Offers 100000 48000 56000 (6:Fin 8) 2003851 2131851 := single 100000 48000 56000 217909 (6:Fin 8) pilot_prime_217909 (by decide) (by decide) (by decide)
theorem c6_2_3 : Offers 100000 48000 56000 (6:Fin 8) 1876827 2131851 := join c6_2_2 c6_3_3 (by decide) (by decide) (by decide)
theorem c6_0_3 : Offers 100000 48000 56000 (6:Fin 8) 1621147 2131851 := join c6_0_1 c6_2_3 (by decide) (by decide) (by decide)
theorem c6_4_4 : Offers 100000 48000 56000 (6:Fin 8) 2131419 2259419 := single 100000 48000 56000 240421 (6:Fin 8) pilot_prime_240421 (by decide) (by decide) (by decide)
theorem c6_5_5 : Offers 100000 48000 56000 (6:Fin 8) 2259259 2387259 := single 100000 48000 56000 262981 (6:Fin 8) pilot_prime_262981 (by decide) (by decide) (by decide)
theorem c6_4_5 : Offers 100000 48000 56000 (6:Fin 8) 2131419 2387259 := join c6_4_4 c6_5_5 (by decide) (by decide) (by decide)
theorem c6_6_6 : Offers 100000 48000 56000 (6:Fin 8) 2385739 2513739 := single 100000 48000 56000 285301 (6:Fin 8) pilot_prime_285301 (by decide) (by decide) (by decide)
theorem c6_7_7 : Offers 100000 48000 56000 (6:Fin 8) 2512491 2640491 := single 100000 48000 56000 307669 (6:Fin 8) pilot_prime_307669 (by decide) (by decide) (by decide)
theorem c6_6_7 : Offers 100000 48000 56000 (6:Fin 8) 2385739 2640491 := join c6_6_6 c6_7_7 (by decide) (by decide) (by decide)
theorem c6_4_7 : Offers 100000 48000 56000 (6:Fin 8) 2131419 2640491 := join c6_4_5 c6_6_7 (by decide) (by decide) (by decide)
theorem c6_0_7 : Offers 100000 48000 56000 (6:Fin 8) 1621147 2640491 := join c6_0_3 c6_4_7 (by decide) (by decide) (by decide)
theorem c6_8_8 : Offers 100000 48000 56000 (6:Fin 8) 2640331 2768331 := single 100000 48000 56000 330229 (6:Fin 8) pilot_prime_330229 (by decide) (by decide) (by decide)
theorem c6_9_9 : Offers 100000 48000 56000 (6:Fin 8) 2767899 2895899 := single 100000 48000 56000 352741 (6:Fin 8) pilot_prime_352741 (by decide) (by decide) (by decide)
theorem c6_8_9 : Offers 100000 48000 56000 (6:Fin 8) 2640331 2895899 := join c6_8_8 c6_9_9 (by decide) (by decide) (by decide)
theorem c6_10_10 : Offers 100000 48000 56000 (6:Fin 8) 2895467 3023467 := single 100000 48000 56000 375253 (6:Fin 8) pilot_prime_375253 (by decide) (by decide) (by decide)
theorem c6_11_11 : Offers 100000 48000 56000 (6:Fin 8) 3021131 3149131 := single 100000 48000 56000 397429 (6:Fin 8) pilot_prime_397429 (by decide) (by decide) (by decide)
theorem c6_10_11 : Offers 100000 48000 56000 (6:Fin 8) 2895467 3149131 := join c6_10_10 c6_11_11 (by decide) (by decide) (by decide)
theorem c6_8_11 : Offers 100000 48000 56000 (6:Fin 8) 2640331 3149131 := join c6_8_9 c6_10_11 (by decide) (by decide) (by decide)
theorem c6_12_12 : Offers 100000 48000 56000 (6:Fin 8) 3148427 3276427 := single 100000 48000 56000 419893 (6:Fin 8) pilot_prime_419893 (by decide) (by decide) (by decide)
theorem c6_13_13 : Offers 100000 48000 56000 (6:Fin 8) 3274091 3402091 := single 100000 48000 56000 442069 (6:Fin 8) pilot_prime_442069 (by decide) (by decide) (by decide)
theorem c6_12_13 : Offers 100000 48000 56000 (6:Fin 8) 3148427 3402091 := join c6_12_12 c6_13_13 (by decide) (by decide) (by decide)
theorem c6_14_14 : Offers 100000 48000 56000 (6:Fin 8) 3400843 3528843 := single 100000 48000 56000 464437 (6:Fin 8) pilot_prime_464437 (by decide) (by decide) (by decide)
theorem c6_12_14 : Offers 100000 48000 56000 (6:Fin 8) 3148427 3528843 := join c6_12_13 c6_14_14 (by decide) (by decide) (by decide)
theorem c6_8_14 : Offers 100000 48000 56000 (6:Fin 8) 2640331 3528843 := join c6_8_11 c6_12_14 (by decide) (by decide) (by decide)
theorem c6_0_14 : Offers 100000 48000 56000 (6:Fin 8) 1621147 3528843 := join c6_0_7 c6_8_14 (by decide) (by decide) (by decide)
theorem c6_15_15 : Offers 100000 48000 56000 (6:Fin 8) 3528411 3656411 := single 100000 48000 56000 486949 (6:Fin 8) pilot_prime_486949 (by decide) (by decide) (by decide)
theorem c6_16_16 : Offers 100000 48000 56000 (6:Fin 8) 3655707 3783707 := single 100000 48000 56000 509413 (6:Fin 8) pilot_prime_509413 (by decide) (by decide) (by decide)
theorem c6_15_16 : Offers 100000 48000 56000 (6:Fin 8) 3528411 3783707 := join c6_15_15 c6_16_16 (by decide) (by decide) (by decide)
theorem c6_17_17 : Offers 100000 48000 56000 (6:Fin 8) 3783003 3911003 := single 100000 48000 56000 531877 (6:Fin 8) pilot_prime_531877 (by decide) (by decide) (by decide)
theorem c6_18_18 : Offers 100000 48000 56000 (6:Fin 8) 3910027 4038027 := single 100000 48000 56000 554293 (6:Fin 8) pilot_prime_554293 (by decide) (by decide) (by decide)
theorem c6_17_18 : Offers 100000 48000 56000 (6:Fin 8) 3783003 4038027 := join c6_17_17 c6_18_18 (by decide) (by decide) (by decide)
theorem c6_15_18 : Offers 100000 48000 56000 (6:Fin 8) 3528411 4038027 := join c6_15_16 c6_17_18 (by decide) (by decide) (by decide)
theorem c6_19_19 : Offers 100000 48000 56000 (6:Fin 8) 4037323 4165323 := single 100000 48000 56000 576757 (6:Fin 8) pilot_prime_576757 (by decide) (by decide) (by decide)
theorem c6_20_20 : Offers 100000 48000 56000 (6:Fin 8) 4163259 4291259 := single 100000 48000 56000 598981 (6:Fin 8) pilot_prime_598981 (by decide) (by decide) (by decide)
theorem c6_19_20 : Offers 100000 48000 56000 (6:Fin 8) 4037323 4291259 := join c6_19_19 c6_20_20 (by decide) (by decide) (by decide)
theorem c6_21_21 : Offers 100000 48000 56000 (6:Fin 8) 4291099 4419099 := single 100000 48000 56000 621541 (6:Fin 8) pilot_prime_621541 (by decide) (by decide) (by decide)
theorem c6_19_21 : Offers 100000 48000 56000 (6:Fin 8) 4037323 4419099 := join c6_19_20 c6_21_21 (by decide) (by decide) (by decide)
theorem c6_15_21 : Offers 100000 48000 56000 (6:Fin 8) 3528411 4419099 := join c6_15_18 c6_19_21 (by decide) (by decide) (by decide)
theorem c6_22_22 : Offers 100000 48000 56000 (6:Fin 8) 4418939 4546939 := single 100000 48000 56000 644101 (6:Fin 8) pilot_prime_644101 (by decide) (by decide) (by decide)
theorem c6_23_23 : Offers 100000 48000 56000 (6:Fin 8) 4544603 4672603 := single 100000 48000 56000 666277 (6:Fin 8) pilot_prime_666277 (by decide) (by decide) (by decide)
theorem c6_22_23 : Offers 100000 48000 56000 (6:Fin 8) 4418939 4672603 := join c6_22_22 c6_23_23 (by decide) (by decide) (by decide)
theorem c6_24_24 : Offers 100000 48000 56000 (6:Fin 8) 4671899 4799899 := single 100000 48000 56000 688741 (6:Fin 8) pilot_prime_688741 (by decide) (by decide) (by decide)
theorem c6_25_25 : Offers 100000 48000 56000 (6:Fin 8) 4797563 4925563 := single 100000 48000 56000 710917 (6:Fin 8) pilot_prime_710917 (by decide) (by decide) (by decide)
theorem c6_24_25 : Offers 100000 48000 56000 (6:Fin 8) 4671899 4925563 := join c6_24_24 c6_25_25 (by decide) (by decide) (by decide)
theorem c6_22_25 : Offers 100000 48000 56000 (6:Fin 8) 4418939 4925563 := join c6_22_23 c6_24_25 (by decide) (by decide) (by decide)
theorem c6_26_26 : Offers 100000 48000 56000 (6:Fin 8) 4925403 5053403 := single 100000 48000 56000 733477 (6:Fin 8) pilot_prime_733477 (by decide) (by decide) (by decide)
theorem c6_27_27 : Offers 100000 48000 56000 (6:Fin 8) 5050251 5178251 := single 100000 48000 56000 755509 (6:Fin 8) pilot_prime_755509 (by decide) (by decide) (by decide)
theorem c6_26_27 : Offers 100000 48000 56000 (6:Fin 8) 4925403 5178251 := join c6_26_26 c6_27_27 (by decide) (by decide) (by decide)
theorem c6_28_28 : Offers 100000 48000 56000 (6:Fin 8) 5177003 5305003 := single 100000 48000 56000 777877 (6:Fin 8) pilot_prime_777877 (by decide) (by decide) (by decide)
theorem c6_26_28 : Offers 100000 48000 56000 (6:Fin 8) 4925403 5305003 := join c6_26_27 c6_28_28 (by decide) (by decide) (by decide)
theorem c6_22_28 : Offers 100000 48000 56000 (6:Fin 8) 4418939 5305003 := join c6_22_25 c6_26_28 (by decide) (by decide) (by decide)
theorem c6_15_28 : Offers 100000 48000 56000 (6:Fin 8) 3528411 5305003 := join c6_15_21 c6_22_28 (by decide) (by decide) (by decide)
theorem c6_0_28 : Offers 100000 48000 56000 (6:Fin 8) 1621147 5305003 := join c6_0_14 c6_15_28 (by decide) (by decide) (by decide)
theorem c6_29_29 : Offers 100000 48000 56000 (6:Fin 8) 5302667 5430667 := single 100000 48000 56000 800053 (6:Fin 8) pilot_prime_800053 (by decide) (by decide) (by decide)
theorem c6_30_30 : Offers 100000 48000 56000 (6:Fin 8) 5429963 5557963 := single 100000 48000 56000 822517 (6:Fin 8) pilot_prime_822517 (by decide) (by decide) (by decide)
theorem c6_29_30 : Offers 100000 48000 56000 (6:Fin 8) 5302667 5557963 := join c6_29_29 c6_30_30 (by decide) (by decide) (by decide)
theorem c6_31_31 : Offers 100000 48000 56000 (6:Fin 8) 5554811 5682811 := single 100000 48000 56000 844549 (6:Fin 8) pilot_prime_844549 (by decide) (by decide) (by decide)
theorem c6_32_32 : Offers 100000 48000 56000 (6:Fin 8) 5681563 5809563 := single 100000 48000 56000 866917 (6:Fin 8) pilot_prime_866917 (by decide) (by decide) (by decide)
theorem c6_31_32 : Offers 100000 48000 56000 (6:Fin 8) 5554811 5809563 := join c6_31_31 c6_32_32 (by decide) (by decide) (by decide)
theorem c6_29_32 : Offers 100000 48000 56000 (6:Fin 8) 5302667 5809563 := join c6_29_30 c6_31_32 (by decide) (by decide) (by decide)
theorem c6_33_33 : Offers 100000 48000 56000 (6:Fin 8) 5809131 5937131 := single 100000 48000 56000 889429 (6:Fin 8) pilot_prime_889429 (by decide) (by decide) (by decide)
theorem c6_34_34 : Offers 100000 48000 56000 (6:Fin 8) 5936427 6064427 := single 100000 48000 56000 911893 (6:Fin 8) pilot_prime_911893 (by decide) (by decide) (by decide)
theorem c6_33_34 : Offers 100000 48000 56000 (6:Fin 8) 5809131 6064427 := join c6_33_33 c6_34_34 (by decide) (by decide) (by decide)
theorem c6_35_35 : Offers 100000 48000 56000 (6:Fin 8) 6062363 6190363 := single 100000 48000 56000 934117 (6:Fin 8) pilot_prime_934117 (by decide) (by decide) (by decide)
theorem c6_36_36 : Offers 100000 48000 56000 (6:Fin 8) 6188299 6316299 := single 100000 48000 56000 956341 (6:Fin 8) pilot_prime_956341 (by decide) (by decide) (by decide)
theorem c6_35_36 : Offers 100000 48000 56000 (6:Fin 8) 6062363 6316299 := join c6_35_35 c6_36_36 (by decide) (by decide) (by decide)
theorem c6_33_36 : Offers 100000 48000 56000 (6:Fin 8) 5809131 6316299 := join c6_33_34 c6_35_36 (by decide) (by decide) (by decide)
theorem c6_29_36 : Offers 100000 48000 56000 (6:Fin 8) 5302667 6316299 := join c6_29_32 c6_33_36 (by decide) (by decide) (by decide)
theorem c6_37_37 : Offers 100000 48000 56000 (6:Fin 8) 6315867 6443867 := single 100000 48000 56000 978853 (6:Fin 8) pilot_prime_978853 (by decide) (by decide) (by decide)
theorem c6_38_38 : Offers 100000 48000 56000 (6:Fin 8) 6442347 6570347 := single 100000 48000 56000 1001173 (6:Fin 8) pilot_prime_1001173 (by decide) (by decide) (by decide)
theorem c6_37_38 : Offers 100000 48000 56000 (6:Fin 8) 6315867 6570347 := join c6_37_37 c6_38_38 (by decide) (by decide) (by decide)
theorem c6_39_39 : Offers 100000 48000 56000 (6:Fin 8) 6570187 6698187 := single 100000 48000 56000 1023733 (6:Fin 8) pilot_prime_1023733 (by decide) (by decide) (by decide)
theorem c6_40_40 : Offers 100000 48000 56000 (6:Fin 8) 6696667 6824667 := single 100000 48000 56000 1046053 (6:Fin 8) pilot_prime_1046053 (by decide) (by decide) (by decide)
theorem c6_39_40 : Offers 100000 48000 56000 (6:Fin 8) 6570187 6824667 := join c6_39_39 c6_40_40 (by decide) (by decide) (by decide)
theorem c6_37_40 : Offers 100000 48000 56000 (6:Fin 8) 6315867 6824667 := join c6_37_38 c6_39_40 (by decide) (by decide) (by decide)
theorem c6_41_41 : Offers 100000 48000 56000 (6:Fin 8) 6823963 6951963 := single 100000 48000 56000 1068517 (6:Fin 8) pilot_prime_1068517 (by decide) (by decide) (by decide)
theorem c6_42_42 : Offers 100000 48000 56000 (6:Fin 8) 6949083 7077083 := single 100000 48000 56000 1090597 (6:Fin 8) pilot_prime_1090597 (by decide) (by decide) (by decide)
theorem c6_41_42 : Offers 100000 48000 56000 (6:Fin 8) 6823963 7077083 := join c6_41_41 c6_42_42 (by decide) (by decide) (by decide)
theorem c6_43_43 : Offers 100000 48000 56000 (6:Fin 8) 7076923 7204923 := single 100000 48000 56000 1113157 (6:Fin 8) pilot_prime_1113157 (by decide) (by decide) (by decide)
theorem c6_41_43 : Offers 100000 48000 56000 (6:Fin 8) 6823963 7204923 := join c6_41_42 c6_43_43 (by decide) (by decide) (by decide)
theorem c6_37_43 : Offers 100000 48000 56000 (6:Fin 8) 6315867 7204923 := join c6_37_40 c6_41_43 (by decide) (by decide) (by decide)
theorem c6_29_43 : Offers 100000 48000 56000 (6:Fin 8) 5302667 7204923 := join c6_29_36 c6_37_43 (by decide) (by decide) (by decide)
theorem c6_44_44 : Offers 100000 48000 56000 (6:Fin 8) 7203131 7331131 := single 100000 48000 56000 1135429 (6:Fin 8) pilot_prime_1135429 (by decide) (by decide) (by decide)
theorem c6_45_45 : Offers 100000 48000 56000 (6:Fin 8) 7329611 7457611 := single 100000 48000 56000 1157749 (6:Fin 8) pilot_prime_1157749 (by decide) (by decide) (by decide)
theorem c6_44_45 : Offers 100000 48000 56000 (6:Fin 8) 7203131 7457611 := join c6_44_44 c6_45_45 (by decide) (by decide) (by decide)
theorem c6_46_46 : Offers 100000 48000 56000 (6:Fin 8) 7456363 7584363 := single 100000 48000 56000 1180117 (6:Fin 8) pilot_prime_1180117 (by decide) (by decide) (by decide)
theorem c6_47_47 : Offers 100000 48000 56000 (6:Fin 8) 7583931 7711931 := single 100000 48000 56000 1202629 (6:Fin 8) pilot_prime_1202629 (by decide) (by decide) (by decide)
theorem c6_46_47 : Offers 100000 48000 56000 (6:Fin 8) 7456363 7711931 := join c6_46_46 c6_47_47 (by decide) (by decide) (by decide)
theorem c6_44_47 : Offers 100000 48000 56000 (6:Fin 8) 7203131 7711931 := join c6_44_45 c6_46_47 (by decide) (by decide) (by decide)
theorem c6_48_48 : Offers 100000 48000 56000 (6:Fin 8) 7711227 7839227 := single 100000 48000 56000 1225093 (6:Fin 8) pilot_prime_1225093 (by decide) (by decide) (by decide)
theorem c6_49_49 : Offers 100000 48000 56000 (6:Fin 8) 7838523 7966523 := single 100000 48000 56000 1247557 (6:Fin 8) pilot_prime_1247557 (by decide) (by decide) (by decide)
theorem c6_48_49 : Offers 100000 48000 56000 (6:Fin 8) 7711227 7966523 := join c6_48_48 c6_49_49 (by decide) (by decide) (by decide)
theorem c6_50_50 : Offers 100000 48000 56000 (6:Fin 8) 7964187 8092187 := single 100000 48000 56000 1269733 (6:Fin 8) pilot_prime_1269733 (by decide) (by decide) (by decide)
theorem c6_48_50 : Offers 100000 48000 56000 (6:Fin 8) 7711227 8092187 := join c6_48_49 c6_50_50 (by decide) (by decide) (by decide)
theorem c6_44_50 : Offers 100000 48000 56000 (6:Fin 8) 7203131 8092187 := join c6_44_47 c6_48_50 (by decide) (by decide) (by decide)
theorem c6_51_51 : Offers 100000 48000 56000 (6:Fin 8) 8092027 8220027 := single 100000 48000 56000 1292293 (6:Fin 8) pilot_prime_1292293 (by decide) (by decide) (by decide)
theorem c6_52_52 : Offers 100000 48000 56000 (6:Fin 8) 8219867 8347867 := single 100000 48000 56000 1314853 (6:Fin 8) pilot_prime_1314853 (by decide) (by decide) (by decide)
theorem c6_51_52 : Offers 100000 48000 56000 (6:Fin 8) 8092027 8347867 := join c6_51_51 c6_52_52 (by decide) (by decide) (by decide)
theorem c6_53_53 : Offers 100000 48000 56000 (6:Fin 8) 8347163 8475163 := single 100000 48000 56000 1337317 (6:Fin 8) pilot_prime_1337317 (by decide) (by decide) (by decide)
theorem c6_54_54 : Offers 100000 48000 56000 (6:Fin 8) 8474187 8602187 := single 100000 48000 56000 1359733 (6:Fin 8) pilot_prime_1359733 (by decide) (by decide) (by decide)
theorem c6_53_54 : Offers 100000 48000 56000 (6:Fin 8) 8347163 8602187 := join c6_53_53 c6_54_54 (by decide) (by decide) (by decide)
theorem c6_51_54 : Offers 100000 48000 56000 (6:Fin 8) 8092027 8602187 := join c6_51_52 c6_53_54 (by decide) (by decide) (by decide)
theorem c6_55_55 : Offers 100000 48000 56000 (6:Fin 8) 8598219 8726219 := single 100000 48000 56000 1381621 (6:Fin 8) pilot_prime_1381621 (by decide) (by decide) (by decide)
theorem c6_56_56 : Offers 100000 48000 56000 (6:Fin 8) 8726059 8854059 := single 100000 48000 56000 1404181 (6:Fin 8) pilot_prime_1404181 (by decide) (by decide) (by decide)
theorem c6_55_56 : Offers 100000 48000 56000 (6:Fin 8) 8598219 8854059 := join c6_55_55 c6_56_56 (by decide) (by decide) (by decide)
theorem c6_57_57 : Offers 100000 48000 56000 (6:Fin 8) 8853899 8981899 := single 100000 48000 56000 1426741 (6:Fin 8) pilot_prime_1426741 (by decide) (by decide) (by decide)
theorem c6_55_57 : Offers 100000 48000 56000 (6:Fin 8) 8598219 8981899 := join c6_55_56 c6_57_57 (by decide) (by decide) (by decide)
theorem c6_51_57 : Offers 100000 48000 56000 (6:Fin 8) 8092027 8981899 := join c6_51_54 c6_55_57 (by decide) (by decide) (by decide)
theorem c6_44_57 : Offers 100000 48000 56000 (6:Fin 8) 7203131 8981899 := join c6_44_50 c6_51_57 (by decide) (by decide) (by decide)
theorem c6_29_57 : Offers 100000 48000 56000 (6:Fin 8) 5302667 8981899 := join c6_29_43 c6_44_57 (by decide) (by decide) (by decide)
theorem c6_0_57 : Offers 100000 48000 56000 (6:Fin 8) 1621147 8981899 := join c6_0_28 c6_29_57 (by decide) (by decide) (by decide)
theorem c6_58_58 : Offers 100000 48000 56000 (6:Fin 8) 8980379 9108379 := single 100000 48000 56000 1449061 (6:Fin 8) pilot_prime_1449061 (by decide) (by decide) (by decide)
theorem c6_59_59 : Offers 100000 48000 56000 (6:Fin 8) 9108219 9236219 := single 100000 48000 56000 1471621 (6:Fin 8) pilot_prime_1471621 (by decide) (by decide) (by decide)
theorem c6_58_59 : Offers 100000 48000 56000 (6:Fin 8) 8980379 9236219 := join c6_58_58 c6_59_59 (by decide) (by decide) (by decide)
theorem c6_60_60 : Offers 100000 48000 56000 (6:Fin 8) 9235787 9363787 := single 100000 48000 56000 1494133 (6:Fin 8) pilot_prime_1494133 (by decide) (by decide) (by decide)
theorem c6_61_61 : Offers 100000 48000 56000 (6:Fin 8) 9363627 9491627 := single 100000 48000 56000 1516693 (6:Fin 8) pilot_prime_1516693 (by decide) (by decide) (by decide)
theorem c6_60_61 : Offers 100000 48000 56000 (6:Fin 8) 9235787 9491627 := join c6_60_60 c6_61_61 (by decide) (by decide) (by decide)
theorem c6_58_61 : Offers 100000 48000 56000 (6:Fin 8) 8980379 9491627 := join c6_58_59 c6_60_61 (by decide) (by decide) (by decide)
theorem c6_62_62 : Offers 100000 48000 56000 (6:Fin 8) 9491467 9619467 := single 100000 48000 56000 1539253 (6:Fin 8) pilot_prime_1539253 (by decide) (by decide) (by decide)
theorem c6_63_63 : Offers 100000 48000 56000 (6:Fin 8) 9617131 9745131 := single 100000 48000 56000 1561429 (6:Fin 8) pilot_prime_1561429 (by decide) (by decide) (by decide)
theorem c6_62_63 : Offers 100000 48000 56000 (6:Fin 8) 9491467 9745131 := join c6_62_62 c6_63_63 (by decide) (by decide) (by decide)
theorem c6_64_64 : Offers 100000 48000 56000 (6:Fin 8) 9743611 9871611 := single 100000 48000 56000 1583749 (6:Fin 8) pilot_prime_1583749 (by decide) (by decide) (by decide)
theorem c6_65_65 : Offers 100000 48000 56000 (6:Fin 8) 9871451 9999451 := single 100000 48000 56000 1606309 (6:Fin 8) pilot_prime_1606309 (by decide) (by decide) (by decide)
theorem c6_64_65 : Offers 100000 48000 56000 (6:Fin 8) 9743611 9999451 := join c6_64_64 c6_65_65 (by decide) (by decide) (by decide)
theorem c6_62_65 : Offers 100000 48000 56000 (6:Fin 8) 9491467 9999451 := join c6_62_63 c6_64_65 (by decide) (by decide) (by decide)
theorem c6_58_65 : Offers 100000 48000 56000 (6:Fin 8) 8980379 9999451 := join c6_58_61 c6_62_65 (by decide) (by decide) (by decide)
theorem c6_66_66 : Offers 100000 48000 56000 (6:Fin 8) 9998747 10126747 := single 100000 48000 56000 1628773 (6:Fin 8) pilot_prime_1628773 (by decide) (by decide) (by decide)
theorem c6_67_67 : Offers 100000 48000 56000 (6:Fin 8) 10125227 10253227 := single 100000 48000 56000 1651093 (6:Fin 8) pilot_prime_1651093 (by decide) (by decide) (by decide)
theorem c6_66_67 : Offers 100000 48000 56000 (6:Fin 8) 9998747 10253227 := join c6_66_66 c6_67_67 (by decide) (by decide) (by decide)
theorem c6_68_68 : Offers 100000 48000 56000 (6:Fin 8) 10252251 10380251 := single 100000 48000 56000 1673509 (6:Fin 8) pilot_prime_1673509 (by decide) (by decide) (by decide)
theorem c6_69_69 : Offers 100000 48000 56000 (6:Fin 8) 10380091 10508091 := single 100000 48000 56000 1696069 (6:Fin 8) pilot_prime_1696069 (by decide) (by decide) (by decide)
theorem c6_68_69 : Offers 100000 48000 56000 (6:Fin 8) 10252251 10508091 := join c6_68_68 c6_69_69 (by decide) (by decide) (by decide)
theorem c6_66_69 : Offers 100000 48000 56000 (6:Fin 8) 9998747 10508091 := join c6_66_67 c6_68_69 (by decide) (by decide) (by decide)
theorem c6_70_70 : Offers 100000 48000 56000 (6:Fin 8) 10506571 10634571 := single 100000 48000 56000 1718389 (6:Fin 8) pilot_prime_1718389 (by decide) (by decide) (by decide)
theorem c6_71_71 : Offers 100000 48000 56000 (6:Fin 8) 10633867 10761867 := single 100000 48000 56000 1740853 (6:Fin 8) pilot_prime_1740853 (by decide) (by decide) (by decide)
theorem c6_70_71 : Offers 100000 48000 56000 (6:Fin 8) 10506571 10761867 := join c6_70_70 c6_71_71 (by decide) (by decide) (by decide)
theorem c6_72_72 : Offers 100000 48000 56000 (6:Fin 8) 10761707 10889707 := single 100000 48000 56000 1763413 (6:Fin 8) pilot_prime_1763413 (by decide) (by decide) (by decide)
theorem c6_70_72 : Offers 100000 48000 56000 (6:Fin 8) 10506571 10889707 := join c6_70_71 c6_72_72 (by decide) (by decide) (by decide)
theorem c6_66_72 : Offers 100000 48000 56000 (6:Fin 8) 9998747 10889707 := join c6_66_69 c6_70_72 (by decide) (by decide) (by decide)
theorem c6_58_72 : Offers 100000 48000 56000 (6:Fin 8) 8980379 10889707 := join c6_58_65 c6_66_72 (by decide) (by decide) (by decide)
theorem c6_73_73 : Offers 100000 48000 56000 (6:Fin 8) 10887099 11015099 := single 100000 48000 56000 1785541 (6:Fin 8) pilot_prime_1785541 (by decide) (by decide) (by decide)
theorem c6_74_74 : Offers 100000 48000 56000 (6:Fin 8) 11014123 11142123 := single 100000 48000 56000 1807957 (6:Fin 8) pilot_prime_1807957 (by decide) (by decide) (by decide)
theorem c6_73_74 : Offers 100000 48000 56000 (6:Fin 8) 10887099 11142123 := join c6_73_73 c6_74_74 (by decide) (by decide) (by decide)
theorem c6_75_75 : Offers 100000 48000 56000 (6:Fin 8) 11141691 11269691 := single 100000 48000 56000 1830469 (6:Fin 8) pilot_prime_1830469 (by decide) (by decide) (by decide)
theorem c6_76_76 : Offers 100000 48000 56000 (6:Fin 8) 11268171 11396171 := single 100000 48000 56000 1852789 (6:Fin 8) pilot_prime_1852789 (by decide) (by decide) (by decide)
theorem c6_75_76 : Offers 100000 48000 56000 (6:Fin 8) 11141691 11396171 := join c6_75_75 c6_76_76 (by decide) (by decide) (by decide)
theorem c6_73_76 : Offers 100000 48000 56000 (6:Fin 8) 10887099 11396171 := join c6_73_74 c6_75_76 (by decide) (by decide) (by decide)
theorem c6_77_77 : Offers 100000 48000 56000 (6:Fin 8) 11394651 11522651 := single 100000 48000 56000 1875109 (6:Fin 8) pilot_prime_1875109 (by decide) (by decide) (by decide)
theorem c6_78_78 : Offers 100000 48000 56000 (6:Fin 8) 11522491 11650491 := single 100000 48000 56000 1897669 (6:Fin 8) pilot_prime_1897669 (by decide) (by decide) (by decide)
theorem c6_77_78 : Offers 100000 48000 56000 (6:Fin 8) 11394651 11650491 := join c6_77_77 c6_78_78 (by decide) (by decide) (by decide)
theorem c6_79_79 : Offers 100000 48000 56000 (6:Fin 8) 11646251 11774251 := single 100000 48000 56000 1919509 (6:Fin 8) pilot_prime_1919509 (by decide) (by decide) (by decide)
theorem c6_77_79 : Offers 100000 48000 56000 (6:Fin 8) 11394651 11774251 := join c6_77_78 c6_79_79 (by decide) (by decide) (by decide)
theorem c6_73_79 : Offers 100000 48000 56000 (6:Fin 8) 10887099 11774251 := join c6_73_76 c6_77_79 (by decide) (by decide) (by decide)
theorem c6_80_80 : Offers 100000 48000 56000 (6:Fin 8) 11773819 11901819 := single 100000 48000 56000 1942021 (6:Fin 8) pilot_prime_1942021 (by decide) (by decide) (by decide)
theorem c6_81_81 : Offers 100000 48000 56000 (6:Fin 8) 11900843 12028843 := single 100000 48000 56000 1964437 (6:Fin 8) pilot_prime_1964437 (by decide) (by decide) (by decide)
theorem c6_80_81 : Offers 100000 48000 56000 (6:Fin 8) 11773819 12028843 := join c6_80_80 c6_81_81 (by decide) (by decide) (by decide)
theorem c6_82_82 : Offers 100000 48000 56000 (6:Fin 8) 12028683 12156683 := single 100000 48000 56000 1986997 (6:Fin 8) pilot_prime_1986997 (by decide) (by decide) (by decide)
theorem c6_83_83 : Offers 100000 48000 56000 (6:Fin 8) 12156251 12284251 := single 100000 48000 56000 2009509 (6:Fin 8) pilot_prime_2009509 (by decide) (by decide) (by decide)
theorem c6_82_83 : Offers 100000 48000 56000 (6:Fin 8) 12028683 12284251 := join c6_82_82 c6_83_83 (by decide) (by decide) (by decide)
theorem c6_80_83 : Offers 100000 48000 56000 (6:Fin 8) 11773819 12284251 := join c6_80_81 c6_82_83 (by decide) (by decide) (by decide)
theorem c6_84_84 : Offers 100000 48000 56000 (6:Fin 8) 12283819 12411819 := single 100000 48000 56000 2032021 (6:Fin 8) pilot_prime_2032021 (by decide) (by decide) (by decide)
theorem c6_85_85 : Offers 100000 48000 56000 (6:Fin 8) 12411659 12539659 := single 100000 48000 56000 2054581 (6:Fin 8) pilot_prime_2054581 (by decide) (by decide) (by decide)
theorem c6_84_85 : Offers 100000 48000 56000 (6:Fin 8) 12283819 12539659 := join c6_84_84 c6_85_85 (by decide) (by decide) (by decide)
theorem c6_86_86 : Offers 100000 48000 56000 (6:Fin 8) 12538139 12666139 := single 100000 48000 56000 2076901 (6:Fin 8) pilot_prime_2076901 (by decide) (by decide) (by decide)
theorem c6_84_86 : Offers 100000 48000 56000 (6:Fin 8) 12283819 12666139 := join c6_84_85 c6_86_86 (by decide) (by decide) (by decide)
theorem c6_80_86 : Offers 100000 48000 56000 (6:Fin 8) 11773819 12666139 := join c6_80_83 c6_84_86 (by decide) (by decide) (by decide)
theorem c6_73_86 : Offers 100000 48000 56000 (6:Fin 8) 10887099 12666139 := join c6_73_79 c6_80_86 (by decide) (by decide) (by decide)
theorem c6_58_86 : Offers 100000 48000 56000 (6:Fin 8) 8980379 12666139 := join c6_58_72 c6_73_86 (by decide) (by decide) (by decide)
theorem c6_87_87 : Offers 100000 48000 56000 (6:Fin 8) 12664619 12792619 := single 100000 48000 56000 2099221 (6:Fin 8) pilot_prime_2099221 (by decide) (by decide) (by decide)
theorem c6_88_88 : Offers 100000 48000 56000 (6:Fin 8) 12792459 12920459 := single 100000 48000 56000 2121781 (6:Fin 8) pilot_prime_2121781 (by decide) (by decide) (by decide)
theorem c6_87_88 : Offers 100000 48000 56000 (6:Fin 8) 12664619 12920459 := join c6_87_87 c6_88_88 (by decide) (by decide) (by decide)
theorem c6_89_89 : Offers 100000 48000 56000 (6:Fin 8) 12918123 13046123 := single 100000 48000 56000 2143957 (6:Fin 8) pilot_prime_2143957 (by decide) (by decide) (by decide)
theorem c6_90_90 : Offers 100000 48000 56000 (6:Fin 8) 13042699 13170699 := single 100000 48000 56000 2165941 (6:Fin 8) pilot_prime_2165941 (by decide) (by decide) (by decide)
theorem c6_89_90 : Offers 100000 48000 56000 (6:Fin 8) 12918123 13170699 := join c6_89_89 c6_90_90 (by decide) (by decide) (by decide)
theorem c6_87_90 : Offers 100000 48000 56000 (6:Fin 8) 12664619 13170699 := join c6_87_88 c6_89_90 (by decide) (by decide) (by decide)
theorem c6_91_91 : Offers 100000 48000 56000 (6:Fin 8) 13169451 13297451 := single 100000 48000 56000 2188309 (6:Fin 8) pilot_prime_2188309 (by decide) (by decide) (by decide)
theorem c6_92_92 : Offers 100000 48000 56000 (6:Fin 8) 13296747 13424747 := single 100000 48000 56000 2210773 (6:Fin 8) pilot_prime_2210773 (by decide) (by decide) (by decide)
theorem c6_91_92 : Offers 100000 48000 56000 (6:Fin 8) 13169451 13424747 := join c6_91_91 c6_92_92 (by decide) (by decide) (by decide)
theorem c6_93_93 : Offers 100000 48000 56000 (6:Fin 8) 13420507 13548507 := single 100000 48000 56000 2232613 (6:Fin 8) pilot_prime_2232613 (by decide) (by decide) (by decide)
theorem c6_91_93 : Offers 100000 48000 56000 (6:Fin 8) 13169451 13548507 := join c6_91_92 c6_93_93 (by decide) (by decide) (by decide)
theorem c6_87_93 : Offers 100000 48000 56000 (6:Fin 8) 12664619 13548507 := join c6_87_90 c6_91_93 (by decide) (by decide) (by decide)
theorem c6_94_94 : Offers 100000 48000 56000 (6:Fin 8) 13546987 13674987 := single 100000 48000 56000 2254933 (6:Fin 8) pilot_prime_2254933 (by decide) (by decide) (by decide)
theorem c6_95_95 : Offers 100000 48000 56000 (6:Fin 8) 13674827 13802827 := single 100000 48000 56000 2277493 (6:Fin 8) pilot_prime_2277493 (by decide) (by decide) (by decide)
theorem c6_94_95 : Offers 100000 48000 56000 (6:Fin 8) 13546987 13802827 := join c6_94_94 c6_95_95 (by decide) (by decide) (by decide)
theorem c6_96_96 : Offers 100000 48000 56000 (6:Fin 8) 13797771 13925771 := single 100000 48000 56000 2299189 (6:Fin 8) pilot_prime_2299189 (by decide) (by decide) (by decide)
theorem c6_97_97 : Offers 100000 48000 56000 (6:Fin 8) 13925611 14053611 := single 100000 48000 56000 2321749 (6:Fin 8) pilot_prime_2321749 (by decide) (by decide) (by decide)
theorem c6_96_97 : Offers 100000 48000 56000 (6:Fin 8) 13797771 14053611 := join c6_96_96 c6_97_97 (by decide) (by decide) (by decide)
theorem c6_94_97 : Offers 100000 48000 56000 (6:Fin 8) 13546987 14053611 := join c6_94_95 c6_96_97 (by decide) (by decide) (by decide)
theorem c6_98_98 : Offers 100000 48000 56000 (6:Fin 8) 14053179 14181179 := single 100000 48000 56000 2344261 (6:Fin 8) pilot_prime_2344261 (by decide) (by decide) (by decide)
theorem c6_99_99 : Offers 100000 48000 56000 (6:Fin 8) 14179931 14307931 := single 100000 48000 56000 2366629 (6:Fin 8) pilot_prime_2366629 (by decide) (by decide) (by decide)
theorem c6_98_99 : Offers 100000 48000 56000 (6:Fin 8) 14053179 14307931 := join c6_98_98 c6_99_99 (by decide) (by decide) (by decide)
theorem c6_100_100 : Offers 100000 48000 56000 (6:Fin 8) 14307499 14435499 := single 100000 48000 56000 2389141 (6:Fin 8) pilot_prime_2389141 (by decide) (by decide) (by decide)
theorem c6_98_100 : Offers 100000 48000 56000 (6:Fin 8) 14053179 14435499 := join c6_98_99 c6_100_100 (by decide) (by decide) (by decide)
theorem c6_94_100 : Offers 100000 48000 56000 (6:Fin 8) 13546987 14435499 := join c6_94_97 c6_98_100 (by decide) (by decide) (by decide)
theorem c6_87_100 : Offers 100000 48000 56000 (6:Fin 8) 12664619 14435499 := join c6_87_93 c6_94_100 (by decide) (by decide) (by decide)
theorem c6_101_101 : Offers 100000 48000 56000 (6:Fin 8) 14433707 14561707 := single 100000 48000 56000 2411413 (6:Fin 8) pilot_prime_2411413 (by decide) (by decide) (by decide)
theorem c6_102_102 : Offers 100000 48000 56000 (6:Fin 8) 14560731 14688731 := single 100000 48000 56000 2433829 (6:Fin 8) pilot_prime_2433829 (by decide) (by decide) (by decide)
theorem c6_101_102 : Offers 100000 48000 56000 (6:Fin 8) 14433707 14688731 := join c6_101_101 c6_102_102 (by decide) (by decide) (by decide)
theorem c6_103_103 : Offers 100000 48000 56000 (6:Fin 8) 14688299 14816299 := single 100000 48000 56000 2456341 (6:Fin 8) pilot_prime_2456341 (by decide) (by decide) (by decide)
theorem c6_104_104 : Offers 100000 48000 56000 (6:Fin 8) 14815051 14943051 := single 100000 48000 56000 2478709 (6:Fin 8) pilot_prime_2478709 (by decide) (by decide) (by decide)
theorem c6_103_104 : Offers 100000 48000 56000 (6:Fin 8) 14688299 14943051 := join c6_103_103 c6_104_104 (by decide) (by decide) (by decide)
theorem c6_101_104 : Offers 100000 48000 56000 (6:Fin 8) 14433707 14943051 := join c6_101_102 c6_103_104 (by decide) (by decide) (by decide)
theorem c6_105_105 : Offers 100000 48000 56000 (6:Fin 8) 14942891 15070891 := single 100000 48000 56000 2501269 (6:Fin 8) pilot_prime_2501269 (by decide) (by decide) (by decide)
theorem c6_106_106 : Offers 100000 48000 56000 (6:Fin 8) 15069371 15197371 := single 100000 48000 56000 2523589 (6:Fin 8) pilot_prime_2523589 (by decide) (by decide) (by decide)
theorem c6_105_106 : Offers 100000 48000 56000 (6:Fin 8) 14942891 15197371 := join c6_105_105 c6_106_106 (by decide) (by decide) (by decide)
theorem c6_107_107 : Offers 100000 48000 56000 (6:Fin 8) 15197211 15325211 := single 100000 48000 56000 2546149 (6:Fin 8) pilot_prime_2546149 (by decide) (by decide) (by decide)
theorem c6_105_107 : Offers 100000 48000 56000 (6:Fin 8) 14942891 15325211 := join c6_105_106 c6_107_107 (by decide) (by decide) (by decide)
theorem c6_101_107 : Offers 100000 48000 56000 (6:Fin 8) 14433707 15325211 := join c6_101_104 c6_105_107 (by decide) (by decide) (by decide)
theorem c6_108_108 : Offers 100000 48000 56000 (6:Fin 8) 15323691 15451691 := single 100000 48000 56000 2568469 (6:Fin 8) pilot_prime_2568469 (by decide) (by decide) (by decide)
theorem c6_109_109 : Offers 100000 48000 56000 (6:Fin 8) 15450443 15578443 := single 100000 48000 56000 2590837 (6:Fin 8) pilot_prime_2590837 (by decide) (by decide) (by decide)
theorem c6_108_109 : Offers 100000 48000 56000 (6:Fin 8) 15323691 15578443 := join c6_108_108 c6_109_109 (by decide) (by decide) (by decide)
theorem c6_110_110 : Offers 100000 48000 56000 (6:Fin 8) 15578283 15706283 := single 100000 48000 56000 2613397 (6:Fin 8) pilot_prime_2613397 (by decide) (by decide) (by decide)
theorem c6_111_111 : Offers 100000 48000 56000 (6:Fin 8) 15705851 15833851 := single 100000 48000 56000 2635909 (6:Fin 8) pilot_prime_2635909 (by decide) (by decide) (by decide)
theorem c6_110_111 : Offers 100000 48000 56000 (6:Fin 8) 15578283 15833851 := join c6_110_110 c6_111_111 (by decide) (by decide) (by decide)
theorem c6_108_111 : Offers 100000 48000 56000 (6:Fin 8) 15323691 15833851 := join c6_108_109 c6_110_111 (by decide) (by decide) (by decide)
theorem c6_112_112 : Offers 100000 48000 56000 (6:Fin 8) 15833147 15961147 := single 100000 48000 56000 2658373 (6:Fin 8) pilot_prime_2658373 (by decide) (by decide) (by decide)
theorem c6_113_113 : Offers 100000 48000 56000 (6:Fin 8) 15960443 16088443 := single 100000 48000 56000 2680837 (6:Fin 8) pilot_prime_2680837 (by decide) (by decide) (by decide)
theorem c6_112_113 : Offers 100000 48000 56000 (6:Fin 8) 15833147 16088443 := join c6_112_112 c6_113_113 (by decide) (by decide) (by decide)
theorem c6_114_114 : Offers 100000 48000 56000 (6:Fin 8) 16086107 16214107 := single 100000 48000 56000 2703013 (6:Fin 8) pilot_prime_2703013 (by decide) (by decide) (by decide)
theorem c6_112_114 : Offers 100000 48000 56000 (6:Fin 8) 15833147 16214107 := join c6_112_113 c6_114_114 (by decide) (by decide) (by decide)
theorem c6_108_114 : Offers 100000 48000 56000 (6:Fin 8) 15323691 16214107 := join c6_108_111 c6_112_114 (by decide) (by decide) (by decide)
theorem c6_101_114 : Offers 100000 48000 56000 (6:Fin 8) 14433707 16214107 := join c6_101_107 c6_108_114 (by decide) (by decide) (by decide)
theorem c6_87_114 : Offers 100000 48000 56000 (6:Fin 8) 12664619 16214107 := join c6_87_100 c6_101_114 (by decide) (by decide) (by decide)
theorem c6_58_114 : Offers 100000 48000 56000 (6:Fin 8) 8980379 16214107 := join c6_58_86 c6_87_114 (by decide) (by decide) (by decide)
theorem c6_0_114 : Offers 100000 48000 56000 (6:Fin 8) 1621147 16214107 := join c6_0_57 c6_58_114 (by decide) (by decide) (by decide)
theorem pilot_prime_150091 : Nat.Prime 150091 := prime_cert%
  [small {2; 3; 5; 41; 61},
   pock (5003, 2, 2 * 41 * 61),
   pock (150091, 10, 2 * 3 * 5 * 5003)]

theorem pilot_prime_172603 : Nat.Prime 172603 := prime_cert%
  [small {2; 3; 43; 223},
   pock (172603, 3, 2 * 3 ^ 2 * 43 * 223)]

theorem pilot_prime_195163 : Nat.Prime 195163 := prime_cert%
  [small {2; 3; 11; 2957},
   pock (195163, 2, 2 * 3 * 11 * 2957)]

theorem pilot_prime_217579 : Nat.Prime 217579 := prime_cert%
  [small {2; 3; 5; 7; 37},
   pock (18131, 7, 2 * 5 * 7 ^ 2 * 37),
   pock (36263, 5, 2 * 18131),
   pock (217579, 3, 2 * 3 * 36263)]

theorem pilot_prime_240139 : Nat.Prime 240139 := prime_cert%
  [small {2; 3; 13; 19},
   pock (4447, 3, 2 * 3 ^ 2 * 13 * 19),
   pock (240139, 2, 2 * 3 ^ 3 * 4447)]

theorem pilot_prime_262651 : Nat.Prime 262651 := prime_cert%
  [small {2; 3; 5; 17; 103},
   pock (262651, 2, 2 * 3 * 5 ^ 2 * 17 * 103)]

theorem pilot_prime_284731 : Nat.Prime 284731 := prime_cert%
  [small {2; 3; 5; 13; 73},
   pock (9491, 2, 2 * 5 * 13 * 73),
   pock (284731, 10, 2 * 3 * 5 * 9491)]

theorem pilot_prime_307243 : Nat.Prime 307243 := prime_cert%
  [small {2; 3; 13; 101},
   pock (307243, 2, 2 * 3 ^ 2 * 13 ^ 2 * 101)]

theorem pilot_prime_329803 : Nat.Prime 329803 := prime_cert%
  [small {2; 3; 11; 19; 263},
   pock (329803, 2, 2 * 3 * 11 * 19 * 263)]

theorem pilot_prime_352267 : Nat.Prime 352267 := prime_cert%
  [small {2; 3; 5; 19; 103},
   pock (58711, 6, 2 * 3 * 5 * 19 * 103),
   pock (352267, 11, 2 * 3 * 58711)]

theorem pilot_prime_374683 : Nat.Prime 374683 := prime_cert%
  [small {2; 3; 7; 11; 811},
   pock (374683, 2, 2 * 3 * 7 * 11 * 811)]

theorem pilot_prime_397099 : Nat.Prime 397099 := prime_cert%
  [small {2; 3; 13; 1697},
   pock (397099, 3, 2 * 3 ^ 2 * 13 * 1697)]

theorem pilot_prime_419563 : Nat.Prime 419563 := prime_cert%
  [small {2; 3; 11; 13; 163},
   pock (419563, 2, 2 * 3 ^ 2 * 11 * 13 * 163)]

theorem pilot_prime_442027 : Nat.Prime 442027 := prime_cert%
  [small {2; 3; 13; 1889},
   pock (442027, 2, 2 * 3 ^ 2 * 13 * 1889)]

theorem pilot_prime_464587 : Nat.Prime 464587 := prime_cert%
  [small {2; 3; 5; 29; 89},
   pock (77431, 3, 2 * 3 * 5 * 29 * 89),
   pock (464587, 7, 2 * 3 * 77431)]

theorem pilot_prime_487099 : Nat.Prime 487099 := prime_cert%
  [small {2; 3; 5; 11; 41},
   pock (27061, 2, 2 ^ 2 * 3 * 5 * 11 * 41),
   pock (487099, 2, 2 * 3 ^ 2 * 27061)]

theorem pilot_prime_509659 : Nat.Prime 509659 := prime_cert%
  [small {2; 3; 173; 491},
   pock (509659, 2, 2 * 3 * 173 * 491)]

theorem pilot_prime_532027 : Nat.Prime 532027 := prime_cert%
  [small {2; 3; 11; 2687},
   pock (532027, 2, 2 * 3 ^ 2 * 11 * 2687)]

theorem pilot_prime_554347 : Nat.Prime 554347 := prime_cert%
  [small {2; 3; 13; 23; 103},
   pock (554347, 3, 2 * 3 ^ 2 * 13 * 23 * 103)]

theorem pilot_prime_576523 : Nat.Prime 576523 := prime_cert%
  [small {2; 3; 17; 157},
   pock (32029, 2, 2 ^ 2 * 3 * 17 * 157),
   pock (576523, 2, 2 * 3 ^ 2 * 32029)]

theorem pilot_prime_598987 : Nat.Prime 598987 := prime_cert%
  [small {2; 3; 107; 311},
   pock (598987, 2, 2 * 3 ^ 2 * 107 * 311)]

theorem pilot_prime_621451 : Nat.Prime 621451 := prime_cert%
  [small {2; 3; 5; 1381},
   pock (621451, 10, 2 * 3 ^ 2 * 5 ^ 2 * 1381)]

theorem pilot_prime_643723 : Nat.Prime 643723 := prime_cert%
  [small {2; 3; 5; 17; 631},
   pock (6311, 7, 2 * 5 * 631),
   pock (643723, 2, 2 * 3 * 17 * 6311)]

theorem pilot_prime_666187 : Nat.Prime 666187 := prime_cert%
  [small {2; 3; 5; 37},
   pock (3701, 2, 2 ^ 2 * 5 ^ 2 * 37),
   pock (111031, 15, 2 * 3 * 5 * 3701),
   pock (666187, 2, 2 * 3 * 111031)]

theorem pilot_prime_688747 : Nat.Prime 688747 := prime_cert%
  [small {2; 3; 191; 601},
   pock (688747, 5, 2 * 3 * 191 * 601)]

theorem pilot_prime_711307 : Nat.Prime 711307 := prime_cert%
  [small {2; 3; 43; 919},
   pock (711307, 7, 2 * 3 ^ 2 * 43 * 919)]

theorem pilot_prime_733867 : Nat.Prime 733867 := prime_cert%
  [small {2; 3; 7; 101; 173},
   pock (733867, 2, 2 * 3 * 7 * 101 * 173)]

theorem pilot_prime_756331 : Nat.Prime 756331 := prime_cert%
  [small {2; 3; 5; 17; 1483},
   pock (756331, 3, 2 * 3 * 5 * 17 * 1483)]

theorem pilot_prime_778699 : Nat.Prime 778699 := prime_cert%
  [small {2; 3; 5; 7; 103},
   pock (43261, 2, 2 ^ 2 * 3 * 5 * 7 * 103),
   pock (778699, 3, 2 * 3 ^ 2 * 43261)]

theorem pilot_prime_801019 : Nat.Prime 801019 := prime_cert%
  [small {2; 3; 5; 89},
   pock (44501, 2, 2 ^ 2 * 5 ^ 3 * 89),
   pock (801019, 2, 2 * 3 ^ 2 * 44501)]

theorem pilot_prime_823483 : Nat.Prime 823483 := prime_cert%
  [small {2; 3; 7; 11},
   pock (4159, 3, 2 * 3 ^ 3 * 7 * 11),
   pock (823483, 2, 2 * 3 ^ 2 * 11 * 4159)]

theorem pilot_prime_845659 : Nat.Prime 845659 := prime_cert%
  [small {2; 3; 5; 7; 11; 61},
   pock (4271, 7, 2 * 5 * 7 * 61),
   pock (845659, 2, 2 * 3 ^ 2 * 11 * 4271)]

theorem pilot_prime_868171 : Nat.Prime 868171 := prime_cert%
  [small {2; 3; 5; 43; 673},
   pock (868171, 3, 2 * 3 * 5 * 43 * 673)]

theorem pilot_prime_890683 : Nat.Prime 890683 := prime_cert%
  [small {2; 3; 13; 19; 601},
   pock (890683, 2, 2 * 3 * 13 * 19 * 601)]

theorem pilot_prime_912859 : Nat.Prime 912859 := prime_cert%
  [small {2; 3; 353; 431},
   pock (912859, 2, 2 * 3 * 353 * 431)]

theorem pilot_prime_934939 : Nat.Prime 934939 := prime_cert%
  [small {2; 3; 5; 7; 53},
   pock (51941, 3, 2 ^ 2 * 5 * 7 ^ 2 * 53),
   pock (934939, 2, 2 * 3 ^ 2 * 51941)]

theorem pilot_prime_957499 : Nat.Prime 957499 := prime_cert%
  [small {2; 3; 5; 7; 43; 53},
   pock (3011, 2, 2 * 5 * 7 * 43),
   pock (957499, 2, 2 * 3 * 53 * 3011)]

theorem pilot_prime_979819 : Nat.Prime 979819 := prime_cert%
  [small {2; 3; 7; 41; 569},
   pock (979819, 2, 2 * 3 * 7 * 41 * 569)]

theorem pilot_prime_1002091 : Nat.Prime 1002091 := prime_cert%
  [small {2; 3; 5; 19; 293},
   pock (33403, 3, 2 * 3 * 19 * 293),
   pock (1002091, 3, 2 * 3 * 5 * 33403)]

theorem pilot_prime_1024411 : Nat.Prime 1024411 := prime_cert%
  [small {2; 3; 5; 7; 271},
   pock (34147, 3, 2 * 3 ^ 2 * 7 * 271),
   pock (1024411, 3, 2 * 3 * 5 * 34147)]

theorem pilot_prime_1046827 : Nat.Prime 1046827 := prime_cert%
  [small {2; 3; 11; 17; 311},
   pock (1046827, 3, 2 * 3 ^ 2 * 11 * 17 * 311)]

theorem pilot_prime_1069291 : Nat.Prime 1069291 := prime_cert%
  [small {2; 3; 5; 109},
   pock (1069291, 3, 2 * 3 ^ 2 * 5 * 109 ^ 2)]

theorem pilot_prime_1091659 : Nat.Prime 1091659 := prime_cert%
  [small {2; 3; 5; 11; 827},
   pock (90971, 2, 2 * 5 * 11 * 827),
   pock (181943, 5, 2 * 90971),
   pock (1091659, 2, 2 * 3 * 181943)]

theorem pilot_prime_1113883 : Nat.Prime 1113883 := prime_cert%
  [small {2; 3; 7; 11; 2411},
   pock (1113883, 2, 2 * 3 * 7 * 11 * 2411)]

theorem pilot_prime_1136299 : Nat.Prime 1136299 := prime_cert%
  [small {2; 3; 229; 827},
   pock (1136299, 10, 2 * 3 * 229 * 827)]

theorem pilot_prime_1158523 : Nat.Prime 1158523 := prime_cert%
  [small {2; 3; 293; 659},
   pock (1158523, 7, 2 * 3 * 293 * 659)]

theorem pilot_prime_1180987 : Nat.Prime 1180987 := prime_cert%
  [small {2; 3; 5},
   pock (196831, 3, 2 * 3 ^ 9 * 5),
   pock (1180987, 3, 2 * 3 * 196831)]

theorem pilot_prime_1203211 : Nat.Prime 1203211 := prime_cert%
  [small {2; 3; 5; 29; 461},
   pock (1203211, 2, 2 * 3 ^ 2 * 5 * 29 * 461)]

theorem pilot_prime_1225723 : Nat.Prime 1225723 := prime_cert%
  [small {2; 3; 281; 727},
   pock (1225723, 5, 2 * 3 * 281 * 727)]

theorem pilot_prime_1247947 : Nat.Prime 1247947 := prime_cert%
  [small {2; 3; 7; 43; 691},
   pock (1247947, 2, 2 * 3 * 7 * 43 * 691)]

theorem pilot_prime_1270123 : Nat.Prime 1270123 := prime_cert%
  [small {2; 3; 5; 7},
   pock (30241, 11, 2 ^ 5 * 3 ^ 3 * 5 * 7),
   pock (1270123, 2, 2 * 3 * 7 * 30241)]

theorem pilot_prime_1292587 : Nat.Prime 1292587 := prime_cert%
  [small {2; 3; 211; 1021},
   pock (1292587, 2, 2 * 3 * 211 * 1021)]

theorem pilot_prime_1315003 : Nat.Prime 1315003 := prime_cert%
  [small {2; 3; 13; 23; 733},
   pock (1315003, 12, 2 * 3 * 13 * 23 * 733)]

theorem pilot_prime_1337563 : Nat.Prime 1337563 := prime_cert%
  [small {2; 3; 5; 17; 19; 23},
   pock (3911, 13, 2 * 5 * 17 * 23),
   pock (1337563, 2, 2 * 3 ^ 2 * 19 * 3911)]

theorem pilot_prime_1360027 : Nat.Prime 1360027 := prime_cert%
  [small {2; 3; 13; 1453},
   pock (75557, 2, 2 ^ 2 * 13 * 1453),
   pock (1360027, 2, 2 * 3 ^ 2 * 75557)]

theorem pilot_prime_1382107 : Nat.Prime 1382107 := prime_cert%
  [small {2; 3; 11; 43; 487},
   pock (1382107, 2, 2 * 3 * 11 * 43 * 487)]

theorem pilot_prime_1404427 : Nat.Prime 1404427 := prime_cert%
  [small {2; 3; 23; 53},
   pock (10177, 7, 2 ^ 6 * 3 * 53),
   pock (1404427, 13, 2 * 3 * 23 * 10177)]

theorem pilot_prime_1426987 : Nat.Prime 1426987 := prime_cert%
  [small {2; 3; 11; 1201},
   pock (7207, 3, 2 * 3 * 1201),
   pock (1426987, 2, 2 * 3 ^ 2 * 11 * 7207)]

theorem pilot_prime_1449307 : Nat.Prime 1449307 := prime_cert%
  [small {2; 3; 7; 71},
   pock (26839, 3, 2 * 3 ^ 3 * 7 * 71),
   pock (1449307, 14, 2 * 3 ^ 3 * 26839)]

theorem pilot_prime_1471867 : Nat.Prime 1471867 := prime_cert%
  [small {2; 3; 11; 29; 769},
   pock (1471867, 2, 2 * 3 * 11 * 29 * 769)]

theorem pilot_prime_1494187 : Nat.Prime 1494187 := prime_cert%
  [small {2; 3; 131; 1901},
   pock (1494187, 3, 2 * 3 * 131 * 1901)]

theorem pilot_prime_1516651 : Nat.Prime 1516651 := prime_cert%
  [small {2; 3; 5; 337},
   pock (10111, 12, 2 * 3 * 5 * 337),
   pock (1516651, 3, 2 * 3 * 5 ^ 2 * 10111)]

theorem pilot_prime_1539211 : Nat.Prime 1539211 := prime_cert%
  [small {2; 3; 5; 17; 503},
   pock (51307, 5, 2 * 3 * 17 * 503),
   pock (1539211, 3, 2 * 3 * 5 * 51307)]

theorem pilot_prime_1561579 : Nat.Prime 1561579 := prime_cert%
  [small {2; 3; 19; 761},
   pock (260263, 3, 2 * 3 ^ 2 * 19 * 761),
   pock (1561579, 3, 2 * 3 * 260263)]

theorem pilot_prime_1584139 : Nat.Prime 1584139 := prime_cert%
  [small {2; 3; 5; 53; 83},
   pock (3181, 7, 2 ^ 2 * 3 * 5 * 53),
   pock (1584139, 3, 2 * 3 * 83 * 3181)]

theorem pilot_prime_1606603 : Nat.Prime 1606603 := prime_cert%
  [small {2; 3; 17; 19; 829},
   pock (1606603, 3, 2 * 3 * 17 * 19 * 829)]

theorem pilot_prime_1629163 : Nat.Prime 1629163 := prime_cert%
  [small {2; 3; 5; 13; 29},
   pock (3121, 7, 2 ^ 4 * 3 * 5 * 13),
   pock (1629163, 3, 2 * 3 ^ 2 * 29 * 3121)]

theorem pilot_prime_1651723 : Nat.Prime 1651723 := prime_cert%
  [small {2; 3; 11; 17; 23},
   pock (11969, 3, 2 ^ 6 * 11 * 17),
   pock (1651723, 2, 2 * 3 * 23 * 11969)]

theorem pilot_prime_1673563 : Nat.Prime 1673563 := prime_cert%
  [small {2; 3; 11; 2113},
   pock (25357, 2, 2 ^ 2 * 3 * 2113),
   pock (1673563, 3, 2 * 3 * 11 * 25357)]

theorem pilot_prime_1696027 : Nat.Prime 1696027 := prime_cert%
  [small {2; 3; 5; 23; 1229},
   pock (282671, 11, 2 * 5 * 23 * 1229),
   pock (1696027, 2, 2 * 3 * 282671)]

theorem pilot_prime_1718251 : Nat.Prime 1718251 := prime_cert%
  [small {2; 3; 5; 29; 79},
   pock (1718251, 3, 2 * 3 * 5 ^ 3 * 29 * 79)]

theorem pilot_prime_1740811 : Nat.Prime 1740811 := prime_cert%
  [small {2; 3; 5; 19; 509},
   pock (58027, 2, 2 * 3 * 19 * 509),
   pock (1740811, 12, 2 * 3 * 5 * 58027)]

theorem pilot_prime_1763323 : Nat.Prime 1763323 := prime_cert%
  [small {2; 3; 7; 11; 53},
   pock (6679, 7, 2 * 3 ^ 2 * 7 * 53),
   pock (26717, 2, 2 ^ 2 * 6679),
   pock (1763323, 2, 2 * 3 * 11 * 26717)]

theorem pilot_prime_1785691 : Nat.Prime 1785691 := prime_cert%
  [small {2; 3; 5; 31},
   pock (19841, 3, 2 ^ 7 * 5 * 31),
   pock (1785691, 2, 2 * 3 ^ 2 * 5 * 19841)]

theorem pilot_prime_1807963 : Nat.Prime 1807963 := prime_cert%
  [small {2; 3; 13; 1783},
   pock (1807963, 3, 2 * 3 * 13 ^ 2 * 1783)]

theorem pilot_prime_1830523 : Nat.Prime 1830523 := prime_cert%
  [small {2; 3; 71; 179},
   pock (4297, 5, 2 ^ 3 * 3 * 179),
   pock (1830523, 2, 2 * 3 * 71 * 4297)]

theorem pilot_prime_1853083 : Nat.Prime 1853083 := prime_cert%
  [small {2; 3; 7; 11; 191},
   pock (1853083, 2, 2 * 3 ^ 2 * 7 ^ 2 * 11 * 191)]

theorem pilot_prime_1875499 : Nat.Prime 1875499 := prime_cert%
  [small {2; 3; 59; 883},
   pock (312583, 6, 2 * 3 * 59 * 883),
   pock (1875499, 2, 2 * 3 * 312583)]

theorem pilot_prime_1898011 : Nat.Prime 1898011 := prime_cert%
  [small {2; 3; 5; 659},
   pock (21089, 3, 2 ^ 5 * 659),
   pock (1898011, 3, 2 * 3 ^ 2 * 5 * 21089)]

theorem pilot_prime_1920571 : Nat.Prime 1920571 := prime_cert%
  [small {2; 3; 5},
   pock (4001, 3, 2 ^ 5 * 5 ^ 3),
   pock (32009, 3, 2 ^ 3 * 4001),
   pock (64019, 2, 2 * 32009),
   pock (1920571, 2, 2 * 3 * 5 * 64019)]

theorem pilot_prime_1943131 : Nat.Prime 1943131 := prime_cert%
  [small {2; 3; 5; 7; 19; 487},
   pock (1943131, 11, 2 * 3 * 5 * 7 * 19 * 487)]

theorem pilot_prime_1965643 : Nat.Prime 1965643 := prime_cert%
  [small {2; 3; 7; 17; 2753},
   pock (1965643, 2, 2 * 3 * 7 * 17 * 2753)]

theorem pilot_prime_1988011 : Nat.Prime 1988011 := prime_cert%
  [small {2; 3; 5; 37; 199},
   pock (1988011, 2, 2 * 3 ^ 3 * 5 * 37 * 199)]

theorem pilot_prime_2010571 : Nat.Prime 2010571 := prime_cert%
  [small {2; 3; 5; 29; 2311},
   pock (2010571, 2, 2 * 3 * 5 * 29 * 2311)]

theorem pilot_prime_2032939 : Nat.Prime 2032939 := prime_cert%
  [small {2; 3; 47; 89},
   pock (2032939, 2, 2 * 3 ^ 5 * 47 * 89)]

theorem pilot_prime_2055307 : Nat.Prime 2055307 := prime_cert%
  [small {2; 3; 11; 19; 149},
   pock (2055307, 2, 2 * 3 * 11 ^ 2 * 19 * 149)]

theorem pilot_prime_2077771 : Nat.Prime 2077771 := prime_cert%
  [small {2; 3; 5; 7; 17; 97},
   pock (69259, 2, 2 * 3 * 7 * 17 * 97),
   pock (2077771, 3, 2 * 3 * 5 * 69259)]

theorem pilot_prime_2099707 : Nat.Prime 2099707 := prime_cert%
  [small {2; 3; 7; 2083},
   pock (49993, 5, 2 ^ 3 * 3 * 2083),
   pock (2099707, 2, 2 * 3 * 7 * 49993)]

theorem pilot_prime_2122123 : Nat.Prime 2122123 := prime_cert%
  [small {2; 3; 89; 1987},
   pock (353687, 5, 2 * 89 * 1987),
   pock (2122123, 5, 2 * 3 * 353687)]

theorem pilot_prime_2144683 : Nat.Prime 2144683 := prime_cert%
  [small {2; 3; 5; 11; 19},
   pock (6271, 11, 2 * 3 * 5 * 11 * 19),
   pock (2144683, 2, 2 * 3 ^ 2 * 19 * 6271)]

theorem pilot_prime_2167003 : Nat.Prime 2167003 := prime_cert%
  [small {2; 3; 131; 919},
   pock (2167003, 2, 2 * 3 ^ 2 * 131 * 919)]

theorem pilot_prime_2189563 : Nat.Prime 2189563 := prime_cert%
  [small {2; 3; 7; 17; 73},
   pock (4999, 3, 2 * 3 * 7 ^ 2 * 17),
   pock (2189563, 2, 2 * 3 * 73 * 4999)]

theorem pilot_prime_2212123 : Nat.Prime 2212123 := prime_cert%
  [small {2; 3; 11; 277},
   pock (2212123, 2, 2 * 3 * 11 ^ 3 * 277)]

theorem pilot_prime_2234587 : Nat.Prime 2234587 := prime_cert%
  [small {2; 3; 53; 1171},
   pock (7027, 2, 2 * 3 * 1171),
   pock (2234587, 2, 2 * 3 * 53 * 7027)]

theorem pilot_prime_2257051 : Nat.Prime 2257051 := prime_cert%
  [small {2; 3; 5; 41; 367},
   pock (2257051, 2, 2 * 3 * 5 ^ 2 * 41 * 367)]

theorem pilot_prime_2279611 : Nat.Prime 2279611 := prime_cert%
  [small {2; 3; 5; 7; 67},
   pock (8443, 2, 2 * 3 ^ 2 * 7 * 67),
   pock (2279611, 2, 2 * 3 ^ 3 * 5 * 8443)]

theorem pilot_prime_2301883 : Nat.Prime 2301883 := prime_cert%
  [small {2; 3; 11; 1453},
   pock (8719, 3, 2 * 3 * 1453),
   pock (34877, 2, 2 ^ 2 * 8719),
   pock (2301883, 2, 2 * 3 * 11 * 34877)]

theorem pilot_prime_2323819 : Nat.Prime 2323819 := prime_cert%
  [small {2; 3; 5; 7; 461},
   pock (9221, 2, 2 ^ 2 * 5 * 461),
   pock (18443, 2, 2 * 9221),
   pock (2323819, 3, 2 * 3 ^ 2 * 7 * 18443)]

theorem pilot_prime_2345803 : Nat.Prime 2345803 := prime_cert%
  [small {2; 3; 17; 479},
   pock (3833, 3, 2 ^ 3 * 479),
   pock (390967, 3, 2 * 3 * 17 * 3833),
   pock (2345803, 2, 2 * 3 * 390967)]

theorem pilot_prime_2367931 : Nat.Prime 2367931 := prime_cert%
  [small {2; 3; 5; 11; 17; 211},
   pock (4643, 5, 2 * 11 * 211),
   pock (2367931, 2, 2 * 3 * 5 * 17 * 4643)]

theorem pilot_prime_2390299 : Nat.Prime 2390299 := prime_cert%
  [small {2; 3; 5; 23; 433},
   pock (17321, 3, 2 ^ 3 * 5 * 433),
   pock (2390299, 2, 2 * 3 * 23 * 17321)]

theorem pilot_prime_2412811 : Nat.Prime 2412811 := prime_cert%
  [small {2; 3; 5; 17; 19; 83},
   pock (2412811, 2, 2 * 3 ^ 2 * 5 * 17 * 19 * 83)]

theorem pilot_prime_2435179 : Nat.Prime 2435179 := prime_cert%
  [small {2; 3; 5; 7; 13; 223},
   pock (202931, 6, 2 * 5 * 7 * 13 * 223),
   pock (405863, 5, 2 * 202931),
   pock (2435179, 2, 2 * 3 * 405863)]

theorem pilot_prime_2457307 : Nat.Prime 2457307 := prime_cert%
  [small {2; 3; 211; 647},
   pock (2457307, 2, 2 * 3 ^ 2 * 211 * 647)]

theorem pilot_prime_2479627 : Nat.Prime 2479627 := prime_cert%
  [small {2; 3; 47; 977},
   pock (2479627, 5, 2 * 3 ^ 3 * 47 * 977)]

theorem pilot_prime_2501899 : Nat.Prime 2501899 := prime_cert%
  [small {2; 3; 7; 71; 839},
   pock (2501899, 7, 2 * 3 * 7 * 71 * 839)]

theorem pilot_prime_2524219 : Nat.Prime 2524219 := prime_cert%
  [small {2; 3; 29; 89; 163},
   pock (2524219, 3, 2 * 3 * 29 * 89 * 163)]

theorem pilot_prime_2546683 : Nat.Prime 2546683 := prime_cert%
  [small {2; 3; 419; 1013},
   pock (2546683, 3, 2 * 3 * 419 * 1013)]

theorem pilot_prime_2569003 : Nat.Prime 2569003 := prime_cert%
  [small {2; 3; 881},
   pock (428167, 5, 2 * 3 ^ 5 * 881),
   pock (2569003, 2, 2 * 3 * 428167)]

theorem pilot_prime_2591419 : Nat.Prime 2591419 := prime_cert%
  [small {2; 3; 17; 29; 73},
   pock (12703, 3, 2 * 3 * 29 * 73),
   pock (431903, 5, 2 * 17 * 12703),
   pock (2591419, 2, 2 * 3 * 431903)]

theorem pilot_prime_2613979 : Nat.Prime 2613979 := prime_cert%
  [small {2; 3; 5; 11},
   pock (12101, 3, 2 ^ 2 * 5 ^ 2 * 11 ^ 2),
   pock (24203, 2, 2 * 12101),
   pock (48407, 5, 2 * 24203),
   pock (2613979, 2, 2 * 3 ^ 3 * 48407)]

theorem pilot_prime_2636539 : Nat.Prime 2636539 := prime_cert%
  [small {2; 3; 5; 53; 829},
   pock (8291, 2, 2 * 5 * 829),
   pock (2636539, 2, 2 * 3 * 53 * 8291)]

theorem pilot_prime_2658379 : Nat.Prime 2658379 := prime_cert%
  [small {2; 3; 19; 29; 67},
   pock (7639, 7, 2 * 3 * 19 * 67),
   pock (443063, 5, 2 * 29 * 7639),
   pock (2658379, 2, 2 * 3 * 443063)]

theorem pilot_prime_2680891 : Nat.Prime 2680891 := prime_cert%
  [small {2; 3; 5; 7; 13; 491},
   pock (89363, 5, 2 * 7 * 13 * 491),
   pock (2680891, 3, 2 * 3 * 5 * 89363)]

theorem pilot_prime_2703403 : Nat.Prime 2703403 := prime_cert%
  [small {2; 3; 5; 7; 11; 13},
   pock (3851, 2, 2 * 5 ^ 2 * 7 * 11),
   pock (2703403, 2, 2 * 3 ^ 3 * 13 * 3851)]

theorem c7_0_0 : Offers 100000 48000 56000 (7:Fin 8) 1619549 1747549 := single 100000 48000 56000 150091 (7:Fin 8) pilot_prime_150091 (by decide) (by decide) (by decide)
theorem c7_1_1 : Offers 100000 48000 56000 (7:Fin 8) 1747117 1875117 := single 100000 48000 56000 172603 (7:Fin 8) pilot_prime_172603 (by decide) (by decide) (by decide)
theorem c7_0_1 : Offers 100000 48000 56000 (7:Fin 8) 1619549 1875117 := join c7_0_0 c7_1_1 (by decide) (by decide) (by decide)
theorem c7_2_2 : Offers 100000 48000 56000 (7:Fin 8) 1874957 2002957 := single 100000 48000 56000 195163 (7:Fin 8) pilot_prime_195163 (by decide) (by decide) (by decide)
theorem c7_3_3 : Offers 100000 48000 56000 (7:Fin 8) 2001981 2129981 := single 100000 48000 56000 217579 (7:Fin 8) pilot_prime_217579 (by decide) (by decide) (by decide)
theorem c7_2_3 : Offers 100000 48000 56000 (7:Fin 8) 1874957 2129981 := join c7_2_2 c7_3_3 (by decide) (by decide) (by decide)
theorem c7_0_3 : Offers 100000 48000 56000 (7:Fin 8) 1619549 2129981 := join c7_0_1 c7_2_3 (by decide) (by decide) (by decide)
theorem c7_4_4 : Offers 100000 48000 56000 (7:Fin 8) 2129821 2257821 := single 100000 48000 56000 240139 (7:Fin 8) pilot_prime_240139 (by decide) (by decide) (by decide)
theorem c7_5_5 : Offers 100000 48000 56000 (7:Fin 8) 2257389 2385389 := single 100000 48000 56000 262651 (7:Fin 8) pilot_prime_262651 (by decide) (by decide) (by decide)
theorem c7_4_5 : Offers 100000 48000 56000 (7:Fin 8) 2129821 2385389 := join c7_4_4 c7_5_5 (by decide) (by decide) (by decide)
theorem c7_6_6 : Offers 100000 48000 56000 (7:Fin 8) 2382509 2510509 := single 100000 48000 56000 284731 (7:Fin 8) pilot_prime_284731 (by decide) (by decide) (by decide)
theorem c7_7_7 : Offers 100000 48000 56000 (7:Fin 8) 2510077 2638077 := single 100000 48000 56000 307243 (7:Fin 8) pilot_prime_307243 (by decide) (by decide) (by decide)
theorem c7_6_7 : Offers 100000 48000 56000 (7:Fin 8) 2382509 2638077 := join c7_6_6 c7_7_7 (by decide) (by decide) (by decide)
theorem c7_4_7 : Offers 100000 48000 56000 (7:Fin 8) 2129821 2638077 := join c7_4_5 c7_6_7 (by decide) (by decide) (by decide)
theorem c7_0_7 : Offers 100000 48000 56000 (7:Fin 8) 1619549 2638077 := join c7_0_3 c7_4_7 (by decide) (by decide) (by decide)
theorem c7_8_8 : Offers 100000 48000 56000 (7:Fin 8) 2637917 2765917 := single 100000 48000 56000 329803 (7:Fin 8) pilot_prime_329803 (by decide) (by decide) (by decide)
theorem c7_9_9 : Offers 100000 48000 56000 (7:Fin 8) 2765213 2893213 := single 100000 48000 56000 352267 (7:Fin 8) pilot_prime_352267 (by decide) (by decide) (by decide)
theorem c7_8_9 : Offers 100000 48000 56000 (7:Fin 8) 2637917 2893213 := join c7_8_8 c7_9_9 (by decide) (by decide) (by decide)
theorem c7_10_10 : Offers 100000 48000 56000 (7:Fin 8) 2892237 3020237 := single 100000 48000 56000 374683 (7:Fin 8) pilot_prime_374683 (by decide) (by decide) (by decide)
theorem c7_11_11 : Offers 100000 48000 56000 (7:Fin 8) 3019261 3147261 := single 100000 48000 56000 397099 (7:Fin 8) pilot_prime_397099 (by decide) (by decide) (by decide)
theorem c7_10_11 : Offers 100000 48000 56000 (7:Fin 8) 2892237 3147261 := join c7_10_10 c7_11_11 (by decide) (by decide) (by decide)
theorem c7_8_11 : Offers 100000 48000 56000 (7:Fin 8) 2637917 3147261 := join c7_8_9 c7_10_11 (by decide) (by decide) (by decide)
theorem c7_12_12 : Offers 100000 48000 56000 (7:Fin 8) 3146557 3274557 := single 100000 48000 56000 419563 (7:Fin 8) pilot_prime_419563 (by decide) (by decide) (by decide)
theorem c7_13_13 : Offers 100000 48000 56000 (7:Fin 8) 3273853 3401853 := single 100000 48000 56000 442027 (7:Fin 8) pilot_prime_442027 (by decide) (by decide) (by decide)
theorem c7_12_13 : Offers 100000 48000 56000 (7:Fin 8) 3146557 3401853 := join c7_12_12 c7_13_13 (by decide) (by decide) (by decide)
theorem c7_14_14 : Offers 100000 48000 56000 (7:Fin 8) 3401693 3529693 := single 100000 48000 56000 464587 (7:Fin 8) pilot_prime_464587 (by decide) (by decide) (by decide)
theorem c7_12_14 : Offers 100000 48000 56000 (7:Fin 8) 3146557 3529693 := join c7_12_13 c7_14_14 (by decide) (by decide) (by decide)
theorem c7_8_14 : Offers 100000 48000 56000 (7:Fin 8) 2637917 3529693 := join c7_8_11 c7_12_14 (by decide) (by decide) (by decide)
theorem c7_0_14 : Offers 100000 48000 56000 (7:Fin 8) 1619549 3529693 := join c7_0_7 c7_8_14 (by decide) (by decide) (by decide)
theorem c7_15_15 : Offers 100000 48000 56000 (7:Fin 8) 3529261 3657261 := single 100000 48000 56000 487099 (7:Fin 8) pilot_prime_487099 (by decide) (by decide) (by decide)
theorem c7_16_16 : Offers 100000 48000 56000 (7:Fin 8) 3657101 3785101 := single 100000 48000 56000 509659 (7:Fin 8) pilot_prime_509659 (by decide) (by decide) (by decide)
theorem c7_15_16 : Offers 100000 48000 56000 (7:Fin 8) 3529261 3785101 := join c7_15_15 c7_16_16 (by decide) (by decide) (by decide)
theorem c7_17_17 : Offers 100000 48000 56000 (7:Fin 8) 3783853 3911853 := single 100000 48000 56000 532027 (7:Fin 8) pilot_prime_532027 (by decide) (by decide) (by decide)
theorem c7_18_18 : Offers 100000 48000 56000 (7:Fin 8) 3910333 4038333 := single 100000 48000 56000 554347 (7:Fin 8) pilot_prime_554347 (by decide) (by decide) (by decide)
theorem c7_17_18 : Offers 100000 48000 56000 (7:Fin 8) 3783853 4038333 := join c7_17_17 c7_18_18 (by decide) (by decide) (by decide)
theorem c7_15_18 : Offers 100000 48000 56000 (7:Fin 8) 3529261 4038333 := join c7_15_16 c7_17_18 (by decide) (by decide) (by decide)
theorem c7_19_19 : Offers 100000 48000 56000 (7:Fin 8) 4035997 4163997 := single 100000 48000 56000 576523 (7:Fin 8) pilot_prime_576523 (by decide) (by decide) (by decide)
theorem c7_20_20 : Offers 100000 48000 56000 (7:Fin 8) 4163293 4291293 := single 100000 48000 56000 598987 (7:Fin 8) pilot_prime_598987 (by decide) (by decide) (by decide)
theorem c7_19_20 : Offers 100000 48000 56000 (7:Fin 8) 4035997 4291293 := join c7_19_19 c7_20_20 (by decide) (by decide) (by decide)
theorem c7_21_21 : Offers 100000 48000 56000 (7:Fin 8) 4290589 4418589 := single 100000 48000 56000 621451 (7:Fin 8) pilot_prime_621451 (by decide) (by decide) (by decide)
theorem c7_19_21 : Offers 100000 48000 56000 (7:Fin 8) 4035997 4418589 := join c7_19_20 c7_21_21 (by decide) (by decide) (by decide)
theorem c7_15_21 : Offers 100000 48000 56000 (7:Fin 8) 3529261 4418589 := join c7_15_18 c7_19_21 (by decide) (by decide) (by decide)
theorem c7_22_22 : Offers 100000 48000 56000 (7:Fin 8) 4416797 4544797 := single 100000 48000 56000 643723 (7:Fin 8) pilot_prime_643723 (by decide) (by decide) (by decide)
theorem c7_23_23 : Offers 100000 48000 56000 (7:Fin 8) 4544093 4672093 := single 100000 48000 56000 666187 (7:Fin 8) pilot_prime_666187 (by decide) (by decide) (by decide)
theorem c7_22_23 : Offers 100000 48000 56000 (7:Fin 8) 4416797 4672093 := join c7_22_22 c7_23_23 (by decide) (by decide) (by decide)
theorem c7_24_24 : Offers 100000 48000 56000 (7:Fin 8) 4671933 4799933 := single 100000 48000 56000 688747 (7:Fin 8) pilot_prime_688747 (by decide) (by decide) (by decide)
theorem c7_25_25 : Offers 100000 48000 56000 (7:Fin 8) 4799773 4927773 := single 100000 48000 56000 711307 (7:Fin 8) pilot_prime_711307 (by decide) (by decide) (by decide)
theorem c7_24_25 : Offers 100000 48000 56000 (7:Fin 8) 4671933 4927773 := join c7_24_24 c7_25_25 (by decide) (by decide) (by decide)
theorem c7_22_25 : Offers 100000 48000 56000 (7:Fin 8) 4416797 4927773 := join c7_22_23 c7_24_25 (by decide) (by decide) (by decide)
theorem c7_26_26 : Offers 100000 48000 56000 (7:Fin 8) 4927613 5055613 := single 100000 48000 56000 733867 (7:Fin 8) pilot_prime_733867 (by decide) (by decide) (by decide)
theorem c7_27_27 : Offers 100000 48000 56000 (7:Fin 8) 5054909 5182909 := single 100000 48000 56000 756331 (7:Fin 8) pilot_prime_756331 (by decide) (by decide) (by decide)
theorem c7_26_27 : Offers 100000 48000 56000 (7:Fin 8) 4927613 5182909 := join c7_26_26 c7_27_27 (by decide) (by decide) (by decide)
theorem c7_28_28 : Offers 100000 48000 56000 (7:Fin 8) 5181661 5309661 := single 100000 48000 56000 778699 (7:Fin 8) pilot_prime_778699 (by decide) (by decide) (by decide)
theorem c7_26_28 : Offers 100000 48000 56000 (7:Fin 8) 4927613 5309661 := join c7_26_27 c7_28_28 (by decide) (by decide) (by decide)
theorem c7_22_28 : Offers 100000 48000 56000 (7:Fin 8) 4416797 5309661 := join c7_22_25 c7_26_28 (by decide) (by decide) (by decide)
theorem c7_15_28 : Offers 100000 48000 56000 (7:Fin 8) 3529261 5309661 := join c7_15_21 c7_22_28 (by decide) (by decide) (by decide)
theorem c7_0_28 : Offers 100000 48000 56000 (7:Fin 8) 1619549 5309661 := join c7_0_14 c7_15_28 (by decide) (by decide) (by decide)
theorem c7_29_29 : Offers 100000 48000 56000 (7:Fin 8) 5308141 5436141 := single 100000 48000 56000 801019 (7:Fin 8) pilot_prime_801019 (by decide) (by decide) (by decide)
theorem c7_30_30 : Offers 100000 48000 56000 (7:Fin 8) 5435437 5563437 := single 100000 48000 56000 823483 (7:Fin 8) pilot_prime_823483 (by decide) (by decide) (by decide)
theorem c7_29_30 : Offers 100000 48000 56000 (7:Fin 8) 5308141 5563437 := join c7_29_29 c7_30_30 (by decide) (by decide) (by decide)
theorem c7_31_31 : Offers 100000 48000 56000 (7:Fin 8) 5561101 5689101 := single 100000 48000 56000 845659 (7:Fin 8) pilot_prime_845659 (by decide) (by decide) (by decide)
theorem c7_32_32 : Offers 100000 48000 56000 (7:Fin 8) 5688669 5816669 := single 100000 48000 56000 868171 (7:Fin 8) pilot_prime_868171 (by decide) (by decide) (by decide)
theorem c7_31_32 : Offers 100000 48000 56000 (7:Fin 8) 5561101 5816669 := join c7_31_31 c7_32_32 (by decide) (by decide) (by decide)
theorem c7_29_32 : Offers 100000 48000 56000 (7:Fin 8) 5308141 5816669 := join c7_29_30 c7_31_32 (by decide) (by decide) (by decide)
theorem c7_33_33 : Offers 100000 48000 56000 (7:Fin 8) 5816237 5944237 := single 100000 48000 56000 890683 (7:Fin 8) pilot_prime_890683 (by decide) (by decide) (by decide)
theorem c7_34_34 : Offers 100000 48000 56000 (7:Fin 8) 5941901 6069901 := single 100000 48000 56000 912859 (7:Fin 8) pilot_prime_912859 (by decide) (by decide) (by decide)
theorem c7_33_34 : Offers 100000 48000 56000 (7:Fin 8) 5816237 6069901 := join c7_33_33 c7_34_34 (by decide) (by decide) (by decide)
theorem c7_35_35 : Offers 100000 48000 56000 (7:Fin 8) 6067021 6195021 := single 100000 48000 56000 934939 (7:Fin 8) pilot_prime_934939 (by decide) (by decide) (by decide)
theorem c7_36_36 : Offers 100000 48000 56000 (7:Fin 8) 6194861 6322861 := single 100000 48000 56000 957499 (7:Fin 8) pilot_prime_957499 (by decide) (by decide) (by decide)
theorem c7_35_36 : Offers 100000 48000 56000 (7:Fin 8) 6067021 6322861 := join c7_35_35 c7_36_36 (by decide) (by decide) (by decide)
theorem c7_33_36 : Offers 100000 48000 56000 (7:Fin 8) 5816237 6322861 := join c7_33_34 c7_35_36 (by decide) (by decide) (by decide)
theorem c7_29_36 : Offers 100000 48000 56000 (7:Fin 8) 5308141 6322861 := join c7_29_32 c7_33_36 (by decide) (by decide) (by decide)
theorem c7_37_37 : Offers 100000 48000 56000 (7:Fin 8) 6321341 6449341 := single 100000 48000 56000 979819 (7:Fin 8) pilot_prime_979819 (by decide) (by decide) (by decide)
theorem c7_38_38 : Offers 100000 48000 56000 (7:Fin 8) 6447549 6575549 := single 100000 48000 56000 1002091 (7:Fin 8) pilot_prime_1002091 (by decide) (by decide) (by decide)
theorem c7_37_38 : Offers 100000 48000 56000 (7:Fin 8) 6321341 6575549 := join c7_37_37 c7_38_38 (by decide) (by decide) (by decide)
theorem c7_39_39 : Offers 100000 48000 56000 (7:Fin 8) 6574029 6702029 := single 100000 48000 56000 1024411 (7:Fin 8) pilot_prime_1024411 (by decide) (by decide) (by decide)
theorem c7_40_40 : Offers 100000 48000 56000 (7:Fin 8) 6701053 6829053 := single 100000 48000 56000 1046827 (7:Fin 8) pilot_prime_1046827 (by decide) (by decide) (by decide)
theorem c7_39_40 : Offers 100000 48000 56000 (7:Fin 8) 6574029 6829053 := join c7_39_39 c7_40_40 (by decide) (by decide) (by decide)
theorem c7_37_40 : Offers 100000 48000 56000 (7:Fin 8) 6321341 6829053 := join c7_37_38 c7_39_40 (by decide) (by decide) (by decide)
theorem c7_41_41 : Offers 100000 48000 56000 (7:Fin 8) 6828349 6956349 := single 100000 48000 56000 1069291 (7:Fin 8) pilot_prime_1069291 (by decide) (by decide) (by decide)
theorem c7_42_42 : Offers 100000 48000 56000 (7:Fin 8) 6955101 7083101 := single 100000 48000 56000 1091659 (7:Fin 8) pilot_prime_1091659 (by decide) (by decide) (by decide)
theorem c7_41_42 : Offers 100000 48000 56000 (7:Fin 8) 6828349 7083101 := join c7_41_41 c7_42_42 (by decide) (by decide) (by decide)
theorem c7_43_43 : Offers 100000 48000 56000 (7:Fin 8) 7081037 7209037 := single 100000 48000 56000 1113883 (7:Fin 8) pilot_prime_1113883 (by decide) (by decide) (by decide)
theorem c7_41_43 : Offers 100000 48000 56000 (7:Fin 8) 6828349 7209037 := join c7_41_42 c7_43_43 (by decide) (by decide) (by decide)
theorem c7_37_43 : Offers 100000 48000 56000 (7:Fin 8) 6321341 7209037 := join c7_37_40 c7_41_43 (by decide) (by decide) (by decide)
theorem c7_29_43 : Offers 100000 48000 56000 (7:Fin 8) 5308141 7209037 := join c7_29_36 c7_37_43 (by decide) (by decide) (by decide)
theorem c7_44_44 : Offers 100000 48000 56000 (7:Fin 8) 7208061 7336061 := single 100000 48000 56000 1136299 (7:Fin 8) pilot_prime_1136299 (by decide) (by decide) (by decide)
theorem c7_45_45 : Offers 100000 48000 56000 (7:Fin 8) 7333997 7461997 := single 100000 48000 56000 1158523 (7:Fin 8) pilot_prime_1158523 (by decide) (by decide) (by decide)
theorem c7_44_45 : Offers 100000 48000 56000 (7:Fin 8) 7208061 7461997 := join c7_44_44 c7_45_45 (by decide) (by decide) (by decide)
theorem c7_46_46 : Offers 100000 48000 56000 (7:Fin 8) 7461293 7589293 := single 100000 48000 56000 1180987 (7:Fin 8) pilot_prime_1180987 (by decide) (by decide) (by decide)
theorem c7_47_47 : Offers 100000 48000 56000 (7:Fin 8) 7587229 7715229 := single 100000 48000 56000 1203211 (7:Fin 8) pilot_prime_1203211 (by decide) (by decide) (by decide)
theorem c7_46_47 : Offers 100000 48000 56000 (7:Fin 8) 7461293 7715229 := join c7_46_46 c7_47_47 (by decide) (by decide) (by decide)
theorem c7_44_47 : Offers 100000 48000 56000 (7:Fin 8) 7208061 7715229 := join c7_44_45 c7_46_47 (by decide) (by decide) (by decide)
theorem c7_48_48 : Offers 100000 48000 56000 (7:Fin 8) 7714797 7842797 := single 100000 48000 56000 1225723 (7:Fin 8) pilot_prime_1225723 (by decide) (by decide) (by decide)
theorem c7_49_49 : Offers 100000 48000 56000 (7:Fin 8) 7840733 7968733 := single 100000 48000 56000 1247947 (7:Fin 8) pilot_prime_1247947 (by decide) (by decide) (by decide)
theorem c7_48_49 : Offers 100000 48000 56000 (7:Fin 8) 7714797 7968733 := join c7_48_48 c7_49_49 (by decide) (by decide) (by decide)
theorem c7_50_50 : Offers 100000 48000 56000 (7:Fin 8) 7966397 8094397 := single 100000 48000 56000 1270123 (7:Fin 8) pilot_prime_1270123 (by decide) (by decide) (by decide)
theorem c7_48_50 : Offers 100000 48000 56000 (7:Fin 8) 7714797 8094397 := join c7_48_49 c7_50_50 (by decide) (by decide) (by decide)
theorem c7_44_50 : Offers 100000 48000 56000 (7:Fin 8) 7208061 8094397 := join c7_44_47 c7_48_50 (by decide) (by decide) (by decide)
theorem c7_51_51 : Offers 100000 48000 56000 (7:Fin 8) 8093693 8221693 := single 100000 48000 56000 1292587 (7:Fin 8) pilot_prime_1292587 (by decide) (by decide) (by decide)
theorem c7_52_52 : Offers 100000 48000 56000 (7:Fin 8) 8220717 8348717 := single 100000 48000 56000 1315003 (7:Fin 8) pilot_prime_1315003 (by decide) (by decide) (by decide)
theorem c7_51_52 : Offers 100000 48000 56000 (7:Fin 8) 8093693 8348717 := join c7_51_51 c7_52_52 (by decide) (by decide) (by decide)
theorem c7_53_53 : Offers 100000 48000 56000 (7:Fin 8) 8348557 8476557 := single 100000 48000 56000 1337563 (7:Fin 8) pilot_prime_1337563 (by decide) (by decide) (by decide)
theorem c7_54_54 : Offers 100000 48000 56000 (7:Fin 8) 8475853 8603853 := single 100000 48000 56000 1360027 (7:Fin 8) pilot_prime_1360027 (by decide) (by decide) (by decide)
theorem c7_53_54 : Offers 100000 48000 56000 (7:Fin 8) 8348557 8603853 := join c7_53_53 c7_54_54 (by decide) (by decide) (by decide)
theorem c7_51_54 : Offers 100000 48000 56000 (7:Fin 8) 8093693 8603853 := join c7_51_52 c7_53_54 (by decide) (by decide) (by decide)
theorem c7_55_55 : Offers 100000 48000 56000 (7:Fin 8) 8600973 8728973 := single 100000 48000 56000 1382107 (7:Fin 8) pilot_prime_1382107 (by decide) (by decide) (by decide)
theorem c7_56_56 : Offers 100000 48000 56000 (7:Fin 8) 8727453 8855453 := single 100000 48000 56000 1404427 (7:Fin 8) pilot_prime_1404427 (by decide) (by decide) (by decide)
theorem c7_55_56 : Offers 100000 48000 56000 (7:Fin 8) 8600973 8855453 := join c7_55_55 c7_56_56 (by decide) (by decide) (by decide)
theorem c7_57_57 : Offers 100000 48000 56000 (7:Fin 8) 8855293 8983293 := single 100000 48000 56000 1426987 (7:Fin 8) pilot_prime_1426987 (by decide) (by decide) (by decide)
theorem c7_55_57 : Offers 100000 48000 56000 (7:Fin 8) 8600973 8983293 := join c7_55_56 c7_57_57 (by decide) (by decide) (by decide)
theorem c7_51_57 : Offers 100000 48000 56000 (7:Fin 8) 8093693 8983293 := join c7_51_54 c7_55_57 (by decide) (by decide) (by decide)
theorem c7_44_57 : Offers 100000 48000 56000 (7:Fin 8) 7208061 8983293 := join c7_44_50 c7_51_57 (by decide) (by decide) (by decide)
theorem c7_29_57 : Offers 100000 48000 56000 (7:Fin 8) 5308141 8983293 := join c7_29_43 c7_44_57 (by decide) (by decide) (by decide)
theorem c7_0_57 : Offers 100000 48000 56000 (7:Fin 8) 1619549 8983293 := join c7_0_28 c7_29_57 (by decide) (by decide) (by decide)
theorem c7_58_58 : Offers 100000 48000 56000 (7:Fin 8) 8981773 9109773 := single 100000 48000 56000 1449307 (7:Fin 8) pilot_prime_1449307 (by decide) (by decide) (by decide)
theorem c7_59_59 : Offers 100000 48000 56000 (7:Fin 8) 9109613 9237613 := single 100000 48000 56000 1471867 (7:Fin 8) pilot_prime_1471867 (by decide) (by decide) (by decide)
theorem c7_58_59 : Offers 100000 48000 56000 (7:Fin 8) 8981773 9237613 := join c7_58_58 c7_59_59 (by decide) (by decide) (by decide)
theorem c7_60_60 : Offers 100000 48000 56000 (7:Fin 8) 9236093 9364093 := single 100000 48000 56000 1494187 (7:Fin 8) pilot_prime_1494187 (by decide) (by decide) (by decide)
theorem c7_61_61 : Offers 100000 48000 56000 (7:Fin 8) 9363389 9491389 := single 100000 48000 56000 1516651 (7:Fin 8) pilot_prime_1516651 (by decide) (by decide) (by decide)
theorem c7_60_61 : Offers 100000 48000 56000 (7:Fin 8) 9236093 9491389 := join c7_60_60 c7_61_61 (by decide) (by decide) (by decide)
theorem c7_58_61 : Offers 100000 48000 56000 (7:Fin 8) 8981773 9491389 := join c7_58_59 c7_60_61 (by decide) (by decide) (by decide)
theorem c7_62_62 : Offers 100000 48000 56000 (7:Fin 8) 9491229 9619229 := single 100000 48000 56000 1539211 (7:Fin 8) pilot_prime_1539211 (by decide) (by decide) (by decide)
theorem c7_63_63 : Offers 100000 48000 56000 (7:Fin 8) 9617981 9745981 := single 100000 48000 56000 1561579 (7:Fin 8) pilot_prime_1561579 (by decide) (by decide) (by decide)
theorem c7_62_63 : Offers 100000 48000 56000 (7:Fin 8) 9491229 9745981 := join c7_62_62 c7_63_63 (by decide) (by decide) (by decide)
theorem c7_64_64 : Offers 100000 48000 56000 (7:Fin 8) 9745821 9873821 := single 100000 48000 56000 1584139 (7:Fin 8) pilot_prime_1584139 (by decide) (by decide) (by decide)
theorem c7_65_65 : Offers 100000 48000 56000 (7:Fin 8) 9873117 10001117 := single 100000 48000 56000 1606603 (7:Fin 8) pilot_prime_1606603 (by decide) (by decide) (by decide)
theorem c7_64_65 : Offers 100000 48000 56000 (7:Fin 8) 9745821 10001117 := join c7_64_64 c7_65_65 (by decide) (by decide) (by decide)
theorem c7_62_65 : Offers 100000 48000 56000 (7:Fin 8) 9491229 10001117 := join c7_62_63 c7_64_65 (by decide) (by decide) (by decide)
theorem c7_58_65 : Offers 100000 48000 56000 (7:Fin 8) 8981773 10001117 := join c7_58_61 c7_62_65 (by decide) (by decide) (by decide)
theorem c7_66_66 : Offers 100000 48000 56000 (7:Fin 8) 10000957 10128957 := single 100000 48000 56000 1629163 (7:Fin 8) pilot_prime_1629163 (by decide) (by decide) (by decide)
theorem c7_67_67 : Offers 100000 48000 56000 (7:Fin 8) 10128797 10256797 := single 100000 48000 56000 1651723 (7:Fin 8) pilot_prime_1651723 (by decide) (by decide) (by decide)
theorem c7_66_67 : Offers 100000 48000 56000 (7:Fin 8) 10000957 10256797 := join c7_66_66 c7_67_67 (by decide) (by decide) (by decide)
theorem c7_68_68 : Offers 100000 48000 56000 (7:Fin 8) 10252557 10380557 := single 100000 48000 56000 1673563 (7:Fin 8) pilot_prime_1673563 (by decide) (by decide) (by decide)
theorem c7_69_69 : Offers 100000 48000 56000 (7:Fin 8) 10379853 10507853 := single 100000 48000 56000 1696027 (7:Fin 8) pilot_prime_1696027 (by decide) (by decide) (by decide)
theorem c7_68_69 : Offers 100000 48000 56000 (7:Fin 8) 10252557 10507853 := join c7_68_68 c7_69_69 (by decide) (by decide) (by decide)
theorem c7_66_69 : Offers 100000 48000 56000 (7:Fin 8) 10000957 10507853 := join c7_66_67 c7_68_69 (by decide) (by decide) (by decide)
theorem c7_70_70 : Offers 100000 48000 56000 (7:Fin 8) 10505789 10633789 := single 100000 48000 56000 1718251 (7:Fin 8) pilot_prime_1718251 (by decide) (by decide) (by decide)
theorem c7_71_71 : Offers 100000 48000 56000 (7:Fin 8) 10633629 10761629 := single 100000 48000 56000 1740811 (7:Fin 8) pilot_prime_1740811 (by decide) (by decide) (by decide)
theorem c7_70_71 : Offers 100000 48000 56000 (7:Fin 8) 10505789 10761629 := join c7_70_70 c7_71_71 (by decide) (by decide) (by decide)
theorem c7_72_72 : Offers 100000 48000 56000 (7:Fin 8) 10761197 10889197 := single 100000 48000 56000 1763323 (7:Fin 8) pilot_prime_1763323 (by decide) (by decide) (by decide)
theorem c7_70_72 : Offers 100000 48000 56000 (7:Fin 8) 10505789 10889197 := join c7_70_71 c7_72_72 (by decide) (by decide) (by decide)
theorem c7_66_72 : Offers 100000 48000 56000 (7:Fin 8) 10000957 10889197 := join c7_66_69 c7_70_72 (by decide) (by decide) (by decide)
theorem c7_58_72 : Offers 100000 48000 56000 (7:Fin 8) 8981773 10889197 := join c7_58_65 c7_66_72 (by decide) (by decide) (by decide)
theorem c7_73_73 : Offers 100000 48000 56000 (7:Fin 8) 10887949 11015949 := single 100000 48000 56000 1785691 (7:Fin 8) pilot_prime_1785691 (by decide) (by decide) (by decide)
theorem c7_74_74 : Offers 100000 48000 56000 (7:Fin 8) 11014157 11142157 := single 100000 48000 56000 1807963 (7:Fin 8) pilot_prime_1807963 (by decide) (by decide) (by decide)
theorem c7_73_74 : Offers 100000 48000 56000 (7:Fin 8) 10887949 11142157 := join c7_73_73 c7_74_74 (by decide) (by decide) (by decide)
theorem c7_75_75 : Offers 100000 48000 56000 (7:Fin 8) 11141997 11269997 := single 100000 48000 56000 1830523 (7:Fin 8) pilot_prime_1830523 (by decide) (by decide) (by decide)
theorem c7_76_76 : Offers 100000 48000 56000 (7:Fin 8) 11269837 11397837 := single 100000 48000 56000 1853083 (7:Fin 8) pilot_prime_1853083 (by decide) (by decide) (by decide)
theorem c7_75_76 : Offers 100000 48000 56000 (7:Fin 8) 11141997 11397837 := join c7_75_75 c7_76_76 (by decide) (by decide) (by decide)
theorem c7_73_76 : Offers 100000 48000 56000 (7:Fin 8) 10887949 11397837 := join c7_73_74 c7_75_76 (by decide) (by decide) (by decide)
theorem c7_77_77 : Offers 100000 48000 56000 (7:Fin 8) 11396861 11524861 := single 100000 48000 56000 1875499 (7:Fin 8) pilot_prime_1875499 (by decide) (by decide) (by decide)
theorem c7_78_78 : Offers 100000 48000 56000 (7:Fin 8) 11524429 11652429 := single 100000 48000 56000 1898011 (7:Fin 8) pilot_prime_1898011 (by decide) (by decide) (by decide)
theorem c7_77_78 : Offers 100000 48000 56000 (7:Fin 8) 11396861 11652429 := join c7_77_77 c7_78_78 (by decide) (by decide) (by decide)
theorem c7_79_79 : Offers 100000 48000 56000 (7:Fin 8) 11652269 11780269 := single 100000 48000 56000 1920571 (7:Fin 8) pilot_prime_1920571 (by decide) (by decide) (by decide)
theorem c7_77_79 : Offers 100000 48000 56000 (7:Fin 8) 11396861 11780269 := join c7_77_78 c7_79_79 (by decide) (by decide) (by decide)
theorem c7_73_79 : Offers 100000 48000 56000 (7:Fin 8) 10887949 11780269 := join c7_73_76 c7_77_79 (by decide) (by decide) (by decide)
theorem c7_80_80 : Offers 100000 48000 56000 (7:Fin 8) 11780109 11908109 := single 100000 48000 56000 1943131 (7:Fin 8) pilot_prime_1943131 (by decide) (by decide) (by decide)
theorem c7_81_81 : Offers 100000 48000 56000 (7:Fin 8) 11907677 12035677 := single 100000 48000 56000 1965643 (7:Fin 8) pilot_prime_1965643 (by decide) (by decide) (by decide)
theorem c7_80_81 : Offers 100000 48000 56000 (7:Fin 8) 11780109 12035677 := join c7_80_80 c7_81_81 (by decide) (by decide) (by decide)
theorem c7_82_82 : Offers 100000 48000 56000 (7:Fin 8) 12034429 12162429 := single 100000 48000 56000 1988011 (7:Fin 8) pilot_prime_1988011 (by decide) (by decide) (by decide)
theorem c7_83_83 : Offers 100000 48000 56000 (7:Fin 8) 12162269 12290269 := single 100000 48000 56000 2010571 (7:Fin 8) pilot_prime_2010571 (by decide) (by decide) (by decide)
theorem c7_82_83 : Offers 100000 48000 56000 (7:Fin 8) 12034429 12290269 := join c7_82_82 c7_83_83 (by decide) (by decide) (by decide)
theorem c7_80_83 : Offers 100000 48000 56000 (7:Fin 8) 11780109 12290269 := join c7_80_81 c7_82_83 (by decide) (by decide) (by decide)
theorem c7_84_84 : Offers 100000 48000 56000 (7:Fin 8) 12289021 12417021 := single 100000 48000 56000 2032939 (7:Fin 8) pilot_prime_2032939 (by decide) (by decide) (by decide)
theorem c7_85_85 : Offers 100000 48000 56000 (7:Fin 8) 12415773 12543773 := single 100000 48000 56000 2055307 (7:Fin 8) pilot_prime_2055307 (by decide) (by decide) (by decide)
theorem c7_84_85 : Offers 100000 48000 56000 (7:Fin 8) 12289021 12543773 := join c7_84_84 c7_85_85 (by decide) (by decide) (by decide)
theorem c7_86_86 : Offers 100000 48000 56000 (7:Fin 8) 12543069 12671069 := single 100000 48000 56000 2077771 (7:Fin 8) pilot_prime_2077771 (by decide) (by decide) (by decide)
theorem c7_84_86 : Offers 100000 48000 56000 (7:Fin 8) 12289021 12671069 := join c7_84_85 c7_86_86 (by decide) (by decide) (by decide)
theorem c7_80_86 : Offers 100000 48000 56000 (7:Fin 8) 11780109 12671069 := join c7_80_83 c7_84_86 (by decide) (by decide) (by decide)
theorem c7_73_86 : Offers 100000 48000 56000 (7:Fin 8) 10887949 12671069 := join c7_73_79 c7_80_86 (by decide) (by decide) (by decide)
theorem c7_58_86 : Offers 100000 48000 56000 (7:Fin 8) 8981773 12671069 := join c7_58_72 c7_73_86 (by decide) (by decide) (by decide)
theorem c7_87_87 : Offers 100000 48000 56000 (7:Fin 8) 12667373 12795373 := single 100000 48000 56000 2099707 (7:Fin 8) pilot_prime_2099707 (by decide) (by decide) (by decide)
theorem c7_88_88 : Offers 100000 48000 56000 (7:Fin 8) 12794397 12922397 := single 100000 48000 56000 2122123 (7:Fin 8) pilot_prime_2122123 (by decide) (by decide) (by decide)
theorem c7_87_88 : Offers 100000 48000 56000 (7:Fin 8) 12667373 12922397 := join c7_87_87 c7_88_88 (by decide) (by decide) (by decide)
theorem c7_89_89 : Offers 100000 48000 56000 (7:Fin 8) 12922237 13050237 := single 100000 48000 56000 2144683 (7:Fin 8) pilot_prime_2144683 (by decide) (by decide) (by decide)
theorem c7_90_90 : Offers 100000 48000 56000 (7:Fin 8) 13048717 13176717 := single 100000 48000 56000 2167003 (7:Fin 8) pilot_prime_2167003 (by decide) (by decide) (by decide)
theorem c7_89_90 : Offers 100000 48000 56000 (7:Fin 8) 12922237 13176717 := join c7_89_89 c7_90_90 (by decide) (by decide) (by decide)
theorem c7_87_90 : Offers 100000 48000 56000 (7:Fin 8) 12667373 13176717 := join c7_87_88 c7_89_90 (by decide) (by decide) (by decide)
theorem c7_91_91 : Offers 100000 48000 56000 (7:Fin 8) 13176557 13304557 := single 100000 48000 56000 2189563 (7:Fin 8) pilot_prime_2189563 (by decide) (by decide) (by decide)
theorem c7_92_92 : Offers 100000 48000 56000 (7:Fin 8) 13304397 13432397 := single 100000 48000 56000 2212123 (7:Fin 8) pilot_prime_2212123 (by decide) (by decide) (by decide)
theorem c7_91_92 : Offers 100000 48000 56000 (7:Fin 8) 13176557 13432397 := join c7_91_91 c7_92_92 (by decide) (by decide) (by decide)
theorem c7_93_93 : Offers 100000 48000 56000 (7:Fin 8) 13431693 13559693 := single 100000 48000 56000 2234587 (7:Fin 8) pilot_prime_2234587 (by decide) (by decide) (by decide)
theorem c7_91_93 : Offers 100000 48000 56000 (7:Fin 8) 13176557 13559693 := join c7_91_92 c7_93_93 (by decide) (by decide) (by decide)
theorem c7_87_93 : Offers 100000 48000 56000 (7:Fin 8) 12667373 13559693 := join c7_87_90 c7_91_93 (by decide) (by decide) (by decide)
theorem c7_94_94 : Offers 100000 48000 56000 (7:Fin 8) 13558989 13686989 := single 100000 48000 56000 2257051 (7:Fin 8) pilot_prime_2257051 (by decide) (by decide) (by decide)
theorem c7_95_95 : Offers 100000 48000 56000 (7:Fin 8) 13686829 13814829 := single 100000 48000 56000 2279611 (7:Fin 8) pilot_prime_2279611 (by decide) (by decide) (by decide)
theorem c7_94_95 : Offers 100000 48000 56000 (7:Fin 8) 13558989 13814829 := join c7_94_94 c7_95_95 (by decide) (by decide) (by decide)
theorem c7_96_96 : Offers 100000 48000 56000 (7:Fin 8) 13813037 13941037 := single 100000 48000 56000 2301883 (7:Fin 8) pilot_prime_2301883 (by decide) (by decide) (by decide)
theorem c7_97_97 : Offers 100000 48000 56000 (7:Fin 8) 13937341 14065341 := single 100000 48000 56000 2323819 (7:Fin 8) pilot_prime_2323819 (by decide) (by decide) (by decide)
theorem c7_96_97 : Offers 100000 48000 56000 (7:Fin 8) 13813037 14065341 := join c7_96_96 c7_97_97 (by decide) (by decide) (by decide)
theorem c7_94_97 : Offers 100000 48000 56000 (7:Fin 8) 13558989 14065341 := join c7_94_95 c7_96_97 (by decide) (by decide) (by decide)
theorem c7_98_98 : Offers 100000 48000 56000 (7:Fin 8) 14061917 14189917 := single 100000 48000 56000 2345803 (7:Fin 8) pilot_prime_2345803 (by decide) (by decide) (by decide)
theorem c7_99_99 : Offers 100000 48000 56000 (7:Fin 8) 14187309 14315309 := single 100000 48000 56000 2367931 (7:Fin 8) pilot_prime_2367931 (by decide) (by decide) (by decide)
theorem c7_98_99 : Offers 100000 48000 56000 (7:Fin 8) 14061917 14315309 := join c7_98_98 c7_99_99 (by decide) (by decide) (by decide)
theorem c7_100_100 : Offers 100000 48000 56000 (7:Fin 8) 14314061 14442061 := single 100000 48000 56000 2390299 (7:Fin 8) pilot_prime_2390299 (by decide) (by decide) (by decide)
theorem c7_98_100 : Offers 100000 48000 56000 (7:Fin 8) 14061917 14442061 := join c7_98_99 c7_100_100 (by decide) (by decide) (by decide)
theorem c7_94_100 : Offers 100000 48000 56000 (7:Fin 8) 13558989 14442061 := join c7_94_97 c7_98_100 (by decide) (by decide) (by decide)
theorem c7_87_100 : Offers 100000 48000 56000 (7:Fin 8) 12667373 14442061 := join c7_87_93 c7_94_100 (by decide) (by decide) (by decide)
theorem c7_101_101 : Offers 100000 48000 56000 (7:Fin 8) 14441629 14569629 := single 100000 48000 56000 2412811 (7:Fin 8) pilot_prime_2412811 (by decide) (by decide) (by decide)
theorem c7_102_102 : Offers 100000 48000 56000 (7:Fin 8) 14568381 14696381 := single 100000 48000 56000 2435179 (7:Fin 8) pilot_prime_2435179 (by decide) (by decide) (by decide)
theorem c7_101_102 : Offers 100000 48000 56000 (7:Fin 8) 14441629 14696381 := join c7_101_101 c7_102_102 (by decide) (by decide) (by decide)
theorem c7_103_103 : Offers 100000 48000 56000 (7:Fin 8) 14693773 14821773 := single 100000 48000 56000 2457307 (7:Fin 8) pilot_prime_2457307 (by decide) (by decide) (by decide)
theorem c7_104_104 : Offers 100000 48000 56000 (7:Fin 8) 14820253 14948253 := single 100000 48000 56000 2479627 (7:Fin 8) pilot_prime_2479627 (by decide) (by decide) (by decide)
theorem c7_103_104 : Offers 100000 48000 56000 (7:Fin 8) 14693773 14948253 := join c7_103_103 c7_104_104 (by decide) (by decide) (by decide)
theorem c7_101_104 : Offers 100000 48000 56000 (7:Fin 8) 14441629 14948253 := join c7_101_102 c7_103_104 (by decide) (by decide) (by decide)
theorem c7_105_105 : Offers 100000 48000 56000 (7:Fin 8) 14946461 15074461 := single 100000 48000 56000 2501899 (7:Fin 8) pilot_prime_2501899 (by decide) (by decide) (by decide)
theorem c7_106_106 : Offers 100000 48000 56000 (7:Fin 8) 15072941 15200941 := single 100000 48000 56000 2524219 (7:Fin 8) pilot_prime_2524219 (by decide) (by decide) (by decide)
theorem c7_105_106 : Offers 100000 48000 56000 (7:Fin 8) 14946461 15200941 := join c7_105_105 c7_106_106 (by decide) (by decide) (by decide)
theorem c7_107_107 : Offers 100000 48000 56000 (7:Fin 8) 15200237 15328237 := single 100000 48000 56000 2546683 (7:Fin 8) pilot_prime_2546683 (by decide) (by decide) (by decide)
theorem c7_105_107 : Offers 100000 48000 56000 (7:Fin 8) 14946461 15328237 := join c7_105_106 c7_107_107 (by decide) (by decide) (by decide)
theorem c7_101_107 : Offers 100000 48000 56000 (7:Fin 8) 14441629 15328237 := join c7_101_104 c7_105_107 (by decide) (by decide) (by decide)
theorem c7_108_108 : Offers 100000 48000 56000 (7:Fin 8) 15326717 15454717 := single 100000 48000 56000 2569003 (7:Fin 8) pilot_prime_2569003 (by decide) (by decide) (by decide)
theorem c7_109_109 : Offers 100000 48000 56000 (7:Fin 8) 15453741 15581741 := single 100000 48000 56000 2591419 (7:Fin 8) pilot_prime_2591419 (by decide) (by decide) (by decide)
theorem c7_108_109 : Offers 100000 48000 56000 (7:Fin 8) 15326717 15581741 := join c7_108_108 c7_109_109 (by decide) (by decide) (by decide)
theorem c7_110_110 : Offers 100000 48000 56000 (7:Fin 8) 15581581 15709581 := single 100000 48000 56000 2613979 (7:Fin 8) pilot_prime_2613979 (by decide) (by decide) (by decide)
theorem c7_111_111 : Offers 100000 48000 56000 (7:Fin 8) 15709421 15837421 := single 100000 48000 56000 2636539 (7:Fin 8) pilot_prime_2636539 (by decide) (by decide) (by decide)
theorem c7_110_111 : Offers 100000 48000 56000 (7:Fin 8) 15581581 15837421 := join c7_110_110 c7_111_111 (by decide) (by decide) (by decide)
theorem c7_108_111 : Offers 100000 48000 56000 (7:Fin 8) 15326717 15837421 := join c7_108_109 c7_110_111 (by decide) (by decide) (by decide)
theorem c7_112_112 : Offers 100000 48000 56000 (7:Fin 8) 15833181 15961181 := single 100000 48000 56000 2658379 (7:Fin 8) pilot_prime_2658379 (by decide) (by decide) (by decide)
theorem c7_113_113 : Offers 100000 48000 56000 (7:Fin 8) 15960749 16088749 := single 100000 48000 56000 2680891 (7:Fin 8) pilot_prime_2680891 (by decide) (by decide) (by decide)
theorem c7_112_113 : Offers 100000 48000 56000 (7:Fin 8) 15833181 16088749 := join c7_112_112 c7_113_113 (by decide) (by decide) (by decide)
theorem c7_114_114 : Offers 100000 48000 56000 (7:Fin 8) 16088317 16216317 := single 100000 48000 56000 2703403 (7:Fin 8) pilot_prime_2703403 (by decide) (by decide) (by decide)
theorem c7_112_114 : Offers 100000 48000 56000 (7:Fin 8) 15833181 16216317 := join c7_112_113 c7_114_114 (by decide) (by decide) (by decide)
theorem c7_108_114 : Offers 100000 48000 56000 (7:Fin 8) 15326717 16216317 := join c7_108_111 c7_112_114 (by decide) (by decide) (by decide)
theorem c7_101_114 : Offers 100000 48000 56000 (7:Fin 8) 14441629 16216317 := join c7_101_107 c7_108_114 (by decide) (by decide) (by decide)
theorem c7_87_114 : Offers 100000 48000 56000 (7:Fin 8) 12667373 16216317 := join c7_87_100 c7_101_114 (by decide) (by decide) (by decide)
theorem c7_58_114 : Offers 100000 48000 56000 (7:Fin 8) 8981773 16216317 := join c7_58_86 c7_87_114 (by decide) (by decide) (by decide)
theorem c7_0_114 : Offers 100000 48000 56000 (7:Fin 8) 1619549 16216317 := join c7_0_57 c7_58_114 (by decide) (by decide) (by decide)
def ls : Fin 8 → Nat := ![1619039, 1619889, 1619379, 1619413, 1619991, 1620297, 1621147, 1619549]
def hs : Fin 8 → Nat := ![16229679, 16217473, 16231379, 16235493, 16217303, 16215161, 16214107, 16216317]
theorem offers (c : Fin 8) : Offers 100000 48000 56000 c (ls c) (hs c) := by
  fin_cases c
  · exact c0_0_114
  · exact c1_0_114
  · exact c2_0_114
  · exact c3_0_114
  · exact c4_0_114
  · exact c5_0_114
  · exact c6_0_114
  · exact c7_0_114
theorem endpoints : (∀ c, (ls c)%16 = residue c) ∧ (∀ c, (hs c)%16 = residue c) := by decide
theorem actualLadder (seeds : ∀ R, 48000 ≤ R → R ≤ 56000 → Nonempty (Seed 100000 R)) :
    ∀ k, 1621132 ≤ k → k ≤ 16214113 → ∃ R t : Nat, Nonempty (Triple 100000 R t) ∧ (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) :=
  triple_cover (by decide) ls hs seeds offers endpoints.1 endpoints.2 (by decide) (by decide)
#print axioms offers
#print axioms actualLadder
end Kourovka1599.R4TrimLadder
