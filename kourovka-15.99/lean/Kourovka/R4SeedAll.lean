import Kourovka.R4Seeds.Seed000
import Kourovka.R4Seeds.Seed001
import Kourovka.R4Seeds.Seed002
import Kourovka.R4Seeds.Seed003
import Kourovka.R4Seeds.Seed004
import Kourovka.R4Seeds.Seed005
import Kourovka.R4Seeds.Seed006
import Kourovka.R4Seeds.Seed007
import Kourovka.R4Seeds.Seed008
import Kourovka.R4Seeds.Seed009
import Kourovka.R4Seeds.Seed010
import Kourovka.R4Seeds.Seed011
import Kourovka.R4Seeds.Seed012
import Kourovka.R4Seeds.Seed013
import Kourovka.R4Seeds.Seed014
import Kourovka.R4Seeds.Seed015
import Kourovka.R4Seeds.Seed016
import Kourovka.R4Seeds.Seed017
import Kourovka.R4Seeds.Seed018
import Kourovka.R4Seeds.Seed019
import Kourovka.R4Seeds.Seed020
import Kourovka.R4Seeds.Seed021
import Kourovka.R4Seeds.Seed022
import Kourovka.R4Seeds.Seed023
import Kourovka.R4Seeds.Seed024
import Kourovka.R4Seeds.Seed025
import Kourovka.R4Seeds.Seed026
import Kourovka.R4Seeds.Seed027
import Kourovka.R4Seeds.Seed028
import Kourovka.R4Seeds.Seed029
import Kourovka.R4Seeds.Seed030
import Kourovka.R4Seeds.Seed031
import Kourovka.R4Seeds.Seed032
import Kourovka.R4Seeds.Seed033
import Kourovka.R4Seeds.Seed034
import Kourovka.R4Seeds.Seed035
import Kourovka.R4Seeds.Seed036
import Kourovka.R4Seeds.Seed037
import Kourovka.R4Seeds.Seed038
import Kourovka.R4Seeds.Seed039
import Kourovka.R4Seeds.Seed040
import Kourovka.R4Seeds.Seed041
import Kourovka.R4Seeds.Seed042
import Kourovka.R4Seeds.Seed043
import Kourovka.R4Seeds.Seed044
import Kourovka.R4Seeds.Seed045
import Kourovka.R4Seeds.Seed046
import Kourovka.R4Seeds.Seed047
import Kourovka.R4Seeds.Seed048
import Kourovka.R4Seeds.Seed049
import Kourovka.R4Seeds.Seed050
import Kourovka.R4Seeds.Seed051
import Kourovka.R4Seeds.Seed052
import Kourovka.R4Seeds.Seed053
import Kourovka.R4Seeds.Seed054
import Kourovka.R4Seeds.Seed055
import Kourovka.R4Seeds.Seed056
import Kourovka.R4Seeds.Seed057
import Kourovka.R4Seeds.Seed058
import Kourovka.R4Seeds.Seed059
import Kourovka.R4Seeds.Seed060
import Kourovka.R4Seeds.Seed061
import Kourovka.R4Seeds.Seed062
namespace Kourovka1599.R4SeedAll
open LowSeedPairs
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem joined000_001 : ∀ R, 48000 ≤ R → R < 48000+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48000) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed000.covered Kourovka1599.R4Seeds.Seed001.covered
theorem joined002_003 : ∀ R, 48256 ≤ R → R < 48256+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48256) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed002.covered Kourovka1599.R4Seeds.Seed003.covered
theorem joined000_003 : ∀ R, 48000 ≤ R → R < 48000+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48000) (a := 256) (b := 256) joined000_001 joined002_003
theorem joined004_005 : ∀ R, 48512 ≤ R → R < 48512+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48512) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed004.covered Kourovka1599.R4Seeds.Seed005.covered
theorem joined006_007 : ∀ R, 48768 ≤ R → R < 48768+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48768) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed006.covered Kourovka1599.R4Seeds.Seed007.covered
theorem joined004_007 : ∀ R, 48512 ≤ R → R < 48512+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48512) (a := 256) (b := 256) joined004_005 joined006_007
theorem joined000_007 : ∀ R, 48000 ≤ R → R < 48000+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48000) (a := 512) (b := 512) joined000_003 joined004_007
theorem joined008_009 : ∀ R, 49024 ≤ R → R < 49024+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49024) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed008.covered Kourovka1599.R4Seeds.Seed009.covered
theorem joined010_011 : ∀ R, 49280 ≤ R → R < 49280+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49280) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed010.covered Kourovka1599.R4Seeds.Seed011.covered
theorem joined008_011 : ∀ R, 49024 ≤ R → R < 49024+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49024) (a := 256) (b := 256) joined008_009 joined010_011
theorem joined012_013 : ∀ R, 49536 ≤ R → R < 49536+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49536) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed012.covered Kourovka1599.R4Seeds.Seed013.covered
theorem joined014_015 : ∀ R, 49792 ≤ R → R < 49792+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49792) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed014.covered Kourovka1599.R4Seeds.Seed015.covered
theorem joined012_015 : ∀ R, 49536 ≤ R → R < 49536+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49536) (a := 256) (b := 256) joined012_013 joined014_015
theorem joined008_015 : ∀ R, 49024 ≤ R → R < 49024+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 49024) (a := 512) (b := 512) joined008_011 joined012_015
theorem joined000_015 : ∀ R, 48000 ≤ R → R < 48000+2048 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48000) (a := 1024) (b := 1024) joined000_007 joined008_015
theorem joined016_017 : ∀ R, 50048 ≤ R → R < 50048+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50048) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed016.covered Kourovka1599.R4Seeds.Seed017.covered
theorem joined018_019 : ∀ R, 50304 ≤ R → R < 50304+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50304) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed018.covered Kourovka1599.R4Seeds.Seed019.covered
theorem joined016_019 : ∀ R, 50048 ≤ R → R < 50048+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50048) (a := 256) (b := 256) joined016_017 joined018_019
theorem joined020_021 : ∀ R, 50560 ≤ R → R < 50560+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50560) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed020.covered Kourovka1599.R4Seeds.Seed021.covered
theorem joined022_023 : ∀ R, 50816 ≤ R → R < 50816+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50816) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed022.covered Kourovka1599.R4Seeds.Seed023.covered
theorem joined020_023 : ∀ R, 50560 ≤ R → R < 50560+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50560) (a := 256) (b := 256) joined020_021 joined022_023
theorem joined016_023 : ∀ R, 50048 ≤ R → R < 50048+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50048) (a := 512) (b := 512) joined016_019 joined020_023
theorem joined024_025 : ∀ R, 51072 ≤ R → R < 51072+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51072) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed024.covered Kourovka1599.R4Seeds.Seed025.covered
theorem joined026_027 : ∀ R, 51328 ≤ R → R < 51328+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51328) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed026.covered Kourovka1599.R4Seeds.Seed027.covered
theorem joined024_027 : ∀ R, 51072 ≤ R → R < 51072+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51072) (a := 256) (b := 256) joined024_025 joined026_027
theorem joined028_029 : ∀ R, 51584 ≤ R → R < 51584+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51584) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed028.covered Kourovka1599.R4Seeds.Seed029.covered
theorem joined030_031 : ∀ R, 51840 ≤ R → R < 51840+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51840) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed030.covered Kourovka1599.R4Seeds.Seed031.covered
theorem joined028_031 : ∀ R, 51584 ≤ R → R < 51584+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51584) (a := 256) (b := 256) joined028_029 joined030_031
theorem joined024_031 : ∀ R, 51072 ≤ R → R < 51072+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 51072) (a := 512) (b := 512) joined024_027 joined028_031
theorem joined016_031 : ∀ R, 50048 ≤ R → R < 50048+2048 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 50048) (a := 1024) (b := 1024) joined016_023 joined024_031
theorem joined000_031 : ∀ R, 48000 ≤ R → R < 48000+4096 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48000) (a := 2048) (b := 2048) joined000_015 joined016_031
theorem joined032_033 : ∀ R, 52096 ≤ R → R < 52096+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52096) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed032.covered Kourovka1599.R4Seeds.Seed033.covered
theorem joined034_035 : ∀ R, 52352 ≤ R → R < 52352+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52352) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed034.covered Kourovka1599.R4Seeds.Seed035.covered
theorem joined032_035 : ∀ R, 52096 ≤ R → R < 52096+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52096) (a := 256) (b := 256) joined032_033 joined034_035
theorem joined036_037 : ∀ R, 52608 ≤ R → R < 52608+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52608) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed036.covered Kourovka1599.R4Seeds.Seed037.covered
theorem joined038_039 : ∀ R, 52864 ≤ R → R < 52864+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52864) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed038.covered Kourovka1599.R4Seeds.Seed039.covered
theorem joined036_039 : ∀ R, 52608 ≤ R → R < 52608+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52608) (a := 256) (b := 256) joined036_037 joined038_039
theorem joined032_039 : ∀ R, 52096 ≤ R → R < 52096+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52096) (a := 512) (b := 512) joined032_035 joined036_039
theorem joined040_041 : ∀ R, 53120 ≤ R → R < 53120+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53120) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed040.covered Kourovka1599.R4Seeds.Seed041.covered
theorem joined042_043 : ∀ R, 53376 ≤ R → R < 53376+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53376) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed042.covered Kourovka1599.R4Seeds.Seed043.covered
theorem joined040_043 : ∀ R, 53120 ≤ R → R < 53120+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53120) (a := 256) (b := 256) joined040_041 joined042_043
theorem joined044_045 : ∀ R, 53632 ≤ R → R < 53632+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53632) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed044.covered Kourovka1599.R4Seeds.Seed045.covered
theorem joined046_047 : ∀ R, 53888 ≤ R → R < 53888+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53888) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed046.covered Kourovka1599.R4Seeds.Seed047.covered
theorem joined044_047 : ∀ R, 53632 ≤ R → R < 53632+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53632) (a := 256) (b := 256) joined044_045 joined046_047
theorem joined040_047 : ∀ R, 53120 ≤ R → R < 53120+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 53120) (a := 512) (b := 512) joined040_043 joined044_047
theorem joined032_047 : ∀ R, 52096 ≤ R → R < 52096+2048 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52096) (a := 1024) (b := 1024) joined032_039 joined040_047
theorem joined048_049 : ∀ R, 54144 ≤ R → R < 54144+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54144) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed048.covered Kourovka1599.R4Seeds.Seed049.covered
theorem joined050_051 : ∀ R, 54400 ≤ R → R < 54400+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54400) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed050.covered Kourovka1599.R4Seeds.Seed051.covered
theorem joined048_051 : ∀ R, 54144 ≤ R → R < 54144+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54144) (a := 256) (b := 256) joined048_049 joined050_051
theorem joined052_053 : ∀ R, 54656 ≤ R → R < 54656+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54656) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed052.covered Kourovka1599.R4Seeds.Seed053.covered
theorem joined054_055 : ∀ R, 54912 ≤ R → R < 54912+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54912) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed054.covered Kourovka1599.R4Seeds.Seed055.covered
theorem joined052_055 : ∀ R, 54656 ≤ R → R < 54656+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54656) (a := 256) (b := 256) joined052_053 joined054_055
theorem joined048_055 : ∀ R, 54144 ≤ R → R < 54144+1024 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54144) (a := 512) (b := 512) joined048_051 joined052_055
theorem joined056_057 : ∀ R, 55168 ≤ R → R < 55168+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 55168) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed056.covered Kourovka1599.R4Seeds.Seed057.covered
theorem joined058_059 : ∀ R, 55424 ≤ R → R < 55424+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 55424) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed058.covered Kourovka1599.R4Seeds.Seed059.covered
theorem joined056_059 : ∀ R, 55168 ≤ R → R < 55168+512 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 55168) (a := 256) (b := 256) joined056_057 joined058_059
theorem joined060_061 : ∀ R, 55680 ≤ R → R < 55680+256 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 55680) (a := 128) (b := 128) Kourovka1599.R4Seeds.Seed060.covered Kourovka1599.R4Seeds.Seed061.covered
theorem joined060_062 : ∀ R, 55680 ≤ R → R < 55680+321 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 55680) (a := 256) (b := 65) joined060_061 Kourovka1599.R4Seeds.Seed062.covered
theorem joined056_062 : ∀ R, 55168 ≤ R → R < 55168+833 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 55168) (a := 512) (b := 321) joined056_059 joined060_062
theorem joined048_062 : ∀ R, 54144 ≤ R → R < 54144+1857 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 54144) (a := 1024) (b := 833) joined048_055 joined056_062
theorem joined032_062 : ∀ R, 52096 ≤ R → R < 52096+3905 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 52096) (a := 2048) (b := 1857) joined032_047 joined048_062
theorem joined000_062 : ∀ R, 48000 ≤ R → R < 48000+8001 → Nonempty (Seed 100000 R) :=
  seed_range_join (X := 100000) (lo := 48000) (a := 4096) (b := 3905) joined000_031 joined032_062
theorem all_seeds : ∀ R, 48000 ≤ R → R ≤ 56000 → Nonempty (Seed 100000 R) := by
  intro R hlo hhi
  exact joined000_062 R hlo (by omega)
#print axioms all_seeds
end Kourovka1599.R4SeedAll
