import Layers2310
import LegendreP2.Proofs.H25.Registry

namespace LegendreP2.Proofs.H25.LayerRow23
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y893 : ℚ := 274035137923177/25000000000000
def l893 := staircase (11/50) y893 [8] 11
theorem c893 : PaidIndex 23 893 := l893.paid y893 23 893 (by decide +kernel)
def y894 : ℚ := 13496302133347/1250000000000
def l894 := staircase (11/50) y894 [8] 11
theorem c894 : PaidIndex 23 894 := l894.paid y894 23 894 (by decide +kernel)
def y895 : ℚ := 1063514249479353/100000000000000
def l895 := staircase (11/50) y895 [8, 6] 11
theorem c895 : PaidIndex 23 895 := l895.paid y895 23 895 (by decide +kernel)
def y896 : ℚ := 1031859059587747/100000000000000
def l896 := staircase (11/50) y896 [8, 6] 11
theorem c896 : PaidIndex 23 896 := l896.paid y896 23 896 (by decide +kernel)
def y903 : ℚ := 16702822121437/2000000000000
def l903 := staircase (11/50) y903 [8, 6] 9
theorem c903 : PaidIndex 23 903 := l903.paid y903 23 903 (by decide +kernel)
def y904 : ℚ := 405141687925781/50000000000000
def l904 := staircase (11/50) y904 [8, 6] 9
theorem c904 : PaidIndex 23 904 := l904.paid y904 23 904 (by decide +kernel)
def y905 : ℚ := 393082764342411/50000000000000
def l905 := staircase (11/50) y905 [6] 8
theorem c905 : PaidIndex 23 905 := l905.paid y905 23 905 (by decide +kernel)
def y936 : ℚ := 81825560642893/25000000000000
def l936 := staircase (11/50) y936 [2] 4
theorem c936 : PaidIndex 23 936 := l936.paid y936 23 936 (by decide +kernel)
def y937 : ℚ := 31756018726237/10000000000000
def l937 := staircase (11/50) y937 [2] 4
theorem c937 : PaidIndex 23 937 := l937.paid y937 23 937 (by decide +kernel)
def y938 : ℚ := 308108101373793/100000000000000
def l938 := staircase (11/50) y938 [2] 4
theorem c938 : PaidIndex 23 938 := l938.paid y938 23 938 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨893,c893⟩,⟨894,c894⟩,⟨895,c895⟩,⟨896,c896⟩,⟨903,c903⟩,⟨904,c904⟩,⟨905,c905⟩,⟨936,c936⟩,⟨937,c937⟩,⟨938,c938⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 10 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow23

namespace LegendreP2.Proofs.H25.LayerRow24
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y896 : ℚ := 566643402424307/50000000000000
def l896 := staircase (11/50) y896 [8] 12
theorem c896 : PaidIndex 24 896 := l896.paid y896 24 896 (by decide +kernel)
def y897 : ℚ := 109765792873303/10000000000000
def l897 := staircase (11/50) y897 [8] 11
theorem c897 : PaidIndex 24 897 := l897.paid y897 24 897 (by decide +kernel)
def y898 : ℚ := 1063149172262207/100000000000000
def l898 := staircase (11/50) y898 [8, 6] 11
theorem c898 : PaidIndex 24 898 := l898.paid y898 24 898 (by decide +kernel)
def y899 : ℚ := 257431330129061/25000000000000
def l899 := staircase (11/50) y899 [8, 6] 11
theorem c899 : PaidIndex 24 899 := l899.paid y899 24 899 (by decide +kernel)
def y906 : ℚ := 411700792061707/50000000000000
def l906 := staircase (11/50) y906 [8, 6] 9
theorem c906 : PaidIndex 24 906 := l906.paid y906 24 906 (by decide +kernel)
def y907 : ℚ := 19937876128919/2500000000000
def l907 := staircase (11/50) y907 [6] 8
theorem c907 : PaidIndex 24 907 := l907.paid y907 24 907 (by decide +kernel)
def y908 : ℚ := 386221170516997/50000000000000
def l908 := staircase (11/50) y908 [6] 8
theorem c908 : PaidIndex 24 908 := l908.paid y908 24 908 (by decide +kernel)
def y937 : ℚ := 32606194105287/10000000000000
def l937 := staircase (11/50) y937 [2] 4
theorem c937 : PaidIndex 24 937 := l937.paid y937 24 937 (by decide +kernel)
def y938 : ℚ := 157905515763317/50000000000000
def l938 := staircase (11/50) y938 [2] 4
theorem c938 : PaidIndex 24 938 := l938.paid y938 24 938 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨896,c896⟩,⟨897,c897⟩,⟨898,c898⟩,⟨899,c899⟩,⟨906,c906⟩,⟨907,c907⟩,⟨908,c908⟩,⟨937,c937⟩,⟨938,c938⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 9 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow24

namespace LegendreP2.Proofs.H25.LayerRow25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y899 : ℚ := 225020037571821/20000000000000
def l899 := staircase (11/50) y899 [8] 12
theorem c899 : PaidIndex 25 899 := l899.paid y899 25 899 (by decide +kernel)
def y900 : ℚ := 1087848712295127/100000000000000
def l900 := staircase (11/50) y900 [8] 11
theorem c900 : PaidIndex 25 900 := l900.paid y900 25 900 (by decide +kernel)
def y901 : ℚ := 262957653374413/25000000000000
def l901 := staircase (11/50) y901 [8, 6] 11
theorem c901 : PaidIndex 25 901 := l901.paid y901 25 901 (by decide +kernel)
def y908 : ℚ := 830973052513479/100000000000000
def l908 := staircase (11/50) y908 [8, 6] 9
theorem c908 : PaidIndex 25 908 := l908.paid y908 25 908 (by decide +kernel)
def y909 : ℚ := 401729985864131/50000000000000
def l909 := staircase (11/50) y909 [8, 6] 9
theorem c909 : PaidIndex 25 909 := l909.paid y909 25 909 (by decide +kernel)
def y910 : ℚ := 79004694405343/10000000000000
def l910 := staircase (11/50) y910 [6] 8
theorem c910 : PaidIndex 25 910 := l910.paid y910 25 910 (by decide +kernel)
def y911 : ℚ := 15537156691591/2000000000000
def l911 := staircase (11/50) y911 [6] 8
theorem c911 : PaidIndex 25 911 := l911.paid y911 25 911 (by decide +kernel)
def y938 : ℚ := 323706540623927/100000000000000
def l938 := staircase (11/50) y938 [2] 4
theorem c938 : PaidIndex 25 938 := l938.paid y938 25 938 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨899,c899⟩,⟨900,c900⟩,⟨901,c901⟩,⟨908,c908⟩,⟨909,c909⟩,⟨910,c910⟩,⟨911,c911⟩,⟨938,c938⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 8 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow25

namespace LegendreP2.Proofs.H25.LayerRow26
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y910 : ℚ := 4202795007861/400000000000
def l910 := staircase (11/50) y910 [8, 6] 11
theorem c910 : PaidIndex 26 910 := l910.paid y910 26 910 (by decide +kernel)
def y918 : ℚ := 81763200729431/10000000000000
def l918 := staircase (11/50) y918 [8, 6] 9
theorem c918 : PaidIndex 26 918 := l918.paid y918 26 918 (by decide +kernel)
def y919 : ℚ := 788856188166969/100000000000000
def l919 := staircase (11/50) y919 [6] 8
theorem c919 : PaidIndex 26 919 := l919.paid y919 26 919 (by decide +kernel)
def y944 : ℚ := 333854087320801/100000000000000
def l944 := staircase (11/50) y944 [2] 4
theorem c944 : PaidIndex 26 944 := l944.paid y944 26 944 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨910,c910⟩,⟨918,c918⟩,⟨919,c919⟩,⟨944,c944⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 4 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow26

namespace LegendreP2.Proofs.H25.LayerRow27
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y920 : ℚ := 259015957583949/25000000000000
def l920 := staircase (11/50) y920 [8, 6] 11
theorem c920 : PaidIndex 27 920 := l920.paid y920 27 920 (by decide +kernel)
def y927 : ℚ := 824901539551921/100000000000000
def l927 := staircase (11/50) y927 [8, 6] 9
theorem c927 : PaidIndex 27 927 := l927.paid y927 27 927 (by decide +kernel)
def y928 : ℚ := 397076987868397/50000000000000
def l928 := staircase (11/50) y928 [6] 8
theorem c928 : PaidIndex 27 928 := l928.paid y928 27 928 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨920,c920⟩,⟨927,c927⟩,⟨928,c928⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 3 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow27

namespace LegendreP2.Proofs.H25.LayerRow28
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y935 : ℚ := 267170314953929/25000000000000
def l935 := staircase (11/50) y935 [8, 6] 11
theorem c935 : PaidIndex 28 935 := l935.paid y935 28 935 (by decide +kernel)
def y936 : ℚ := 1047217961678541/100000000000000
def l936 := staircase (11/50) y936 [8, 6] 11
theorem c936 : PaidIndex 28 936 := l936.paid y936 28 936 (by decide +kernel)
def y937 : ℚ := 8209485843899/800000000000
def l937 := staircase (11/50) y937 [8, 6] 11
theorem c937 : PaidIndex 28 937 := l937.paid y937 28 937 (by decide +kernel)
def y943 : ℚ := 402219054803541/50000000000000
def l943 := staircase (11/50) y943 [8, 6] 9
theorem c943 : PaidIndex 28 943 := l943.paid y943 28 943 (by decide +kernel)
def y944 : ℚ := 386225032748013/50000000000000
def l944 := staircase (11/50) y944 [6] 8
theorem c944 : PaidIndex 28 944 := l944.paid y944 28 944 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨935,c935⟩,⟨936,c936⟩,⟨937,c937⟩,⟨943,c943⟩,⟨944,c944⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 5 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow28

namespace LegendreP2.Proofs.H25.LayerRow29
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y939 : ℚ := 522436538643817/50000000000000
def l939 := staircase (11/50) y939 [8, 6] 11
theorem c939 : PaidIndex 29 939 := l939.paid y939 29 939 (by decide +kernel)
def y945 : ℚ := 5040356857557/625000000000
def l945 := staircase (11/50) y945 [8, 6] 9
theorem c945 : PaidIndex 29 945 := l945.paid y945 29 945 (by decide +kernel)
def y946 : ℚ := 772385697339279/100000000000000
def l946 := staircase (11/50) y946 [6] 8
theorem c946 : PaidIndex 29 946 := l946.paid y946 29 946 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨939,c939⟩,⟨945,c945⟩,⟨946,c946⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 3 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow29

namespace LegendreP2.Proofs.H25.LayerRow30
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y940 : ℚ := 1084628017902097/100000000000000
def l940 := staircase (11/50) y940 [8] 11
theorem c940 : PaidIndex 30 940 := l940.paid y940 30 940 (by decide +kernel)
def y941 : ℚ := 103656471555797/10000000000000
def l941 := staircase (11/50) y941 [8, 6] 11
theorem c941 : PaidIndex 30 941 := l941.paid y941 30 941 (by decide +kernel)
def y946 : ℚ := 413184897296461/50000000000000
def l946 := staircase (11/50) y946 [8, 6] 9
theorem c946 : PaidIndex 30 946 := l946.paid y946 30 946 (by decide +kernel)
def y947 : ℚ := 789750731992643/100000000000000
def l947 := staircase (11/50) y947 [6] 8
theorem c947 : PaidIndex 30 947 := l947.paid y947 30 947 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨940,c940⟩,⟨941,c941⟩,⟨946,c946⟩,⟨947,c947⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 4 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow30

namespace LegendreP2.Proofs.H25.LayerRow31
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1216 : ℚ := 816280206214569/50000000000000
def l1216 := staircase (23/100) y1216 [16, 12] 17
theorem c1216 : PaidIndex 31 1216 := l1216.paid y1216 31 1216 (by decide +kernel)
def y1217 : ℚ := 161375229860647/10000000000000
def l1217 := staircase (23/100) y1217 [16, 12] 17
theorem c1217 : PaidIndex 31 1217 := l1217.paid y1217 31 1217 (by decide +kernel)
def y1218 : ℚ := 394195904562973/25000000000000
def l1218 := staircase (23/100) y1218 [12] 16
theorem c1218 : PaidIndex 31 1218 := l1218.paid y1218 31 1218 (by decide +kernel)
def y1226 : ℚ := 596986909483031/50000000000000
def l1226 := staircase (23/100) y1226 [8] 12
theorem c1226 : PaidIndex 31 1226 := l1226.paid y1226 31 1226 (by decide +kernel)
def y1227 : ℚ := 1153181434533317/100000000000000
def l1227 := staircase (23/100) y1227 [8] 12
theorem c1227 : PaidIndex 31 1227 := l1227.paid y1227 31 1227 (by decide +kernel)
def y1228 : ℚ := 1113782731102011/100000000000000
def l1228 := staircase (23/100) y1228 [8] 12
theorem c1228 : PaidIndex 31 1228 := l1228.paid y1228 31 1228 (by decide +kernel)
def y1229 : ℚ := 268932523311711/25000000000000
def l1229 := staircase (23/100) y1229 [8, 6] 11
theorem c1229 : PaidIndex 31 1229 := l1229.paid y1229 31 1229 (by decide +kernel)
def y1230 : ℚ := 519488766167123/50000000000000
def l1230 := staircase (23/100) y1230 [8, 6] 11
theorem c1230 : PaidIndex 31 1230 := l1230.paid y1230 31 1230 (by decide +kernel)
def y1237 : ℚ := 421689889963039/50000000000000
def l1237 := staircase (23/100) y1237 [8, 6] 9
theorem c1237 : PaidIndex 31 1237 := l1237.paid y1237 31 1237 (by decide +kernel)
def y1238 : ℚ := 814565519798213/100000000000000
def l1238 := staircase (23/100) y1238 [8, 6] 9
theorem c1238 : PaidIndex 31 1238 := l1238.paid y1238 31 1238 (by decide +kernel)
def y1239 : ℚ := 80518121714347/10000000000000
def l1239 := staircase (23/100) y1239 [8, 6] 9
theorem c1239 : PaidIndex 31 1239 := l1239.paid y1239 31 1239 (by decide +kernel)
def y1240 : ℚ := 196683926339297/25000000000000
def l1240 := staircase (23/100) y1240 [6] 8
theorem c1240 : PaidIndex 31 1240 := l1240.paid y1240 31 1240 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1216,c1216⟩,⟨1217,c1217⟩,⟨1218,c1218⟩,⟨1226,c1226⟩,⟨1227,c1227⟩,⟨1228,c1228⟩,⟨1229,c1229⟩,⟨1230,c1230⟩,⟨1237,c1237⟩,⟨1238,c1238⟩,⟨1239,c1239⟩,⟨1240,c1240⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 12 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow31

namespace LegendreP2.Proofs.H25.LayerRow32
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1240 : ℚ := 1186920440357243/100000000000000
def l1240 := staircase (23/100) y1240 [8] 12
theorem c1240 : PaidIndex 32 1240 := l1240.paid y1240 32 1240 (by decide +kernel)
def y1241 : ℚ := 572447017897199/50000000000000
def l1241 := staircase (23/100) y1241 [8] 12
theorem c1241 : PaidIndex 32 1241 := l1241.paid y1241 32 1241 (by decide +kernel)
def y1242 : ℚ := 1104355699530341/100000000000000
def l1242 := staircase (23/100) y1242 [8, 6] 12
theorem c1242 : PaidIndex 32 1242 := l1242.paid y1242 32 1242 (by decide +kernel)
def y1243 : ℚ := 269532687412637/25000000000000
def l1243 := staircase (23/100) y1243 [8, 6] 11
theorem c1243 : PaidIndex 32 1243 := l1243.paid y1243 32 1243 (by decide +kernel)
def y1244 : ℚ := 1065252742136013/100000000000000
def l1244 := staircase (23/100) y1244 [8, 6] 11
theorem c1244 : PaidIndex 32 1244 := l1244.paid y1244 32 1244 (by decide +kernel)
def y1250 : ℚ := 26814196401711/3125000000000
def l1250 := staircase (23/100) y1250 [8, 6] 9
theorem c1250 : PaidIndex 32 1250 := l1250.paid y1250 32 1250 (by decide +kernel)
def y1251 : ℚ := 847805036763257/100000000000000
def l1251 := staircase (23/100) y1251 [8, 6] 9
theorem c1251 : PaidIndex 32 1251 := l1251.paid y1251 32 1251 (by decide +kernel)
def y1252 : ℚ := 413836176257253/50000000000000
def l1252 := staircase (23/100) y1252 [8, 6] 9
theorem c1252 : PaidIndex 32 1252 := l1252.paid y1252 32 1252 (by decide +kernel)
def y1253 : ℚ := 798366181730399/100000000000000
def l1253 := staircase (23/100) y1253 [6] 8
theorem c1253 : PaidIndex 32 1253 := l1253.paid y1253 32 1253 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1240,c1240⟩,⟨1241,c1241⟩,⟨1242,c1242⟩,⟨1243,c1243⟩,⟨1244,c1244⟩,⟨1250,c1250⟩,⟨1251,c1251⟩,⟨1252,c1252⟩,⟨1253,c1253⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 9 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow32

namespace LegendreP2.Proofs.H25.LayerRow33
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1214 : ℚ := 4821389128942133/100000000000000
def l1214 := staircase (23/100) y1214 [48, 42, 36, 32, 30] 49
theorem c1214 : PaidIndex 33 1214 := l1214.paid y1214 33 1214 (by decide +kernel)
def y1231 : ℚ := 1373383505292463/50000000000000
def l1231 := staircase (23/100) y1231 [26, 20, 16] 28
theorem c1231 : PaidIndex 33 1231 := l1231.paid y1231 33 1231 (by decide +kernel)
def y1232 : ℚ := 66195114586589/2500000000000
def l1232 := staircase (23/100) y1232 [26, 20, 16] 27
theorem c1232 : PaidIndex 33 1232 := l1232.paid y1232 33 1232 (by decide +kernel)
def y1239 : ℚ := 1062283840630031/50000000000000
def l1239 := staircase (23/100) y1239 [20, 16, 12] 22
theorem c1239 : PaidIndex 33 1239 := l1239.paid y1239 33 1239 (by decide +kernel)
def y1246 : ℚ := 1704728460870903/100000000000000
def l1246 := staircase (23/100) y1246 [16, 12] 18
theorem c1246 : PaidIndex 33 1246 := l1246.paid y1246 33 1246 (by decide +kernel)
def y1247 : ℚ := 821654660708471/50000000000000
def l1247 := staircase (23/100) y1247 [16, 12] 17
theorem c1247 : PaidIndex 33 1247 := l1247.paid y1247 33 1247 (by decide +kernel)
def y1248 : ℚ := 792051516660961/50000000000000
def l1248 := staircase (23/100) y1248 [12] 16
theorem c1248 : PaidIndex 33 1248 := l1248.paid y1248 33 1248 (by decide +kernel)
def y1255 : ℚ := 1225271053355587/100000000000000
def l1255 := staircase (23/100) y1255 [12, 8] 13
theorem c1255 : PaidIndex 33 1255 := l1255.paid y1255 33 1255 (by decide +kernel)
def y1256 : ℚ := 1181126137949821/100000000000000
def l1256 := staircase (23/100) y1256 [8] 12
theorem c1256 : PaidIndex 33 1256 := l1256.paid y1256 33 1256 (by decide +kernel)
def y1257 : ℚ := 1138571706176917/100000000000000
def l1257 := staircase (23/100) y1257 [8] 12
theorem c1257 : PaidIndex 33 1257 := l1257.paid y1257 33 1257 (by decide +kernel)
def y1258 : ℚ := 1111057303422999/100000000000000
def l1258 := staircase (23/100) y1258 [8, 6] 12
theorem c1258 : PaidIndex 33 1258 := l1258.paid y1258 33 1258 (by decide +kernel)
def y1259 : ℚ := 1097550454989329/100000000000000
def l1259 := staircase (23/100) y1259 [8, 6] 11
theorem c1259 : PaidIndex 33 1259 := l1259.paid y1259 33 1259 (by decide +kernel)
def y1260 : ℚ := 529003572946729/50000000000000
def l1260 := staircase (23/100) y1260 [8, 6] 11
theorem c1260 : PaidIndex 33 1260 := l1260.paid y1260 33 1260 (by decide +kernel)
def y1265 : ℚ := 880661752678281/100000000000000
def l1265 := staircase (23/100) y1265 [8, 6] 9
theorem c1265 : PaidIndex 33 1265 := l1265.paid y1265 33 1265 (by decide +kernel)
def y1266 : ℚ := 869955765887043/100000000000000
def l1266 := staircase (23/100) y1266 [8, 6] 9
theorem c1266 : PaidIndex 33 1266 := l1266.paid y1266 33 1266 (by decide +kernel)
def y1267 : ℚ := 848932660191679/100000000000000
def l1267 := staircase (23/100) y1267 [8, 6] 9
theorem c1267 : PaidIndex 33 1267 := l1267.paid y1267 33 1267 (by decide +kernel)
def y1268 : ℚ := 818346725457711/100000000000000
def l1268 := staircase (23/100) y1268 [8, 6] 9
theorem c1268 : PaidIndex 33 1268 := l1268.paid y1268 33 1268 (by decide +kernel)
def y1269 : ℚ := 98607845249491/12500000000000
def l1269 := staircase (23/100) y1269 [6] 8
theorem c1269 : PaidIndex 33 1269 := l1269.paid y1269 33 1269 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 33 j } := [⟨1214,c1214⟩,⟨1231,c1231⟩,⟨1232,c1232⟩,⟨1239,c1239⟩,⟨1246,c1246⟩,⟨1247,c1247⟩,⟨1248,c1248⟩,⟨1255,c1255⟩,⟨1256,c1256⟩,⟨1257,c1257⟩,⟨1258,c1258⟩,⟨1259,c1259⟩,⟨1260,c1260⟩,⟨1265,c1265⟩,⟨1266,c1266⟩,⟨1267,c1267⟩,⟨1268,c1268⟩,⟨1269,c1269⟩]
def batch : PaidBatch 33 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 18 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow33

namespace LegendreP2.Proofs.H25.LayerRow34
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1257 : ℚ := 789402583520461/50000000000000
def l1257 := staircase (23/100) y1257 [12] 16
theorem c1257 : PaidIndex 34 1257 := l1257.paid y1257 34 1257 (by decide +kernel)
def y1264 : ℚ := 1210216885263649/100000000000000
def l1264 := staircase (23/100) y1264 [12, 8] 13
theorem c1264 : PaidIndex 34 1264 := l1264.paid y1264 34 1264 (by decide +kernel)
def y1265 : ℚ := 589978946671087/50000000000000
def l1265 := staircase (23/100) y1265 [8] 12
theorem c1265 : PaidIndex 34 1265 := l1265.paid y1265 34 1265 (by decide +kernel)
def y1266 : ℚ := 1165113302397971/100000000000000
def l1266 := staircase (23/100) y1266 [8] 12
theorem c1266 : PaidIndex 34 1266 := l1266.paid y1266 34 1266 (by decide +kernel)
def y1267 : ℚ := 1121690685326187/100000000000000
def l1267 := staircase (23/100) y1267 [8] 12
theorem c1267 : PaidIndex 34 1267 := l1267.paid y1267 34 1267 (by decide +kernel)
def y1268 : ℚ := 269971596530139/25000000000000
def l1268 := staircase (23/100) y1268 [8, 6] 11
theorem c1268 : PaidIndex 34 1268 := l1268.paid y1268 34 1268 (by decide +kernel)
def y1269 : ℚ := 1039640091679461/100000000000000
def l1269 := staircase (23/100) y1269 [8, 6] 11
theorem c1269 : PaidIndex 34 1269 := l1269.paid y1269 34 1269 (by decide +kernel)
def y1276 : ℚ := 82777581802503/10000000000000
def l1276 := staircase (23/100) y1276 [8, 6] 9
theorem c1276 : PaidIndex 34 1276 := l1276.paid y1276 34 1276 (by decide +kernel)
def y1277 : ℚ := 398462717190653/50000000000000
def l1277 := staircase (23/100) y1277 [6] 8
theorem c1277 : PaidIndex 34 1277 := l1277.paid y1277 34 1277 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1257,c1257⟩,⟨1264,c1264⟩,⟨1265,c1265⟩,⟨1266,c1266⟩,⟨1267,c1267⟩,⟨1268,c1268⟩,⟨1269,c1269⟩,⟨1276,c1276⟩,⟨1277,c1277⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 9 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow34

namespace LegendreP2.Proofs.H25.LayerRow35
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1273 : ℚ := 782721098101629/50000000000000
def l1273 := staircase (23/100) y1273 [12] 16
theorem c1273 : PaidIndex 35 1273 := l1273.paid y1273 35 1273 (by decide +kernel)
def y1281 : ℚ := 594603731378877/50000000000000
def l1281 := staircase (23/100) y1281 [8] 12
theorem c1281 : PaidIndex 35 1281 := l1281.paid y1281 35 1281 (by decide +kernel)
def y1282 : ℚ := 45736551475123/4000000000000
def l1282 := staircase (23/100) y1282 [8] 12
theorem c1282 : PaidIndex 35 1282 := l1282.paid y1282 35 1282 (by decide +kernel)
def y1283 : ℚ := 137422940168807/12500000000000
def l1283 := staircase (23/100) y1283 [8, 6] 11
theorem c1283 : PaidIndex 35 1283 := l1283.paid y1283 35 1283 (by decide +kernel)
def y1284 : ℚ := 8456390090009/800000000000
def l1284 := staircase (23/100) y1284 [8, 6] 11
theorem c1284 : PaidIndex 35 1284 := l1284.paid y1284 35 1284 (by decide +kernel)
def y1291 : ℚ := 835160244941497/100000000000000
def l1291 := staircase (23/100) y1291 [8, 6] 9
theorem c1291 : PaidIndex 35 1291 := l1291.paid y1291 35 1291 (by decide +kernel)
def y1292 : ℚ := 401500061269419/50000000000000
def l1292 := staircase (23/100) y1292 [8, 6] 9
theorem c1292 : PaidIndex 35 1292 := l1292.paid y1292 35 1292 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1273,c1273⟩,⟨1281,c1281⟩,⟨1282,c1282⟩,⟨1283,c1283⟩,⟨1284,c1284⟩,⟨1291,c1291⟩,⟨1292,c1292⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 7 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow35

namespace LegendreP2.Proofs.H25.LayerRow36
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1286 : ℚ := 823343353389119/50000000000000
def l1286 := staircase (23/100) y1286 [16, 12] 17
theorem c1286 : PaidIndex 36 1286 := l1286.paid y1286 36 1286 (by decide +kernel)
def y1287 : ℚ := 1581748431728951/100000000000000
def l1287 := staircase (23/100) y1287 [12] 16
theorem c1287 : PaidIndex 36 1287 := l1287.paid y1287 36 1287 (by decide +kernel)
def y1295 : ℚ := 119350005462549/10000000000000
def l1295 := staircase (23/100) y1295 [8] 12
theorem c1295 : PaidIndex 36 1295 := l1295.paid y1295 36 1295 (by decide +kernel)
def y1296 : ℚ := 286608380316287/25000000000000
def l1296 := staircase (23/100) y1296 [8] 12
theorem c1296 : PaidIndex 36 1296 := l1296.paid y1296 36 1296 (by decide +kernel)
def y1297 : ℚ := 1101223090511567/100000000000000
def l1297 := staircase (23/100) y1297 [8, 6] 12
theorem c1297 : PaidIndex 36 1297 := l1297.paid y1297 36 1297 (by decide +kernel)
def y1298 : ℚ := 1057795565623011/100000000000000
def l1298 := staircase (23/100) y1298 [8, 6] 11
theorem c1298 : PaidIndex 36 1298 := l1298.paid y1298 36 1298 (by decide +kernel)
def y1305 : ℚ := 166184431394541/20000000000000
def l1305 := staircase (23/100) y1305 [8, 6] 9
theorem c1305 : PaidIndex 36 1305 := l1305.paid y1305 36 1305 (by decide +kernel)
def y1306 : ℚ := 399077071937951/50000000000000
def l1306 := staircase (23/100) y1306 [6] 8
theorem c1306 : PaidIndex 36 1306 := l1306.paid y1306 36 1306 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1286,c1286⟩,⟨1287,c1287⟩,⟨1295,c1295⟩,⟨1296,c1296⟩,⟨1297,c1297⟩,⟨1298,c1298⟩,⟨1305,c1305⟩,⟨1306,c1306⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 8 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow36

namespace LegendreP2.Proofs.H25.LayerRow37
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelLayers2310
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
def y1304 : ℚ := 73686705359071/6250000000000
def l1304 := staircase (23/100) y1304 [8] 12
theorem c1304 : PaidIndex 37 1304 := l1304.paid y1304 37 1304 (by decide +kernel)
def y1305 : ℚ := 226134386733679/20000000000000
def l1305 := staircase (23/100) y1305 [8] 12
theorem c1305 : PaidIndex 37 1305 := l1305.paid y1305 37 1305 (by decide +kernel)
def y1306 : ℚ := 1084336563288253/100000000000000
def l1306 := staircase (23/100) y1306 [8, 6] 11
theorem c1306 : PaidIndex 37 1306 := l1306.paid y1306 37 1306 (by decide +kernel)
def y1307 : ℚ := 267329328593193/25000000000000
def l1307 := staircase (23/100) y1307 [8, 6] 11
theorem c1307 : PaidIndex 37 1307 := l1307.paid y1307 37 1307 (by decide +kernel)
def y1308 : ℚ := 1039900034193841/100000000000000
def l1308 := staircase (23/100) y1308 [8, 6] 11
theorem c1308 : PaidIndex 37 1308 := l1308.paid y1308 37 1308 (by decide +kernel)
def y1313 : ℚ := 42179268940189/5000000000000
def l1313 := staircase (23/100) y1313 [8, 6] 9
theorem c1313 : PaidIndex 37 1313 := l1313.paid y1313 37 1313 (by decide +kernel)
def y1314 : ℚ := 809014925774733/100000000000000
def l1314 := staircase (23/100) y1314 [8, 6] 9
theorem c1314 : PaidIndex 37 1314 := l1314.paid y1314 37 1314 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1304,c1304⟩,⟨1305,c1305⟩,⟨1306,c1306⟩,⟨1307,c1307⟩,⟨1308,c1308⟩,⟨1313,c1313⟩,⟨1314,c1314⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 7 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.LayerRow37
