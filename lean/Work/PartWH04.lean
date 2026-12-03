import Receipt24Core
namespace ClearedRow24
open LegendreP2 Skeleton Proofs.G25 Proofs.K2.PhaseSquareA Proofs.H25.WheelDomain
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
private def rs781 : List Record := [(.one,156,33),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37),(.one,182,38),(.one,186,39),(.one,188,40),(.one,196,41),(.one,200,42),(.one,210,43)]
private def tr781 : CapTree := (.slab .leaf (.slab .leaf (.slab .leaf .leaf)))
theorem fee781 : Repriced.WindowPrice 23 heights 781 := fromWheel 781 (4823547/5000000) rs781 tr781 (by decide +kernel) (by decide +kernel)
  (capSound rs781 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs782 : List Record := [(.one,156,33),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37),(.one,182,38),(.one,186,39),(.one,188,40),(.one,196,41),(.one,200,42),(.one,210,43)]
private def tr782 : CapTree := (.slab .leaf (.slab .leaf (.slab .leaf .leaf)))
theorem fee782 : Repriced.WindowPrice 23 heights 782 := fromWheel 782 (480719/500000) rs782 tr782 (by decide +kernel) (by decide +kernel)
  (capSound rs782 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs783 : List Record := [(.one,152,32),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37),(.one,182,38),(.one,186,39),(.one,188,40),(.one,196,41),(.one,200,42)]
private def tr783 : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem fee783 : Repriced.WindowPrice 23 heights 783 := fromWheel 783 (4825289/5000000) rs783 tr783 (by decide +kernel) (by decide +kernel)
  (capSound rs783 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs784 : List Record := [(.one,146,31),(.one,152,32),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37),(.one,182,38),(.one,186,39),(.one,188,40),(.one,196,41)]
private def tr784 : CapTree := (.slab .leaf (.slab (.slab .leaf .leaf) .leaf))
theorem fee784 : Repriced.WindowPrice 23 heights 784 := fromWheel 784 (239617/250000) rs784 tr784 (by decide +kernel) (by decide +kernel)
  (capSound rs784 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs785 : List Record := [(.one,140,30),(.one,146,31),(.one,152,32),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37),(.one,182,38),(.one,186,39),(.one,188,40)]
private def tr785 : CapTree := (.slab .leaf (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
theorem fee785 : Repriced.WindowPrice 23 heights 785 := fromWheel 785 (29661/31250) rs785 tr785 (by decide +kernel) (by decide +kernel)
  (capSound rs785 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs786 : List Record := [(.one,140,30),(.one,146,31),(.one,152,32),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37),(.one,182,38)]
private def tr786 : CapTree := (.slab .leaf (.slab .leaf (.slab .leaf .leaf)))
theorem fee786 : Repriced.WindowPrice 23 heights 786 := fromWheel 786 (949459/1000000) rs786 tr786 (by decide +kernel) (by decide +kernel)
  (capSound rs786 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs787 : List Record := [(.one,136,29),(.one,140,30),(.one,146,31),(.one,156,33),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37)]
private def tr787 : CapTree := (.slab .leaf (.slab .leaf (.slab .leaf .leaf)))
theorem fee787 : Repriced.WindowPrice 23 heights 787 := fromWheel 787 (4748351/5000000) rs787 tr787 (by decide +kernel) (by decide +kernel)
  (capSound rs787 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs788 : List Record := [(.one,130,28),(.one,136,29),(.one,146,31),(.one,152,32),(.one,156,33),(.one,158,34),(.one,162,35),(.one,168,36),(.one,176,37)]
private def tr788 : CapTree := (.slab .leaf .leaf)
theorem fee788 : Repriced.WindowPrice 23 heights 788 := fromWheel 788 (9497853/10000000) rs788 tr788 (by decide +kernel) (by decide +kernel)
  (capSound rs788 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs789 : List Record := [(.one,130,28),(.one,136,29),(.one,146,31),(.one,152,32),(.one,156,33),(.one,158,34),(.one,162,35),(.one,168,36)]
private def tr789 : CapTree := (.slab .leaf .leaf)
theorem fee789 : Repriced.WindowPrice 23 heights 789 := fromWheel 789 (1886141/2000000) rs789 tr789 (by decide +kernel) (by decide +kernel)
  (capSound rs789 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs790 : List Record := [(.one,126,27),(.one,130,28),(.one,136,29),(.one,140,30),(.one,146,31),(.one,152,32),(.one,156,33),(.one,158,34),(.one,162,35)]
private def tr790 : CapTree := (.slab .leaf .leaf)
theorem fee790 : Repriced.WindowPrice 23 heights 790 := fromWheel 790 (1866787/2000000) rs790 tr790 (by decide +kernel) (by decide +kernel)
  (capSound rs790 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs791 : List Record := [(.one,120,26),(.one,126,27),(.one,130,28),(.one,136,29),(.one,140,30),(.one,146,31),(.one,152,32),(.one,156,33)]
private def tr791 : CapTree := (.slab .leaf (.slab .leaf (.slab .leaf .leaf)))
theorem fee791 : Repriced.WindowPrice 23 heights 791 := fromWheel 791 (4583451/5000000) rs791 tr791 (by decide +kernel) (by decide +kernel)
  (capSound rs791 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs792 : List Record := [(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28),(.one,136,29),(.one,140,30),(.one,146,31),(.one,152,32)]
private def tr792 : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf (.slab .leaf .leaf)))
theorem fee792 : Repriced.WindowPrice 23 heights 792 := fromWheel 792 (9130643/10000000) rs792 tr792 (by decide +kernel) (by decide +kernel)
  (capSound rs792 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs793 : List Record := [(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28),(.one,136,29),(.one,140,30),(.one,146,31),(.one,152,32)]
private def tr793 : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem fee793 : Repriced.WindowPrice 23 heights 793 := fromWheel 793 (4564701/5000000) rs793 tr793 (by decide +kernel) (by decide +kernel)
  (capSound rs793 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs794 : List Record := [(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28),(.one,136,29),(.one,140,30),(.one,146,31)]
private def tr794 : CapTree := (.slab .leaf (.slab .leaf (.slab .leaf .leaf)))
theorem fee794 : Repriced.WindowPrice 23 heights 794 := fromWheel 794 (9064741/10000000) rs794 tr794 (by decide +kernel) (by decide +kernel)
  (capSound rs794 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
def entriesWH13 : List Entry := [⟨781,fee781⟩,⟨782,fee782⟩,⟨783,fee783⟩,⟨784,fee784⟩,⟨785,fee785⟩,⟨786,fee786⟩,⟨787,fee787⟩,⟨788,fee788⟩,⟨789,fee789⟩,⟨790,fee790⟩,⟨791,fee791⟩,⟨792,fee792⟩,⟨793,fee793⟩,⟨794,fee794⟩]
#print axioms entriesWH13
end ClearedRow24

namespace ClearedRow24
open LegendreP2 Skeleton Proofs.G25 Proofs.K2.PhaseSquareA Proofs.H25.WheelDomain
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
private def rs795 : List Record := [(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28),(.one,136,29),(.one,140,30)]
private def tr795 : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem fee795 : Repriced.WindowPrice 23 heights 795 := fromWheel 795 (9062527/10000000) rs795 tr795 (by decide +kernel) (by decide +kernel)
  (capSound rs795 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs796 : List Record := [(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28),(.one,136,29)]
private def tr796 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) (.slab .leaf .leaf))
theorem fee796 : Repriced.WindowPrice 23 heights 796 := fromWheel 796 (9123659/10000000) rs796 tr796 (by decide +kernel) (by decide +kernel)
  (capSound rs796 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs797 : List Record := [(.one,100,23),(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28)]
private def tr797 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) .leaf)
theorem fee797 : Repriced.WindowPrice 23 heights 797 := fromWheel 797 (4562337/5000000) rs797 tr797 (by decide +kernel) (by decide +kernel)
  (capSound rs797 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs798 : List Record := [(.one,100,23),(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27),(.one,130,28)]
private def tr798 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) .leaf)
theorem fee798 : Repriced.WindowPrice 23 heights 798 := fromWheel 798 (9090227/10000000) rs798 tr798 (by decide +kernel) (by decide +kernel)
  (capSound rs798 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs799 : List Record := [(.one,100,23),(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27)]
private def tr799 : CapTree := (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)
theorem fee799 : Repriced.WindowPrice 23 heights 799 := fromWheel 799 (4561923/5000000) rs799 tr799 (by decide +kernel) (by decide +kernel)
  (capSound rs799 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs800 : List Record := [(.one,94,22),(.one,100,23),(.one,110,24),(.one,114,25),(.one,120,26),(.one,126,27)]
private def tr800 : CapTree := (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)
theorem fee800 : Repriced.WindowPrice 23 heights 800 := fromWheel 800 (9162103/10000000) rs800 tr800 (by decide +kernel) (by decide +kernel)
  (capSound rs800 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs801 : List Record := [(.one,94,22),(.one,100,23),(.one,110,24),(.one,114,25),(.one,120,26)]
private def tr801 : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem fee801 : Repriced.WindowPrice 23 heights 801 := fromWheel 801 (9160203/10000000) rs801 tr801 (by decide +kernel) (by decide +kernel)
  (capSound rs801 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs802 : List Record := [(.one,90,21),(.one,94,22),(.one,100,23),(.one,110,24),(.one,114,25),(.one,120,26)]
private def tr802 : CapTree := (.slab (.slab .leaf (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) .leaf))
theorem fee802 : Repriced.WindowPrice 23 heights 802 := fromWheel 802 (4578623/5000000) rs802 tr802 (by decide +kernel) (by decide +kernel)
  (capSound rs802 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs803 : List Record := [(.one,90,21),(.one,94,22),(.one,100,23),(.one,110,24),(.one,114,25)]
private def tr803 : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem fee803 : Repriced.WindowPrice 23 heights 803 := fromWheel 803 (4576617/5000000) rs803 tr803 (by decide +kernel) (by decide +kernel)
  (capSound rs803 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs804 : List Record := [(.one,90,21),(.one,94,22),(.one,100,23),(.one,110,24)]
private def tr804 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) (.slab .leaf .leaf))
theorem fee804 : Repriced.WindowPrice 23 heights 804 := fromWheel 804 (9233753/10000000) rs804 tr804 (by decide +kernel) (by decide +kernel)
  (capSound rs804 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs805 : List Record := [(.one,90,21),(.one,94,22),(.one,100,23),(.one,110,24)]
private def tr805 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) .leaf)
theorem fee805 : Repriced.WindowPrice 23 heights 805 := fromWheel 805 (4712691/5000000) rs805 tr805 (by decide +kernel) (by decide +kernel)
  (capSound rs805 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs888 : List Record := [(.one,10,4)]
private def tr888 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) .leaf)
theorem fee888 : Repriced.WindowPrice 23 heights 888 := fromWheel 888 (6263211/10000000) rs888 tr888 (by decide +kernel) (by decide +kernel)
  (capSound rs888 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs889 : List Record := [(.one,10,4)]
private def tr889 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) .leaf)
theorem fee889 : Repriced.WindowPrice 23 heights 889 := fromWheel 889 (1261649/2000000) rs889 tr889 (by decide +kernel) (by decide +kernel)
  (capSound rs889 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs897 : List Record := [(.one,8,3)]
private def tr897 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) (.slab .leaf .leaf))
theorem fee897 : Repriced.WindowPrice 23 heights 897 := fromWheel 897 (2452399/5000000) rs897 tr897 (by decide +kernel) (by decide +kernel)
  (capSound rs897 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
def entriesWH14 : List Entry := [⟨795,fee795⟩,⟨796,fee796⟩,⟨797,fee797⟩,⟨798,fee798⟩,⟨799,fee799⟩,⟨800,fee800⟩,⟨801,fee801⟩,⟨802,fee802⟩,⟨803,fee803⟩,⟨804,fee804⟩,⟨805,fee805⟩,⟨888,fee888⟩,⟨889,fee889⟩,⟨897,fee897⟩]
#print axioms entriesWH14
end ClearedRow24

namespace ClearedRow24
open LegendreP2 Skeleton Proofs.G25 Proofs.K2.PhaseSquareA Proofs.H25.WheelDomain
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
private def rs898 : List Record := [(.one,8,3)]
private def tr898 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) (.slab .leaf .leaf))
theorem fee898 : Repriced.WindowPrice 23 heights 898 := fromWheel 898 (4918457/10000000) rs898 tr898 (by decide +kernel) (by decide +kernel)
  (capSound rs898 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs899 : List Record := [(.one,8,3)]
private def tr899 : CapTree := (.slab (.slab (.slab .leaf .leaf) .leaf) (.slab .leaf .leaf))
theorem fee899 : Repriced.WindowPrice 23 heights 899 := fromWheel 899 (1232203/2500000) rs899 tr899 (by decide +kernel) (by decide +kernel)
  (capSound rs899 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs900 : List Record := [(.one,8,3)]
private def tr900 : CapTree := (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab .leaf .leaf))
theorem fee900 : Repriced.WindowPrice 23 heights 900 := fromWheel 900 (246783/500000) rs900 tr900 (by decide +kernel) (by decide +kernel)
  (capSound rs900 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private def rs901 : List Record := [(.one,8,3)]
private def tr901 : CapTree := (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab .leaf .leaf))
theorem fee901 : Repriced.WindowPrice 23 heights 901 := fromWheel 901 (4938789/10000000) rs901 tr901 (by decide +kernel) (by decide +kernel)
  (capSound rs901 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
def entriesWH15 : List Entry := [⟨898,fee898⟩,⟨899,fee899⟩,⟨900,fee900⟩,⟨901,fee901⟩]
#print axioms entriesWH15
end ClearedRow24
