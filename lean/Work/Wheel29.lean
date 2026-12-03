import MergedW29
import AllLayers
namespace LegendreP2.Proofs.H25.Wheel29
def batch : PaidBatch 29 := LayerRow29.batch |>.merge WheelTables.WheelRow29Part00.batch |>.merge WheelTables.WheelRow29Part01.batch |>.merge WheelTables.WheelRow29Part02.batch |>.merge WheelTables.WheelRow29Part03.batch |>.merge WheelTables.WheelRow29Part04.batch |>.merge WheelTables.WheelRow29Part05.batch
def slots : List ℕ := [732, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 936, 939, 945, 946]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 29 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 146 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel29
