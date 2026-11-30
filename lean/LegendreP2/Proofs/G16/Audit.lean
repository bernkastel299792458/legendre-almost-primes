import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2c

/-! Check the frozen types and the axioms of the three G16 proofs. -/
namespace LegendreP2.Proofs.G16

example : type_of% LegendreP2.Skeleton.residue_mass := residue_mass
example : type_of% LegendreP2.Skeleton.lattice_smooth := lattice_smooth
example : type_of% LegendreP2.Skeleton.phase_block := phase_block

#print axioms residue_mass
#print axioms lattice_smooth
#print axioms phase_block

end LegendreP2.Proofs.G16
