import LegendreP2.Interval.Bench
import LegendreP2.Interval.BenchExp
import LegendreP2.Interval.Tactic

/-! # Public theorem audit for blueprint sections 2 and 5 (C0, C1)

Import the certificate examples and print the transitive axioms of each API theorem.
-/

#print axioms LegendreP2.Interval.Box.add_sound
#print axioms LegendreP2.Interval.Box.sub_sound
#print axioms LegendreP2.Interval.Box.mul_sound
#print axioms LegendreP2.Interval.Box.pow_sound
#print axioms LegendreP2.Interval.Box.inv_sound
#print axioms LegendreP2.Interval.Box.div_sound
#print axioms LegendreP2.Interval.Box.zpow_sound
#print axioms LegendreP2.Interval.Box.lt_sound
#print axioms LegendreP2.Interval.Box.le_sound
#print axioms LegendreP2.Interval.Box.down_le
#print axioms LegendreP2.Interval.Box.le_up
#print axioms LegendreP2.Interval.Box.lt_down_add_step
#print axioms LegendreP2.Interval.Box.up_lt_add_step
#print axioms LegendreP2.Interval.Box.round_sound
#print axioms LegendreP2.Interval.Bench.log1290
#print axioms LegendreP2.Interval.Bench.squareWindow
#print axioms LegendreP2.Interval.Bench.rationalPower
#print axioms LegendreP2.Interval.Bench.rejectPole
#print axioms LegendreP2.Interval.Bench.logExp100
#print axioms LegendreP2.Interval.Bench.piSqrt
#print axioms LegendreP2.Interval.Bench.gammaWindow
#print axioms LegendreP2.Interval.exp_neg_three_halves_100
#print axioms LegendreP2.Interval.Box.mem_iff
#print axioms LegendreP2.Interval.Box.point_sound
#print axioms LegendreP2.Interval.expPoint_sound
#print axioms LegendreP2.Interval.expBox_sound
#print axioms LegendreP2.Interval.Expr.eval_sound
#print axioms LegendreP2.Interval.Expr.checkLT_sound
#print axioms LegendreP2.Interval.Expr.negative_of_check
#print axioms LegendreP2.Interval.Expr.closedLT
#print axioms LegendreP2.Interval.Expr.checkCell_sound
#print axioms LegendreP2.Interval.gammaBox_sound
#print axioms LegendreP2.Interval.logBox_pos
#print axioms LegendreP2.Interval.logBox_sound
#print axioms LegendreP2.Interval.piBox_sound
#print axioms LegendreP2.Interval.rpowBox_sound
#print axioms LegendreP2.Interval.sqrtPoint_sound
#print axioms LegendreP2.Interval.sqrtBox_sound
