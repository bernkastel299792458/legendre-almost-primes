import LegendreP2.Proofs.H25.CheckedRows
import LegendreP2.Proofs.H25.FourierPrice
import LegendreP2.Proofs.H25.Geometry
import LegendreP2.Proofs.H25.HybridColumns
import LegendreP2.Proofs.H25.Join
import LegendreP2.Proofs.H25.LargeWheel
import LegendreP2.Proofs.H25.LPJoined38
import LegendreP2.Proofs.H25.LPWidths
import LegendreP2.Proofs.H25.LPWidthsRow38
import LegendreP2.Proofs.H25.Payment
import LegendreP2.Proofs.H25.PaymentBlock
import LegendreP2.Proofs.H25.PaymentRow32
import LegendreP2.Proofs.H25.PaymentRow33
import LegendreP2.Proofs.H25.PaymentRow34
import LegendreP2.Proofs.H25.PaymentRow35
import LegendreP2.Proofs.H25.PaymentRow36
import LegendreP2.Proofs.H25.PaymentRow37
import LegendreP2.Proofs.H25.PaymentRow38
import LegendreP2.Proofs.H25.Prefix
import LegendreP2.Proofs.H25.PrefixCell
import LegendreP2.Proofs.H25.PrefixSlabRow36
import LegendreP2.Proofs.H25.PrefixSlabRow37
import LegendreP2.Proofs.H25.PrefixSlabRow38
import LegendreP2.Proofs.H25.PrefixSlabs
import LegendreP2.Proofs.H25.Refined2310
import LegendreP2.Proofs.H25.Refined2310Row38
import LegendreP2.Proofs.H25.RefinedLP38
import LegendreP2.Proofs.H25.Registry
import LegendreP2.Proofs.H25.Row17
import LegendreP2.Proofs.H25.Row18
import LegendreP2.Proofs.H25.Row19
import LegendreP2.Proofs.H25.Row20
import LegendreP2.Proofs.H25.Row21
import LegendreP2.Proofs.H25.Row22
import LegendreP2.Proofs.H25.Row23
import LegendreP2.Proofs.H25.Row24
import LegendreP2.Proofs.H25.Row25
import LegendreP2.Proofs.H25.Row26
import LegendreP2.Proofs.H25.Row27
import LegendreP2.Proofs.H25.Row28
import LegendreP2.Proofs.H25.Row29
import LegendreP2.Proofs.H25.Row30
import LegendreP2.Proofs.H25.Row31
import LegendreP2.Proofs.H25.Row32
import LegendreP2.Proofs.H25.Row33
import LegendreP2.Proofs.H25.Row34
import LegendreP2.Proofs.H25.Row35
import LegendreP2.Proofs.H25.Row36
import LegendreP2.Proofs.H25.Row37
import LegendreP2.Proofs.H25.Row38
import LegendreP2.Proofs.H25.RowAssembly
import LegendreP2.Proofs.H25.WheelRow33
import LegendreP2.Proofs.H25.WheelRow34
import LegendreP2.Proofs.H25.WheelRow35
import LegendreP2.Proofs.H25.WheelRow36
import LegendreP2.Proofs.H25.WheelRow37
import LegendreP2.Proofs.H25.WheelRow38
import LegendreP2.Proofs.H25.WheelSquare18A
import LegendreP2.Proofs.H25.WheelSquare19A
import LegendreP2.Proofs.H25.WheelSquare19B
import LegendreP2.Proofs.H25.WheelSquare20A
import LegendreP2.Proofs.H25.WheelSquareAPI
import LegendreP2.Proofs.H25.WheelSquareBucket1400Block000
import LegendreP2.Proofs.H25.WheelSquareBucket1400Block001
import LegendreP2.Proofs.H25.WheelSquareBucket1400Weights
import LegendreP2.Proofs.H25.WheelSquareBucket1600Weights
import LegendreP2.Proofs.H25.WheelSquareBuckets
import LegendreP2.Proofs.H25.WheelSquareCell
import LegendreP2.Proofs.H25.WheelSquareChunks
import LegendreP2.Proofs.H25.WheelSquareFrozen
import LegendreP2.Proofs.H25.WheelSquareMerged
import LegendreP2.Proofs.H25.WheelSquarePhaseSlabs
import LegendreP2.Proofs.H25.WheelSquareReuse
import LegendreP2.Proofs.H25.WheelSquareRow18
import LegendreP2.Proofs.H25.WheelSquareRow19
import LegendreP2.Proofs.H25.WheelSquareRow20
import LegendreP2.Proofs.H25.WheelSquareScaled
import LegendreP2.Proofs.H25.WheelSquareSignedRow36
import LegendreP2.Proofs.H25.WheelSquareSignedRow38
import LegendreP2.Proofs.H25.WheelSquareSingleton
import LegendreP2.Proofs.H25.WheelSquareSupport
import LegendreP2.Proofs.H25.WheelSquareWeight
import LegendreP2.Proofs.H25.WorkOrders

/-! S9 §§5,7. Audit of the H25 public theorem roots. -/
#print axioms LegendreP2.Proofs.H25.HardBlockBudget.sound
#print axioms LegendreP2.Proofs.H25.LPWidthJob.paid
#print axioms LegendreP2.Proofs.H25.LPWidthJob.wheel
#print axioms LegendreP2.Proofs.H25.LcmBuckets.bound
#print axioms LegendreP2.Proofs.H25.PaidBatch.completeReceipt
#print axioms LegendreP2.Proofs.H25.PaidBatch.receipt
#print axioms LegendreP2.Proofs.H25.PaymentTree.sound
#print axioms LegendreP2.Proofs.H25.Prefix.initial_bounds
#print axioms LegendreP2.Proofs.H25.Prefix.prefixMassUpper
#print axioms LegendreP2.Proofs.H25.Prefix.step_bounds
#print axioms LegendreP2.Proofs.H25.PrefixSlab.sound
#print axioms LegendreP2.Proofs.H25.Refined2310Row38.count
#print axioms LegendreP2.Proofs.H25.Refined2310Row38.paid
#print axioms LegendreP2.Proofs.H25.Refined2310Row38.receipt
#print axioms LegendreP2.Proofs.H25.Row17.count
#print axioms LegendreP2.Proofs.H25.Row17.paid
#print axioms LegendreP2.Proofs.H25.Row17.receipt
#print axioms LegendreP2.Proofs.H25.Row18.count
#print axioms LegendreP2.Proofs.H25.Row18.paid
#print axioms LegendreP2.Proofs.H25.Row18.receipt
#print axioms LegendreP2.Proofs.H25.Row19.count
#print axioms LegendreP2.Proofs.H25.Row19.paid
#print axioms LegendreP2.Proofs.H25.Row19.receipt
#print axioms LegendreP2.Proofs.H25.Row20.count
#print axioms LegendreP2.Proofs.H25.Row20.paid
#print axioms LegendreP2.Proofs.H25.Row20.receipt
#print axioms LegendreP2.Proofs.H25.Row21.count
#print axioms LegendreP2.Proofs.H25.Row21.paid
#print axioms LegendreP2.Proofs.H25.Row21.receipt
#print axioms LegendreP2.Proofs.H25.Row22.count
#print axioms LegendreP2.Proofs.H25.Row22.paid
#print axioms LegendreP2.Proofs.H25.Row22.receipt
#print axioms LegendreP2.Proofs.H25.Row23.count
#print axioms LegendreP2.Proofs.H25.Row23.paid
#print axioms LegendreP2.Proofs.H25.Row23.receipt
#print axioms LegendreP2.Proofs.H25.Row24.count
#print axioms LegendreP2.Proofs.H25.Row24.paid
#print axioms LegendreP2.Proofs.H25.Row24.receipt
#print axioms LegendreP2.Proofs.H25.Row25.count
#print axioms LegendreP2.Proofs.H25.Row25.paid
#print axioms LegendreP2.Proofs.H25.Row25.receipt
#print axioms LegendreP2.Proofs.H25.Row26.count
#print axioms LegendreP2.Proofs.H25.Row26.paid
#print axioms LegendreP2.Proofs.H25.Row26.receipt
#print axioms LegendreP2.Proofs.H25.Row27.count
#print axioms LegendreP2.Proofs.H25.Row27.paid
#print axioms LegendreP2.Proofs.H25.Row27.receipt
#print axioms LegendreP2.Proofs.H25.Row28.count
#print axioms LegendreP2.Proofs.H25.Row28.paid
#print axioms LegendreP2.Proofs.H25.Row28.receipt
#print axioms LegendreP2.Proofs.H25.Row29.count
#print axioms LegendreP2.Proofs.H25.Row29.paid
#print axioms LegendreP2.Proofs.H25.Row29.receipt
#print axioms LegendreP2.Proofs.H25.Row30.count
#print axioms LegendreP2.Proofs.H25.Row30.paid
#print axioms LegendreP2.Proofs.H25.Row30.receipt
#print axioms LegendreP2.Proofs.H25.Row31.count
#print axioms LegendreP2.Proofs.H25.Row31.paid
#print axioms LegendreP2.Proofs.H25.Row31.receipt
#print axioms LegendreP2.Proofs.H25.Row32.count
#print axioms LegendreP2.Proofs.H25.Row32.paid
#print axioms LegendreP2.Proofs.H25.Row32.receipt
#print axioms LegendreP2.Proofs.H25.Row33.count
#print axioms LegendreP2.Proofs.H25.Row33.paid
#print axioms LegendreP2.Proofs.H25.Row33.receipt
#print axioms LegendreP2.Proofs.H25.Row34.count
#print axioms LegendreP2.Proofs.H25.Row34.paid
#print axioms LegendreP2.Proofs.H25.Row34.receipt
#print axioms LegendreP2.Proofs.H25.Row35.count
#print axioms LegendreP2.Proofs.H25.Row35.paid
#print axioms LegendreP2.Proofs.H25.Row35.receipt
#print axioms LegendreP2.Proofs.H25.Row36.count
#print axioms LegendreP2.Proofs.H25.Row36.paid
#print axioms LegendreP2.Proofs.H25.Row36.receipt
#print axioms LegendreP2.Proofs.H25.Row37.count
#print axioms LegendreP2.Proofs.H25.Row37.paid
#print axioms LegendreP2.Proofs.H25.Row37.receipt
#print axioms LegendreP2.Proofs.H25.Row38.count
#print axioms LegendreP2.Proofs.H25.Row38.paid
#print axioms LegendreP2.Proofs.H25.Row38.receipt
#print axioms LegendreP2.Proofs.H25.SquareData.sound
#print axioms LegendreP2.Proofs.H25.WideSplit.sound
#print axioms LegendreP2.Proofs.H25.baseChecked18A
#print axioms LegendreP2.Proofs.H25.baseChecked19A
#print axioms LegendreP2.Proofs.H25.baseChecked19B
#print axioms LegendreP2.Proofs.H25.baseChecked20A
#print axioms LegendreP2.Proofs.H25.bucket1400Checked1
#print axioms LegendreP2.Proofs.H25.bucket1400Checked2
#print axioms LegendreP2.Proofs.H25.bucket1400Checked3
#print axioms LegendreP2.Proofs.H25.bucket1400Checked4
#print axioms LegendreP2.Proofs.H25.bucket1400Checked5
#print axioms LegendreP2.Proofs.H25.bucket1400Checked6
#print axioms LegendreP2.Proofs.H25.bucket1400Checked7
#print axioms LegendreP2.Proofs.H25.bucket1400Checked8
#print axioms LegendreP2.Proofs.H25.bucket1400Shard000
#print axioms LegendreP2.Proofs.H25.bucket1400Shard001
#print axioms LegendreP2.Proofs.H25.bucket1400WeightsChecked
#print axioms LegendreP2.Proofs.H25.bucket1600WeightsChecked
#print axioms LegendreP2.Proofs.H25.checkedLowOuterReceipts
#print axioms LegendreP2.Proofs.H25.hybridCover
#print axioms LegendreP2.Proofs.H25.hybridLowGrant
#print axioms LegendreP2.Proofs.H25.indexedPayment_block_sound
#print axioms LegendreP2.Proofs.H25.indexedPayment_sound
#print axioms LegendreP2.Proofs.H25.integerWeight_of_scaled
#print axioms LegendreP2.Proofs.H25.largeAt_sound
#print axioms LegendreP2.Proofs.H25.lcmEvaluate_append
#print axioms LegendreP2.Proofs.H25.lcmPriceTerms_sound
#print axioms LegendreP2.Proofs.H25.lcmPrice_of_buckets
#print axioms LegendreP2.Proofs.H25.lcmProducts_eval
#print axioms LegendreP2.Proofs.H25.lowOuterReceipts
#print axioms LegendreP2.Proofs.H25.lpWidths38Checked
#print axioms LegendreP2.Proofs.H25.lpWidths38Paid
#print axioms LegendreP2.Proofs.H25.mergedSquare_phase
#print axioms LegendreP2.Proofs.H25.paidIndex_intro
#print axioms LegendreP2.Proofs.H25.paidIndex_of_phasePrices
#print axioms LegendreP2.Proofs.H25.paidIndex_of_wheel
#print axioms LegendreP2.Proofs.H25.paymentChecked32
#print axioms LegendreP2.Proofs.H25.paymentChecked33
#print axioms LegendreP2.Proofs.H25.paymentChecked34
#print axioms LegendreP2.Proofs.H25.paymentChecked35
#print axioms LegendreP2.Proofs.H25.paymentChecked36
#print axioms LegendreP2.Proofs.H25.paymentChecked37
#print axioms LegendreP2.Proofs.H25.paymentChecked38
#print axioms LegendreP2.Proofs.H25.paymentPaid32
#print axioms LegendreP2.Proofs.H25.paymentPaid33
#print axioms LegendreP2.Proofs.H25.paymentPaid34
#print axioms LegendreP2.Proofs.H25.paymentPaid35
#print axioms LegendreP2.Proofs.H25.paymentPaid36
#print axioms LegendreP2.Proofs.H25.paymentPaid37
#print axioms LegendreP2.Proofs.H25.paymentPaid38
#print axioms LegendreP2.Proofs.H25.pointwiseBlockCheck_sound
#print axioms LegendreP2.Proofs.H25.prefixAt_paid
#print axioms LegendreP2.Proofs.H25.prefixCell_paid
#print axioms LegendreP2.Proofs.H25.prefixSlabAt_sound
#print axioms LegendreP2.Proofs.H25.prefixSlabsChecked36
#print axioms LegendreP2.Proofs.H25.prefixSlabsChecked37
#print axioms LegendreP2.Proofs.H25.prefixSlabsChecked38
#print axioms LegendreP2.Proofs.H25.prefixSlabsPaid36
#print axioms LegendreP2.Proofs.H25.prefixSlabsPaid37
#print axioms LegendreP2.Proofs.H25.prefixSlabsPaid38
#print axioms LegendreP2.Proofs.H25.rationalFourier_paid
#print axioms LegendreP2.Proofs.H25.receipt38_withLP
#print axioms LegendreP2.Proofs.H25.refined38_le_withLP
#print axioms LegendreP2.Proofs.H25.remainingLP38_count
#print axioms LegendreP2.Proofs.H25.rowNegative_of_receipt
#print axioms LegendreP2.Proofs.H25.rowReceipt_of_partition
#print axioms LegendreP2.Proofs.H25.scaledMass_eq
#print axioms LegendreP2.Proofs.H25.scaledSupport_sound
#print axioms LegendreP2.Proofs.H25.signedRow36Cell934PriceTest
#print axioms LegendreP2.Proofs.H25.signedRow36Cell934_of_support
#print axioms LegendreP2.Proofs.H25.signedRow38Cell974PriceTest
#print axioms LegendreP2.Proofs.H25.signedRow38Cell974_of_support
#print axioms LegendreP2.Proofs.H25.signedRow38Cell975PriceTest
#print axioms LegendreP2.Proofs.H25.signedRow38Cell975_of_support
#print axioms LegendreP2.Proofs.H25.signedRow38Cell976PriceTest
#print axioms LegendreP2.Proofs.H25.signedRow38Cell976_of_support
#print axioms LegendreP2.Proofs.H25.squareAPI
#print axioms LegendreP2.Proofs.H25.squareAt_sound
#print axioms LegendreP2.Proofs.H25.squareCell_paid
#print axioms LegendreP2.Proofs.H25.squareCell_paid_withPhase
#print axioms LegendreP2.Proofs.H25.squareCellsChecked18
#print axioms LegendreP2.Proofs.H25.squareCellsChecked19
#print axioms LegendreP2.Proofs.H25.squareCellsChecked20
#print axioms LegendreP2.Proofs.H25.squareCheck_raise
#print axioms LegendreP2.Proofs.H25.squareChunk_at
#print axioms LegendreP2.Proofs.H25.squareDataChecked18
#print axioms LegendreP2.Proofs.H25.squareDataChecked19
#print axioms LegendreP2.Proofs.H25.squareDataChecked20
#print axioms LegendreP2.Proofs.H25.squareFromChunks
#print axioms LegendreP2.Proofs.H25.squarePaid18
#print axioms LegendreP2.Proofs.H25.squarePaid19
#print axioms LegendreP2.Proofs.H25.squarePaid20
#print axioms LegendreP2.Proofs.H25.squarePhaseSlabAt_paid
#print axioms LegendreP2.Proofs.H25.squarePhaseSlabs_paid
#print axioms LegendreP2.Proofs.H25.squarePhase_of_lcmPrice
#print axioms LegendreP2.Proofs.H25.squareRadix_perm
#print axioms LegendreP2.Proofs.H25.squareSingleton
#print axioms LegendreP2.Proofs.H25.squareSupport_eq
#print axioms LegendreP2.Proofs.H25.verifiedDegree
#print axioms LegendreP2.Proofs.H25.wheelChecked33
#print axioms LegendreP2.Proofs.H25.wheelChecked34
#print axioms LegendreP2.Proofs.H25.wheelChecked35
#print axioms LegendreP2.Proofs.H25.wheelChecked36
#print axioms LegendreP2.Proofs.H25.wheelChecked37
#print axioms LegendreP2.Proofs.H25.wheelChecked38
#print axioms LegendreP2.Proofs.H25.wheelPaid33
#print axioms LegendreP2.Proofs.H25.wheelPaid34
#print axioms LegendreP2.Proofs.H25.wheelPaid35
#print axioms LegendreP2.Proofs.H25.wheelPaid36
#print axioms LegendreP2.Proofs.H25.wheelPaid37
#print axioms LegendreP2.Proofs.H25.wheelPaid38
#print axioms LegendreP2.Proofs.H25.wideSplitAt_paid
#print axioms LegendreP2.Proofs.H25.wideTest_wheel
#print axioms LegendreP2.Proofs.H25.withLP38_count
