import LowerPoints
import MultiOsc
namespace K1Multi
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G25 Q7 Q7.Row00 Finset Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

def pointPlan : OuterPlan := {Q4.plan00 with jobs := [Q4.job00_0, Q4.job00_1, Q4.job00_2, Q4.job00_3, Q4.job00_4, Q4.job00_5, Q4.job00_6, Q4.job00_7, Q4.job00_8, Q4.job00_9, Q4.job00_10, Q4.job00_11, Q4.job00_12, Q4.job00_13, Q4.job00_14, K1Repriced.job15, K1Repriced.job16, K1Repriced.job17, K1Repriced.job18, K1Repriced.job19, K1Repriced.job20, K1Repriced.job21, K1Repriced.job22, K1Repriced.job23, K1Repriced.job24, K1Repriced.job25, K1Repriced.job26, K1Repriced.job27, K1Repriced.job28, K1Repriced.job29, K1Repriced.job30, K1Repriced.job31, K1Repriced.job32, K1Repriced.job33, K1Repriced.job34, K1Repriced.job35, K1Repriced.job36, K1Repriced.job37, K1Repriced.job38, K1Repriced.job39, K1Repriced.job40, K1Repriced.job41, K1Repriced.job42, K1Repriced.job43, K1Repriced.job44, K1Repriced.job45, K1Repriced.job46, K1Repriced.job47, K1Repriced.job48, K1Repriced.job49, Q4.job00_50, Q4.job00_51, K1Repriced.job52, K1Repriced.job53, K1Repriced.job54, K1Repriced.job55, K1Repriced.job56, K1Repriced.job57, K1Repriced.job58, K1Repriced.job59, K1Repriced.job60, K1Repriced.job61, K1Repriced.job62, K1Repriced.job63, K1Repriced.job64, K1Repriced.job65, K1Repriced.job66, K1Repriced.job67, K1Repriced.job68, K1Repriced.job69, K1Repriced.job70, K1Repriced.job71, K1Repriced.job72, K1Repriced.job73, K1Repriced.job74, K1Repriced.job75, K1Repriced.job76, K1Repriced.job77, K1Repriced.job78, K1Repriced.job79, K1Repriced.job80, K1Repriced.job81, K1Repriced.job82, K1Repriced.job83, K1Repriced.job84, K1Repriced.job85, K1Repriced.job86, K1Repriced.job87, K1Repriced.job88, K1Repriced.job89, K1Repriced.job90, K1Repriced.job91, K1Repriced.job92, K1Repriced.job93, K1Repriced.job94, K1Repriced.job95, K1Repriced.job96, K1Repriced.job97, K1Repriced.job98, K1Repriced.job99, K1Repriced.job100, K1Repriced.job101, K1Repriced.job102, K1Repriced.job103, K1Repriced.job104, K1Repriced.job105, K1Repriced.job106, Q4.job00_107, Q4.job00_108, Q4.job00_109, Q4.job00_110, Q4.job00_111, Q4.job00_112, Q4.job00_113, Q4.job00_114, Q4.job00_115, Q4.job00_116, Q4.job00_117, Q4.job00_118, Q4.job00_119, Q4.job00_120, Q4.job00_121, Q4.job00_122, Q4.job00_123, Q4.job00_124, K1Lower.job125, K1Lower.job126, K1Lower.job127, K1Lower.job128, K1Lower.job129, K1Lower.job130, K1Lower.job131, K1Lower.job132, K1Lower.job133, K1Lower.job134, K1Lower.job135, K1Lower.job136, K1Lower.job137, K1Lower.job138, K1Lower.job139, K1Lower.job140, K1Lower.job141, K1Lower.job142, K1Lower.job143, K1Lower.job144, K1Lower.job145, K1Lower.job146, K1Lower.job147, K1Lower.job148, K1Lower.job149, K1Lower.job150, K1Lower.job151, K1Lower.job152, K1Lower.job153, K1Lower.job154, K1Lower.job155, K1Lower.job156, K1Lower.job157, K1Lower.job158, K1Lower.job159, K1Lower.job160, K1Lower.job161, K1Lower.job162, K1Lower.job163, K1Lower.job164, K1Lower.job165, K1Lower.job166] }
theorem point_savings : (2813/1000000:ℚ) ≤ K1Repriced.newPlan.receipt.amount - pointPlan.receipt.amount := by decide +kernel
def plan : OuterPlan := {Q4.plan00 with jobs := [Q4.job00_0, Q4.job00_1, Q4.job00_2, Q4.job00_3, Q4.job00_4, Q4.job00_5, Q4.job00_6, Q4.job00_7, Q4.job00_8, Q4.job00_9, Q4.job00_10, Q4.job00_11, Q4.job00_12, Q4.job00_13, Q4.job00_14, fund15, fund16, fund17, fund18, fund19, K1Repriced.job20, K1Repriced.job21, K1Repriced.job22, K1Repriced.job23, K1Repriced.job24, K1Repriced.job25, K1Repriced.job26, K1Repriced.job27, K1Repriced.job28, K1Repriced.job29, K1Repriced.job30, K1Repriced.job31, K1Repriced.job32, K1Repriced.job33, K1Repriced.job34, K1Repriced.job35, K1Repriced.job36, K1Repriced.job37, K1Repriced.job38, K1Repriced.job39, K1Repriced.job40, K1Repriced.job41, K1Repriced.job42, K1Repriced.job43, K1Repriced.job44, K1Repriced.job45, K1Repriced.job46, K1Repriced.job47, K1Repriced.job48, fund49, Q4.job00_50, Q4.job00_51, fund52, K1Repriced.job53, K1Repriced.job54, K1Repriced.job55, K1Repriced.job56, K1Repriced.job57, K1Repriced.job58, K1Repriced.job59, K1Repriced.job60, K1Repriced.job61, K1Repriced.job62, K1Repriced.job63, K1Repriced.job64, K1Repriced.job65, K1Repriced.job66, K1Repriced.job67, K1Repriced.job68, K1Repriced.job69, K1Repriced.job70, K1Repriced.job71, K1Repriced.job72, K1Repriced.job73, K1Repriced.job74, K1Repriced.job75, K1Repriced.job76, K1Repriced.job77, K1Repriced.job78, K1Repriced.job79, K1Repriced.job80, K1Repriced.job81, K1Repriced.job82, K1Repriced.job83, K1Repriced.job84, K1Repriced.job85, K1Repriced.job86, K1Repriced.job87, K1Repriced.job88, K1Repriced.job89, K1Repriced.job90, K1Repriced.job91, K1Repriced.job92, K1Repriced.job93, K1Repriced.job94, K1Repriced.job95, K1Repriced.job96, K1Repriced.job97, K1Repriced.job98, K1Repriced.job99, K1Repriced.job100, K1Repriced.job101, K1Repriced.job102, K1Repriced.job103, K1Repriced.job104, K1Repriced.job105, K1Repriced.job106, Q4.job00_107, Q4.job00_108, Q4.job00_109, Q4.job00_110, Q4.job00_111, Q4.job00_112, Q4.job00_113, Q4.job00_114, Q4.job00_115, Q4.job00_116, Q4.job00_117, Q4.job00_118, Q4.job00_119, Q4.job00_120, Q4.job00_121, Q4.job00_122, Q4.job00_123, Q4.job00_124, K1Lower.job125, K1Lower.job126, K1Lower.job127, K1Lower.job128, K1Lower.job129, K1Lower.job130, K1Lower.job131, K1Lower.job132, K1Lower.job133, K1Lower.job134, K1Lower.job135, K1Lower.job136, K1Lower.job137, K1Lower.job138, K1Lower.job139, K1Lower.job140, K1Lower.job141, K1Lower.job142, K1Lower.job143, K1Lower.job144, K1Lower.job145, K1Lower.job146, K1Lower.job147, K1Lower.job148, K1Lower.job149, K1Lower.job150, K1Lower.job151, K1Lower.job152, K1Lower.job153, K1Lower.job154, K1Lower.job155, K1Lower.job156, K1Lower.job157, K1Lower.job158, K1Lower.job159, K1Lower.job160, K1Lower.job161, K1Lower.job162, K1Lower.job163, K1Lower.job164, K1Lower.job165, K1Lower.job166] }
theorem same_models : plan.jobs.map BlockJob.model = Q4.plan00.jobs.map BlockJob.model := rfl
theorem same_intervals : plan.jobs.map (fun j => (j.block.lo,j.block.hi)) = Q4.plan00.jobs.map (fun j => (j.block.lo,j.block.hi)) := rfl
def paidOsc : List ℕ := [15, 16, 17, 18, 19, 49, 52]
theorem ledger : plan.check r = true := by decide +kernel
theorem slack : (9/100000:ℚ) ≤ r.cost - plan.receipt.amount := by decide +kernel
def belowNextLevel (b : BlockJob) : Bool := match b.model with | .square rad _ _ => decide (r.tau*(b.block.hi+2*rad)<64/125) | _ => false
theorem low_level_complete : ((List.range plan.jobs.length).filter (fun i => (plan.jobs[i]?).any belowNextLevel)) = paidOsc := by decide +kernel
theorem n_osc : paidOsc.length = 7 ∧ paidOsc.Nodup := by decide +kernel
theorem old_points (j : ℕ) (h : j ∈ K1Frozen.selected) : ∃ b, plan.jobs[j]?=some b ∧ K1Frozen.BlockDone b := by
  simp only [K1Frozen.selected, List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨K1Lower.job125,rfl,K1Lower.done125⟩
  · exact ⟨K1Lower.job126,rfl,K1Lower.done126⟩
  · exact ⟨K1Lower.job127,rfl,K1Lower.done127⟩
  · exact ⟨K1Lower.job128,rfl,K1Lower.done128⟩
  · exact ⟨K1Lower.job129,rfl,K1Lower.done129⟩
  · exact ⟨K1Lower.job130,rfl,K1Lower.done130⟩
  · exact ⟨K1Lower.job131,rfl,K1Lower.done131⟩
  · exact ⟨K1Lower.job132,rfl,K1Lower.done132⟩
  · exact ⟨K1Lower.job133,rfl,K1Lower.done133⟩
  · exact ⟨K1Lower.job134,rfl,K1Lower.done134⟩
  · exact ⟨K1Lower.job135,rfl,K1Lower.done135⟩
  · exact ⟨K1Lower.job136,rfl,K1Lower.done136⟩
  · exact ⟨K1Lower.job137,rfl,K1Lower.done137⟩
  · exact ⟨K1Lower.job138,rfl,K1Lower.done138⟩
  · exact ⟨K1Lower.job139,rfl,K1Lower.done139⟩
  · exact ⟨K1Lower.job140,rfl,K1Lower.done140⟩
  · exact ⟨K1Lower.job141,rfl,K1Lower.done141⟩
  · exact ⟨K1Lower.job142,rfl,K1Lower.done142⟩
  · exact ⟨K1Lower.job143,rfl,K1Lower.done143⟩
  · exact ⟨K1Lower.job144,rfl,K1Lower.done144⟩
  · exact ⟨K1Lower.job145,rfl,K1Lower.done145⟩
  · exact ⟨K1Lower.job146,rfl,K1Lower.done146⟩
  · exact ⟨K1Lower.job147,rfl,K1Lower.done147⟩
  · exact ⟨K1Lower.job148,rfl,K1Lower.done148⟩
  · exact ⟨K1Lower.job149,rfl,K1Lower.done149⟩
  · exact ⟨K1Lower.job150,rfl,K1Lower.done150⟩
  · exact ⟨K1Lower.job151,rfl,K1Lower.done151⟩
  · exact ⟨K1Lower.job152,rfl,K1Lower.done152⟩
  · exact ⟨K1Lower.job153,rfl,K1Lower.done153⟩
  · exact ⟨K1Lower.job154,rfl,K1Lower.done154⟩
  · exact ⟨K1Lower.job155,rfl,K1Lower.done155⟩
  · exact ⟨K1Lower.job156,rfl,K1Lower.done156⟩
  · exact ⟨K1Lower.job157,rfl,K1Lower.done157⟩
  · exact ⟨K1Lower.job158,rfl,K1Lower.done158⟩
  · exact ⟨K1Lower.job159,rfl,K1Lower.done159⟩
  · exact ⟨K1Lower.job160,rfl,K1Lower.done160⟩
  · exact ⟨K1Lower.job161,rfl,K1Lower.done161⟩
  · exact ⟨K1Lower.job162,rfl,K1Lower.done162⟩
  · exact ⟨K1Lower.job163,rfl,K1Lower.done163⟩
  · exact ⟨K1Lower.job164,rfl,K1Lower.done164⟩
  · exact ⟨K1Lower.job165,rfl,K1Lower.done165⟩
  · exact ⟨K1Lower.job166,rfl,K1Lower.done166⟩
theorem funded (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (h : j ∈ paidOsc) : ∃ b, plan.jobs[j]?=some b ∧ K1Frozen.BlockDone b := by
  simp only [paidOsc, List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fund15,rfl,full15 pe⟩
  · exact ⟨fund16,rfl,full16 pe⟩
  · exact ⟨fund17,rfl,full17 pe⟩
  · exact ⟨fund18,rfl,full18 pe⟩
  · exact ⟨fund19,rfl,full19 pe⟩
  · exact ⟨fund49,rfl,full49 pe⟩
  · exact ⟨fund52,rfl,full52 pe⟩
theorem prices (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (h : j∈K1Repriced.squareJobs) : ∃ b, plan.jobs[j]? = some b ∧ ∀ e ∈ b.block.steps, PrimeHeightJob r b e := by
  simp only [K1Repriced.squareJobs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fund15,rfl,K1Repriced.prices15 pe⟩
  · exact ⟨fund16,rfl,K1Repriced.prices16 pe⟩
  · exact ⟨fund17,rfl,K1Repriced.prices17 pe⟩
  · exact ⟨fund18,rfl,K1Repriced.prices18 pe⟩
  · exact ⟨fund19,rfl,K1Repriced.prices19 pe⟩
  · exact ⟨K1Repriced.job20,rfl,K1Repriced.prices20 pe⟩
  · exact ⟨K1Repriced.job21,rfl,K1Repriced.prices21 pe⟩
  · exact ⟨K1Repriced.job22,rfl,K1Repriced.prices22 pe⟩
  · exact ⟨K1Repriced.job23,rfl,K1Repriced.prices23 pe⟩
  · exact ⟨K1Repriced.job24,rfl,K1Repriced.prices24 pe⟩
  · exact ⟨K1Repriced.job25,rfl,K1Repriced.prices25 pe⟩
  · exact ⟨K1Repriced.job26,rfl,K1Repriced.prices26 pe⟩
  · exact ⟨K1Repriced.job27,rfl,K1Repriced.prices27 pe⟩
  · exact ⟨K1Repriced.job28,rfl,K1Repriced.prices28 pe⟩
  · exact ⟨K1Repriced.job29,rfl,K1Repriced.prices29 pe⟩
  · exact ⟨K1Repriced.job30,rfl,K1Repriced.prices30 pe⟩
  · exact ⟨K1Repriced.job31,rfl,K1Repriced.prices31 pe⟩
  · exact ⟨K1Repriced.job32,rfl,K1Repriced.prices32 pe⟩
  · exact ⟨K1Repriced.job33,rfl,K1Repriced.prices33 pe⟩
  · exact ⟨K1Repriced.job34,rfl,K1Repriced.prices34 pe⟩
  · exact ⟨K1Repriced.job35,rfl,K1Repriced.prices35 pe⟩
  · exact ⟨K1Repriced.job36,rfl,K1Repriced.prices36 pe⟩
  · exact ⟨K1Repriced.job37,rfl,K1Repriced.prices37 pe⟩
  · exact ⟨K1Repriced.job38,rfl,K1Repriced.prices38 pe⟩
  · exact ⟨K1Repriced.job39,rfl,K1Repriced.prices39 pe⟩
  · exact ⟨K1Repriced.job40,rfl,K1Repriced.prices40 pe⟩
  · exact ⟨K1Repriced.job41,rfl,K1Repriced.prices41 pe⟩
  · exact ⟨K1Repriced.job42,rfl,K1Repriced.prices42 pe⟩
  · exact ⟨K1Repriced.job43,rfl,K1Repriced.prices43 pe⟩
  · exact ⟨K1Repriced.job44,rfl,K1Repriced.prices44 pe⟩
  · exact ⟨K1Repriced.job45,rfl,K1Repriced.prices45 pe⟩
  · exact ⟨K1Repriced.job46,rfl,K1Repriced.prices46 pe⟩
  · exact ⟨K1Repriced.job47,rfl,K1Repriced.prices47 pe⟩
  · exact ⟨K1Repriced.job48,rfl,K1Repriced.prices48 pe⟩
  · exact ⟨fund49,rfl,K1Repriced.prices49 pe⟩
  · exact ⟨fund52,rfl,K1Repriced.prices52 pe⟩
  · exact ⟨K1Repriced.job53,rfl,K1Repriced.prices53 pe⟩
  · exact ⟨K1Repriced.job54,rfl,K1Repriced.prices54 pe⟩
  · exact ⟨K1Repriced.job55,rfl,K1Repriced.prices55 pe⟩
  · exact ⟨K1Repriced.job56,rfl,K1Repriced.prices56 pe⟩
  · exact ⟨K1Repriced.job57,rfl,K1Repriced.prices57 pe⟩
  · exact ⟨K1Repriced.job58,rfl,K1Repriced.prices58 pe⟩
  · exact ⟨K1Repriced.job59,rfl,K1Repriced.prices59 pe⟩
  · exact ⟨K1Repriced.job60,rfl,K1Repriced.prices60 pe⟩
  · exact ⟨K1Repriced.job61,rfl,K1Repriced.prices61 pe⟩
  · exact ⟨K1Repriced.job62,rfl,K1Repriced.prices62 pe⟩
  · exact ⟨K1Repriced.job63,rfl,K1Repriced.prices63 pe⟩
  · exact ⟨K1Repriced.job64,rfl,K1Repriced.prices64 pe⟩
  · exact ⟨K1Repriced.job65,rfl,K1Repriced.prices65 pe⟩
  · exact ⟨K1Repriced.job66,rfl,K1Repriced.prices66 pe⟩
  · exact ⟨K1Repriced.job67,rfl,K1Repriced.prices67 pe⟩
  · exact ⟨K1Repriced.job68,rfl,K1Repriced.prices68 pe⟩
  · exact ⟨K1Repriced.job69,rfl,K1Repriced.prices69 pe⟩
  · exact ⟨K1Repriced.job70,rfl,K1Repriced.prices70 pe⟩
  · exact ⟨K1Repriced.job71,rfl,K1Repriced.prices71 pe⟩
  · exact ⟨K1Repriced.job72,rfl,K1Repriced.prices72 pe⟩
  · exact ⟨K1Repriced.job73,rfl,K1Repriced.prices73 pe⟩
  · exact ⟨K1Repriced.job74,rfl,K1Repriced.prices74 pe⟩
  · exact ⟨K1Repriced.job75,rfl,K1Repriced.prices75 pe⟩
  · exact ⟨K1Repriced.job76,rfl,K1Repriced.prices76 pe⟩
  · exact ⟨K1Repriced.job77,rfl,K1Repriced.prices77 pe⟩
  · exact ⟨K1Repriced.job78,rfl,K1Repriced.prices78 pe⟩
  · exact ⟨K1Repriced.job79,rfl,K1Repriced.prices79 pe⟩
  · exact ⟨K1Repriced.job80,rfl,K1Repriced.prices80 pe⟩
  · exact ⟨K1Repriced.job81,rfl,K1Repriced.prices81 pe⟩
  · exact ⟨K1Repriced.job82,rfl,K1Repriced.prices82 pe⟩
  · exact ⟨K1Repriced.job83,rfl,K1Repriced.prices83 pe⟩
  · exact ⟨K1Repriced.job84,rfl,K1Repriced.prices84 pe⟩
  · exact ⟨K1Repriced.job85,rfl,K1Repriced.prices85 pe⟩
  · exact ⟨K1Repriced.job86,rfl,K1Repriced.prices86 pe⟩
  · exact ⟨K1Repriced.job87,rfl,K1Repriced.prices87 pe⟩
  · exact ⟨K1Repriced.job88,rfl,K1Repriced.prices88 pe⟩
  · exact ⟨K1Repriced.job89,rfl,K1Repriced.prices89 pe⟩
  · exact ⟨K1Repriced.job90,rfl,K1Repriced.prices90 pe⟩
  · exact ⟨K1Repriced.job91,rfl,K1Repriced.prices91 pe⟩
  · exact ⟨K1Repriced.job92,rfl,K1Repriced.prices92 pe⟩
  · exact ⟨K1Repriced.job93,rfl,K1Repriced.prices93 pe⟩
  · exact ⟨K1Repriced.job94,rfl,K1Repriced.prices94 pe⟩
  · exact ⟨K1Repriced.job95,rfl,K1Repriced.prices95 pe⟩
  · exact ⟨K1Repriced.job96,rfl,K1Repriced.prices96 pe⟩
  · exact ⟨K1Repriced.job97,rfl,K1Repriced.prices97 pe⟩
  · exact ⟨K1Repriced.job98,rfl,K1Repriced.prices98 pe⟩
  · exact ⟨K1Repriced.job99,rfl,K1Repriced.prices99 pe⟩
  · exact ⟨K1Repriced.job100,rfl,K1Repriced.prices100 pe⟩
  · exact ⟨K1Repriced.job101,rfl,K1Repriced.prices101 pe⟩
  · exact ⟨K1Repriced.job102,rfl,K1Repriced.prices102 pe⟩
  · exact ⟨K1Repriced.job103,rfl,K1Repriced.prices103 pe⟩
  · exact ⟨K1Repriced.job104,rfl,K1Repriced.prices104 pe⟩
  · exact ⟨K1Repriced.job105,rfl,K1Repriced.prices105 pe⟩
  · exact ⟨K1Repriced.job106,rfl,K1Repriced.prices106 pe⟩
#print axioms funded
#print axioms ledger
#print axioms point_savings
end
end K1Multi
